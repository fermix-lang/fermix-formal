<h3>English | <a href="ROADMAP.zh-CN.md">简体中文</a></h3>

# Fermix Strict Memory Safety: Formal Proof Architecture & Compiler Hardening Roadmap

> **Note / 说明** *(last synced at commit `432453f` / 最后同步基线：`432453f`)*: The implementation covered by this document is evolving rapidly; the source code in this repository is the source of truth.  
> 文件涉及的相关代码正在快速演化中，一切以仓库内的实际代码为准。

This document lays out:
1. **How Fermix achieves strict memory safety without `'a` lifetime annotations** (Five Formal Pillars),
2. **Concrete soundness gaps discovered by auditing Fermix's current Stage-0/Stage-1 compiler** against our Lean 4 theorems,
3. **A phased roadmap** connecting `fermix-lang/fermix-formal` proofs directly to implementation milestones in `fermix-lang/fermix`, including the **landed Phase 4 proof stack** (`BackendTV`/`FCoreV2`/`SimdVec`).

---

## 1. The Five Formal Pillars of Fermix Memory Safety

To prove that any safe Fermix program (no `raw(Mem)` / `raw(Asm)` / `raw(FFI)`) is strictly free of
undefined behavior, use-after-free, double-free, buffer overflows, dangling references, and data races,
the compiler MUST enforce five orthogonal invariants:

1. **Pillar 1 — MVS Law of Exclusivity (`E1003`, `E1008`)** — proved in [FermixFormal/MVS.lean](../FermixFormal/MVS.lean):
   - Every `inout` borrow at a call site (including method receivers `self` and field/index projections)
     must be disjoint from **every other argument** — both `inout × inout` AND `inout × let` / `inout × sink`.
   - Theorem: `FermixFormal.MVS.exclusivity_forbids_rw_and_ww_alias`.
2. **Pillar 2 — Flow-Sensitive `sink` Ownership + Loop Fixpoint + Deterministic LIFO `Drop` (`E1002`, ADR-01)** — proved in [FermixFormal/MVS.lean](../FermixFormal/MVS.lean):
   - Every variable starts `live`; `sink x` transitions `x` to `moved`; plain assignment restores `live`.
   - `if`/`else` joins ownership states conservatively (`live ⊔ moved = maybeMoved`), requiring dynamic drop flags (or forbidding asymmetric branch moves for `Drop` types) so scope exit neither double-frees nor leaks.
   - `while`/`for` loops MUST enforce a **loop-invariant fixpoint** (`envBody ⊑ envEntry`), rejecting any move of an outer variable that is not definitely reinitialized before the back-edge.
   - Non-Copy / `Drop`-bearing values MUST NOT be silently duplicated by `let y = x;` (must move via `sink` or borrow via `let`/`inout`).
   - Theorems: `FermixFormal.MVS.sink_flow_soundness`, `FermixFormal.MVS.lifo_drop_sound`.
3. **Pillar 3 — Spatial Bounds Safety & `-fwrapv` `BitVec 64` Interval Soundness (`E3003/E3004/E3007`, ADR-04/12/13)** — proved in [FermixFormal/Interval.lean](../FermixFormal/Interval.lean):
   - All array/slice indexing defaults to deterministic runtime `fermix_trap` unless statically proven in `[0, len)`.
   - Bitwise mask narrowing `x & c ∈ [0, c]` (`c ≥ 0`) is mathematically sound over two's-complement `BitVec 64` even for negative `x` (`bit_and_nonneg_sound`).
   - Arithmetic operations (`+`, `-`, `*`, unary `-`) under `-fwrapv` MUST widen to `Top` whenever the mathematical result range can leave `[I64_MIN, I64_MAX]` (`add_wrap_sound`).
   - Dual-track `where` contracts (`requires` vs `static requires`) rely on `eval_cmp_sound`.
4. **Pillar 4 — Transitive `using(...)` Capability Isolation & Zero-Data-Race `Send` (`E2001/E2004/E2007/E5001/E5002`, ADR-09/12)** — proved in [FermixFormal/Capabilities.lean](../FermixFormal/Capabilities.lean) & [FermixFormal/Types.lean](../FermixFormal/Types.lean):
   - Every `raw(c)` requires `c ∈ fn.caps`, and EVERY call `f → g` must enforce `g.caps ⊆ f.caps` across **all** capabilities (`FFI`, `Mem`, `Asm`, `Spawn`), not only `FFI`.
   - `main` never implicitly holds `Mem`, `Asm`, or `Spawn` (`main_lacks_privileged_caps`).
   - `Send` is structurally closed over structs, **enums**, arrays, slices, and handles (`send_no_raw_ptr`); cross-thread `sink` transfer preserves disjoint per-thread heap ownership (`send_sink_preserves_disjoint_ownership`).
5. **Pillar 5 — `'a`-Free Non-Escaping `subscript`/`yield` Projections (`E1001/E1004/E1009`, ADR-03)** — proved in [FermixFormal/Projection.lean](../FermixFormal/Projection.lean):
   - Projections live in a 2-level lexical region (`projected owner` vs `owned`), cannot be returned or stored in structs (`projected_cannot_escape`), obey `yield` placement/mode rules (`yield_mode_consistent`), and forbid dropping/moving the owner while projected (`projection_never_dangles`).

---

## 2. Concrete Soundness Gaps Audited in Current Fermix Implementation

Auditing `bootstrap/stage1/src/checker.fmx` and `crates/fermix-check/src/interval.rs` against the
theorems above uncovered **six concrete gaps** (key witnesses are machine-checked in Lean 4):

| Priority | Gap ID | Status (`fermix` `main`) | Compiler Location | Audited Defect & Resolution | Machine-Checked Witness |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **P0** | **G1** | **Closed** (`fermix` PR #42, `d72a325`) | `bootstrap/stage1/src/checker.fmx` | `check_call_inout_args` previously only checked `inout × inout` overlap; upgraded to full place-prefix overlap (`inout × let`, method receivers `x.m(inout x)`, and unproven array index overlap `f(inout a[i], inout a[j])` rejected with `E1003`). | `stage1_inout_only_misses_rw_alias` |
| **P0** | **G2** | **Closed** (`fermix` PR #42, `d72a325`) | `bootstrap/stage1/src/checker.fmx`, `emit_c23.fmx` | `while` / `for` bodies previously ran a single pass; upgraded to 2-pass loop fixpoint, `Drop` shallow-copy rejection (`E1002`), and C23 runtime drop flags (`_fmx_drop_*`) for `maybeMoved` branches. | `single_pass_while_unsound_witness` |
| **P0** | **G3 / historical Gap #5** | **Partial** (Stage-0 **closed** in PR #37, `4934c72`; Stage-1 **open**) | `crates/fermix-check/src/interval.rs` | Stage-0 `add`/`sub`/`mul`/`neg` now widen conservatively to `Top` on `[I64_MIN, I64_MAX]` wraparound under `-fwrapv`. Porting the verified `BitVec 64` interval domain into Stage-1 **has not landed yet**. | `unbounded_add_unsound_under_fwrapv` |
| **P0** | **G4** | **Closed** (`fermix` PR #42, `d72a325`) | `bootstrap/stage1/src/checker.fmx`, `prescan.fmx` | All 4 capabilities (`FFI`, `Mem`, `Asm`, `Spawn`) now propagate across the user call graph; non-`Send` fixpoint scans `enum` payloads and nested arrays/slices; `check_spawn_block` resolves inferred local and call-expression return types (`CTX_FN_RETS`). | `enum_raw_ptr_not_send`, `capability_confinement` |
| **P1** | **G5** | **Closed** (`fermix` main) | `bootstrap/stage1/src/checker.fmx` | Stage-1 now enforces `E1001` (bare ref in struct), `E1004` (`inout`/`subscript` escape), `E1009` (`yield` placement/mode), `E2005` (`@must_use`), and `E3001`/`E3002` (`UninitBuf` initialization tracking). (Distinct from the historical Interval witness sometimes called "Gap #5" above.) | `projection_never_dangles`, `yield_mode_consistent` |
| **P1** | **G6** | **Closed** (`fermix` main) | `bootstrap/stage1/src/checker.fmx` (architecture) | Stage-1 semantic checking has been migrated onto a typed HIR with resolved symbols, inferred types, and CFG basic blocks, closing the prerequisite for `G5` and subsequent typed analyses. | Entire `FermixFormalCore` assumes typed AST/HIR |

> **Boundary vs. Promise:** The Lean 4 theorems above prove the *stated abstract semantics and
> validator contracts*. `G5` and `G6` are now closed on the compiler side (typed HIR/CFG checker
> plus the `E1001`/`E1004`/`E1009`/`E2005`/`E3001`/`E3002` checks); only `G3`/historical Gap #5
> Stage-1 interval-domain porting remains open compiler work.

---

## 3. Phased Joint Roadmap (`fermix-formal` ⇄ `fermix`)

### Phase 1 — Core Metatheory & Gap Exposure (v0.1, **DONE**)
- [x] Establish `fermix-lang/fermix-formal` with `FermixFormalCore`, `Solution.lean`, `SpecCheck.lean`, `AuditEnv.lean`, `verify_ssot.py`, `leanchecker`, and `nanoda` CI (retiring legacy `Challenge.lean`, `comparator.json`, and `AuditAxioms.lean`).
- [x] Prove all 5 Core-Fermix memory-safety pillars (advertised Comparator theorems, zero `sorry`).
- [x] Formalize concrete counterexample witnesses matching Stage-0/Stage-1 gaps (`G1`–`G4`).
- [x] Publish the compiler hardening tracking roadmap in `fermix-lang/fermix`.

### Phase 2 — Close P0 Soundness Gaps in Compiler + Deepen Formal Model (v0.2)
- **In `fermix-lang/fermix`**:
  - [x] **G1** (`PR #42`, `d72a325`): Reject `inout × let`, `inout × sink`, receiver aliasing, and unproven same-array `inout a[i]`/`inout a[j]` overlaps with `E1003`.
  - [x] **G2** (`PR #42`, `d72a325`): Implemented 2-pass loop `sink` fixpoint in Stage-1, C23 runtime drop flags (`_fmx_drop_*`) for `maybeMoved` locals, and `Drop` shallow-copy rejection (`E1002`).
  - [ ] **G3 / historical Gap #5** (Stage-0 **done** in `PR #37`, `4934c72`): `[I64_MIN, I64_MAX]` wraparound widening landed in `interval.rs`; porting the verified `BitVec 64` interval domain into Stage-1 remains **open**.
  - [x] **G4** (`PR #42`, `d72a325`): Propagated all capabilities (`FFI`/`Mem`/`Asm`/`Spawn`) across the user call graph, added `enum` payloads to the non-`Send` fixpoint, and wired inferred-type resolution in `E5001`.
- **In `fermix-lang/fermix-formal`**:
  - [x] Formalized `sub`, `mul`, and `neg` wrap-aware transfer functions + `checked_*`/`saturating_*` specs on `BitVec 64` ([FermixFormal/Interval.lean](../FermixFormal/Interval.lean)), multi-cap `raw(S)` & `raw(Mem)` intrinsic confinement ([FermixFormal/Capabilities.lean](../FermixFormal/Capabilities.lean)), definition-site generics ([FermixFormal/Generics.lean](../FermixFormal/Generics.lean)), `"FMX1"` VWT evolution & destructor safety ([FermixFormal/ResilientABI.lean](../FermixFormal/ResilientABI.lean)), and `emit-lean` ([FermixFormal/EmitLean.lean](../FermixFormal/EmitLean.lean)).
  - [x] Formalized PWT monotonic-prefix layout/dispatch ([FermixFormal/PwtMonotonicPrefix.lean](../FermixFormal/PwtMonotonicPrefix.lean)) and resilient-generic VWT stride alignment, slot disjointness, and 3-word handle invariance ([FermixFormal/ResilientGenericStride.lean](../FermixFormal/ResilientGenericStride.lean)).
  - [ ] Formalize array-element disjointness (`a[i]` vs `a[j]` when `i ≠ j`), partial struct field moves, `Drop` linearity (`let y = x` on `needsDrop = true`), `shr`, and `UninitBuf` initialization state machine (`E3001`/`E3002`).

### Phase 3 — Typed HIR Checker, `subscript`/`yield`, and Verified Contract Export (v0.3)
- **In `fermix-lang/fermix`**:
  - [x] Migrate Stage-1 `checker.fmx` from token scanning to typed HIR + CFG basic blocks (**G6**).
  - [x] Implement Stage-1 `E1001`, `E1004`, `E1009`, `E2005`, `E3001`/`E3002` (**G5**).
  - [x] Add optional `fermix1 emit-lean` to export `Unknown` `static requires` obligations as standalone `.lean` files (preserving ADR-05 zero compiler dependencies; contract in [docs/EMIT_LEAN_CONTRACT.md](EMIT_LEAN_CONTRACT.md)).
  - [x] Add `fermix1` translation-validation witness emission and `fmx-tv-v1`/`v2` validators (see [docs/TRANSLATION_VALIDATION_SCHEMA.md](TRANSLATION_VALIDATION_SCHEMA.md)).
- **In `fermix-lang/fermix-formal`**:
  - [x] Prove operational soundness of scoped `parallel { ... }` borrowing, resilient `"FMX1"` VWT destruction dispatch safety, and MIR-to-C23 preservation for bounds traps, `-fwrapv` arithmetic, and LIFO drop ordering through the verified lowering/translation-validation stack.

### Completed Waves 5–11 — Verified Modules Landed (`fermix-formal`)

The following wave deliverables are **landed and machine-checked** in the repository (48 modules
total, 1702 theorems — 1518 public / 184 private helpers — 1457 definitions/abbrevs, audited via
`AuditEnv.lean`, zero `sorry`, zero custom axioms):

- [x] **Wave 5 — CFG dataflow & whole-function Core-IR lowering**:
  - [FermixFormal/CfgDataflow.lean](../FermixFormal/CfgDataflow.lean) (`fmx-tv-v3` `kind: "cfg"`): `MoveLat`/`InitLat` lattice laws, block/post-fixpoint soundness, dead-edge pruning, `validateCfgWitness_sound`.
  - [FermixFormal/CoreIrLowering.lean](../FermixFormal/CoreIrLowering.lean) (`fmx-tv-v3` `kind: "core-ir"`): `match_enum`, `try_catch`, `closure_env`, `monomorph`, `anf_seq`, flattened binary branch lowering.
- [x] **Wave 6 — Core-IR → restricted C23 refinement**:
  - [FermixFormal/C23Refinement.lean](../FermixFormal/C23Refinement.lean) (`kind: "c23-refinement"`): `-std=c23`/`-fwrapv` arithmetic refinement, alignment-free fixed-width `memcpy`, stack-frame UB-freedom, `validateC23Witness_sound`.
- [x] **Wave 7 — Zero-cost abstraction audit**:
  - [FermixFormal/FlattenAudit.lean](../FermixFormal/FlattenAudit.lean) (`kind: "flatten-audit"`): escape join-semilattice and five non-blocking invariants for `@flatten`.
- [x] **Wave 8 — Explicit borrow and slice MVS**:
  - [FermixFormal/BorrowSlice.lean](../FermixFormal/BorrowSlice.lean) (`kind: "borrow-slice"`): read-only `in`, non-escaping `Slice`, MVS call-site compatibility, `@flatten` `byVal` cap, `validateBorrowSliceWitness_sound`.
- [x] **Wave 9 — Lowering hardening & complete witness coverage**:
  - [FermixFormal/VerifiedLowering.lean](../FermixFormal/VerifiedLowering.lean), [FermixFormal/TranslationValidator.lean](../FermixFormal/TranslationValidator.lean), [FermixFormal/VerifiedDropBceLowering.lean](../FermixFormal/VerifiedDropBceLowering.lean), [FermixFormal/DynamicCursorBce.lean](../FermixFormal/DynamicCursorBce.lean): `fmx-tv-v1`/`v2` (`drop`, `bce`, `cursor-bce`) and flattened branch preservation in `CoreIrLowering`.
- [x] **Wave 10 — Unsigned-subtraction lower-bound guard audit**:
  - [FermixFormal/SourceCrossCheck.lean](../FermixFormal/SourceCrossCheck.lean): dominating lower-bound guard soundness for unsigned `arr[x - k]` subscripts (`source_cross_check_unsigned_sub_sound`).
- [x] **Wave 11 — Independent `.fmx`/`.c` source cross-checker**:
  - [FermixFormal/SourceCrossCheck.lean](../FermixFormal/SourceCrossCheck.lean) (`fmx-tv-v3` `kind: "source-cross-check"`): comment/string-stripping lexer, `@flatten` signature bijection, restricted C23 body audit, control-flow skeleton alignment, and sub-slice bounds safety — kicking `emit_tv.fmx` out of the TCB.

### Phase 4 — Landed: Native Backend, F-Core v2 & Radix-Independent SIMD

The Phase 4 deliverables are now **landed and machine-checked** (not plans):

- **#121 Native backend translation validation (`BackendTV`)**:
  - [FermixFormal/BackendTV.lean](../FermixFormal/BackendTV.lean) models a `BitVec 64` word semantics
    plus explicit stack-frame layout/dispatch and proves operational refinement from the backend
    IR to the existing C23/Core-IR models.
- **#167 F-Core v2 well-formedness and radix-independent SIMD (`FCoreV2`, `SimdVec`)**:
  - [FermixFormal/FCoreV2.lean](../FermixFormal/FCoreV2.lean) formalizes the F-Core v2 four-table
    well-formedness invariants (type/function/symbol/CFG or layout metadata tables with
    referential integrity and closedness conditions) and the `E6002` SIMD ABI boundary.
  - [FermixFormal/SimdVec.lean](../FermixFormal/SimdVec.lean) defines a radix-parametric
    `Simd[T, N]` semantics (`Vector T N` / `Fin N → BitVec w` style lane vectors) with integer and
    bitwise lane semantics and **no** floating-point associativity or distributivity axioms.
  - [FermixFormal/FCoreV2Lowering.lean](../FermixFormal/FCoreV2Lowering.lean) and
    [FermixFormal/FCoreV2C23Bridge.lean](../FermixFormal/FCoreV2C23Bridge.lean) connect the
    F-Core v2 operational semantics to restricted C23 `-fwrapv` refinement and UB-freedom.
- **Additional verified waves**:
  - [FermixFormal/NativeX86Lowering.lean](../FermixFormal/NativeX86Lowering.lean),
    [FermixFormal/Elf64Wx.lean](../FermixFormal/Elf64Wx.lean),
    [FermixFormal/SimdPow2TailEquiv.lean](../FermixFormal/SimdPow2TailEquiv.lean),
    [FermixFormal/WheelInvariants.lean](../FermixFormal/WheelInvariants.lean),
    [FermixFormal/E2AnfExclusivity.lean](../FermixFormal/E2AnfExclusivity.lean),
    [FermixFormal/FCoreBCE.lean](../FermixFormal/FCoreBCE.lean),
    [FermixFormal/PackageDeps.lean](../FermixFormal/PackageDeps.lean),
    [FermixFormal/OsKernel.lean](../FermixFormal/OsKernel.lean),
    and [FermixFormal/CapAttenuation.lean](../FermixFormal/CapAttenuation.lean) are all audited in
    `AuditEnv.lean`, locked in `SpecCheck.lean`, and replayed by `leanchecker`.

### Verified Module Inventory (48 modules, 1702 theorems — 1518 public)

- `FermixFormal/Types.lean`
- `FermixFormal/MVS.lean`
- `FermixFormal/E2AnfExclusivity.lean`
- `FermixFormal/Interval.lean`
- `FermixFormal/Capabilities.lean`
- `FermixFormal/CapAttenuation.lean`
- `FermixFormal/CapGraph.lean`
- `FermixFormal/Projection.lean`
- `FermixFormal/Generics.lean`
- `FermixFormal/ResilientABI.lean`
- `FermixFormal/PwtMonotonicPrefix.lean`
- `FermixFormal/ResilientGenericStride.lean`
- `FermixFormal/EmitLean.lean`
- `FermixFormal/CapKernelBridge.lean`
- `FermixFormal/Atomics.lean`
- `FermixFormal/Closures.lean`
- `FermixFormal/OsKernel.lean`
- `FermixFormal/PackageDeps.lean`
- `FermixFormal/FCoreBCE.lean`
- `FermixFormal/VerifiedLowering.lean`
- `FermixFormal/TranslationValidator.lean`
- `FermixFormal/VerifiedDropBceLowering.lean`
- `FermixFormal/DynamicCursorBce.lean`
- `FermixFormal/CfgDataflow.lean`
- `FermixFormal/CoreIrLowering.lean`
- `FermixFormal/C23Refinement.lean`
- `FermixFormal/FlattenAudit.lean`
- `FermixFormal/BorrowSlice.lean`
- `FermixFormal/SourceCrossCheck.lean`
- `FermixFormal/BackendTV.lean`
- `FermixFormal/FCoreV2.lean`
- `FermixFormal/SimdVec.lean`
- `FermixFormal/FCoreV2Lowering.lean`
- `FermixFormal/FCoreV2C23Bridge.lean`, `FermixFormal/VerifiedPipeline.lean`, `FermixFormal/FCoreV2PureExprAnf.lean`, `FermixFormal/FCoreV2ControlExprAndCast.lean`, `FermixFormal/FCoreV2TrappingAndShortCircuit.lean`
- `FermixFormal/AbiLayoutCore.lean`
- `FermixFormal/AbiClassifier.lean`
- `FermixFormal/X86IsaSubset.lean`
- `FermixFormal/NativeX86Lowering.lean`
- `FermixFormal/Elf64Wx.lean`
- `FermixFormal/SimdPow2TailEquiv.lean`
- `FermixFormal/VlaSimd.lean`
- `FermixFormal/WheelInvariants.lean`
- `FermixFormal/DagArena.lean`
- `FermixFormal/Basic.lean`

- **Compiler-side follow-ups still open:** Stage-1 interval-domain port (G3 / historical Gap #5
  Stage-1). `G5` and `G6` are closed.
