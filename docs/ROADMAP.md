<h3>English | <a href="ROADMAP.zh-CN.md">简体中文</a></h3>

# Fermix Strict Memory Safety: Formal Proof Architecture & Compiler Hardening Roadmap

This document lays out:
1. **How Fermix achieves strict memory safety without `'a` lifetime annotations** (Five Formal Pillars),
2. **Concrete soundness gaps discovered by auditing Fermix's current Stage-0/Stage-1 compiler** against our Lean 4 theorems, and
3. **A phased roadmap** connecting `fermix-lang/fermix-formal` proofs directly to implementation milestones in `fermix-lang/fermix`.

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
theorems above uncovered **six concrete gaps** (four already backed by machine-checked Lean 4 counterexamples):

| Priority | Gap ID | Compiler Location | What Is Currently Missing / Unsound | Machine-Checked Witness |
| :--- | :--- | :--- | :--- | :--- |
| **P0** | **G1** | `bootstrap/stage1/src/checker.fmx:459-535` | `check_call_inout_args` only checks `inout × inout` overlap; `f(inout x, x)` (`inout × let`), method receivers `x.m(inout x)`, and dynamic array index overlap `f(inout a[i], inout a[j])` pass unchecked. | `stage1_inout_only_misses_rw_alias` |
| **P0** | **G2** | `bootstrap/stage1/src/checker.fmx:959-1010` | `while` / `for` bodies are checked in a **single pass** without a loop-invariant fixpoint: moving an outer variable via `sink x` inside a loop produces **no `E1002`** and causes UAM / double-free on iteration 2. Also missing conditional drop-flags for `maybeMoved` branches and non-Copy `Drop` duplication prevention (`let y = x`). | `single_pass_while_unsound_witness` |
| **P0** | **G3** | `crates/fermix-check/src/interval.rs:85-133` | `add`/`sub`/`mul`/`neg` use unbounded `i128` saturating arithmetic without `[I64_MIN, I64_MAX]` wraparound widening; under `-fwrapv` (`ADR-12`), `[1, I64_MAX] + [1, 1]` is falsely proven `> 0` even though `I64_MAX + 1 = I64_MIN < 0`. Also Stage-1 lacks the interval domain entirely. | `unbounded_add_unsound_under_fwrapv` |
| **P0** | **G4** | `bootstrap/stage1/src/checker.fmx:272-335, 1121-1398` | (a) `using(Mem)`, `using(Asm)`, and `using(Spawn)` are NOT propagated transitively across user-defined helper calls (only `FFI` is propagated, and `Spawn` only matches a hardcoded callee allowlist); (b) `check_concurrency_and_spawn` only scans `struct` declarations for non-`Send` fields, missing `enum` payloads carrying `*T`/`*var T`; (c) `check_spawn_block` only records local types when explicitly annotated (`let x: T = ...`), bypassing `E5001` on type-inferred bindings or temporary call expressions. | `enum_raw_ptr_not_send`, `capability_confinement` |
| **P1** | **G5** | `bootstrap/stage1/src/checker.fmx:1436-1445` | Stage-1 does not yet implement `E1001` (bare ref in struct), `E1004` (`inout`/`subscript` escape), `E1009` (`yield` placement/mode), `E2005` (`@must_use`), or `E3001`/`E3002` (`UninitBuf`). | `projection_never_dangles`, `yield_mode_consistent` |
| **P1** | **G6** | `bootstrap/stage1/src/checker.fmx` (architecture) | Stage-1 currently runs token-level scans rather than typed HIR/MIR passes. Soundness of `G1`–`G5` ultimately requires migrating Stage-1 semantic checking onto a typed HIR with resolved symbols, inferred types, and CFG basic blocks. | Entire `FermixFormalCore` assumes typed AST/HIR |

---

## 3. Phased Joint Roadmap (`fermix-formal` ⇄ `fermix`)

### Phase 1 — Core Metatheory & Gap Exposure (v0.1, **DONE**)
- [x] Establish `fermix-lang/fermix-formal` with Comparator (`Challenge.lean` / `Solution.lean`), `SpecCheck.lean`, `AuditAxioms.lean`, `verify_ssot.py`, `leanchecker`, and `nanoda` CI.
- [x] Prove all 5 Core-Fermix memory-safety pillars (15 advertised theorems, zero `sorry`).
- [x] Formalize 4 concrete counterexample witnesses matching Stage-0/Stage-1 gaps (`G1`–`G4`).
- [x] Publish the compiler hardening tracking roadmap in `fermix-lang/fermix`.

### Phase 2 — Close P0 Soundness Gaps in Compiler + Deepen Formal Model (v0.2)
- **In `fermix-lang/fermix`**:
  - Fix **G1**: Reject `inout × let`, `inout × sink`, receiver aliasing, and same-array `inout a[i]`/`inout a[j]` (unless proven `i ≠ j`).
  - Fix **G2**: Implement 2-pass / fixpoint loop move checking in Stage-1, emit C23 drop-flags for `maybeMoved` locals, and forbid implicit bitwise copies of `Drop` structs (`let y = x` must require `sink` or `.clone()`).
  - Fix **G3**: Add `[I64_MIN, I64_MAX]` wraparound widening to `add`/`sub`/`mul`/`neg` in `interval.rs` (and port the verified `BitVec 64` interval domain into Stage-1).
  - Fix **G4**: Propagate ALL capabilities (`FFI`/`Mem`/`Asm`/`Spawn`) across the full call graph; scan `enum` payloads in non-`Send` fixpoint; resolve inferred types in `E5001`.
- **In `fermix-lang/fermix-formal`**:
  - Formalize array-element disjointness (`a[i]` vs `a[j]` when `i ≠ j`), partial struct field moves, and `Drop` linearity (`let y = x` on `needsDrop = true`).
  - Formalize `sub`, `mul`, `neg`, and `shr` wrap-aware transfer functions on `BitVec 64`.
  - Formalize `UninitBuf` initialization state machine (`E3001`/`E3002`).

### Phase 3 — Typed HIR Checker, `subscript`/`yield`, and Verified Contract Export (v0.3)
- **In `fermix-lang/fermix`**:
  - Migrate Stage-1 `checker.fmx` from token scanning to typed HIR + CFG basic blocks (**G6**).
  - Implement Stage-1 `E1001`, `E1004`, `E1009`, `E2005`, `E3001`/`E3002` (**G5**).
  - Add optional `fermix1 emit-lean` to export `Unknown` `static requires` obligations as standalone `.lean` files (preserving ADR-05 zero compiler dependencies).
- **In `fermix-lang/fermix-formal`**:
  - Prove operational soundness of scoped `parallel { ... }` borrowing (shared read borrowing across scoped threads with join barrier).
  - Prove resilient ABI `"FMX1"` Value Witness Table destruction dispatch safety (`HAS_DESTRUCTOR` + `destroy_symbol`, ADR-01).
  - Prove MIR-to-C23 preservation for bounds traps, `-fwrapv` arithmetic, and LIFO drop ordering.
