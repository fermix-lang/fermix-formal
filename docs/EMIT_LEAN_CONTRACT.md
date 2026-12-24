# `fermix1 emit-lean` & Implementation Bridge Contract (`fmx-lean-v1` & `fmx-lean-v2`)

> **Note / 说明** *(last synced at commit `432453f` / 最后同步基线：`432453f`)*: The implementation covered by this document is evolving rapidly; the source code in this repository is the source of truth.  
> 文件涉及的相关代码正在快速演化中，一切以仓库内的实际代码为准。

This document specifies the two zero-external-dependency Lean 4 export contracts maintained for
`fermix v1.0.0-beta.1` / `ABI 1.0.0-beta.2` (`FMX1`):

- **`fmx-lean-v1`** — standalone `.lean` proof-obligation export emitted by `fermix1 emit-lean` when a
  `static requires` contract evaluates to `ContractVerdict.unknown` in Fermix's `BitVec 64` interval
  domain (aligned with [FermixFormal/EmitLean.lean](../FermixFormal/EmitLean.lean) and `fermix#34` G7).
- **`fmx-lean-v2`** — implementation-level 1-to-1 functional extraction bridge that translates
  freestanding pure-Fermix (`--profile=verify`, `@no_recursion`) code directly into an executable,
  formally verifiable Lean 4 model synced via [bridge/fmx_to_lean.py](../bridge/fmx_to_lean.py) and
  cross-checked by [bridge/verify_bridge.py](../bridge/verify_bridge.py) (aligned with
  [FermixFormal/CapKernelBridge.lean](../FermixFormal/CapKernelBridge.lean)).

### Contract Boundary: `fmx-lean-v1` vs. `fmx-lean-v2`

| Dimension | `fmx-lean-v1` (standalone proof obligation) | `fmx-lean-v2` (functional extraction bridge) |
| :--- | :--- | :--- |
| Purpose | Export one unresolved `static requires` contract as a self-contained Lean 4 theorem obligation. | Extract an executable 1-to-1 Lean 4 model of a pure-Fermix implementation and prove safety directly on it. |
| Emitted artifact | Single standalone `.lean` file with header marker `-- fermix1 emit-lean schema: fmx-lean-v1`, zero `import`s, `#print axioms`. | Extracted `def`/`inductive`/`structure` block embedded between `-- BEGIN EXTRACTED` / `-- END EXTRACTED` markers inside a `FermixFormal/*` module. |
| Producer / sync gate | `fermix1 emit-lean`; verified by [scripts/verify_emitted_lean.py](../scripts/verify_emitted_lean.py). | [bridge/fmx_to_lean.py](../bridge/fmx_to_lean.py) (`--sync` / `--check` drift gate); oracle via [bridge/verify_bridge.py](../bridge/verify_bridge.py). |
| Trusted interface | Symbolic contract expression ↔ theorem statement `obligation_<id>` in `FermixObligation`. | Extracted Lean 4 definitions themselves (zero hand-transcribed gap); proofs live below the end marker. |
| Kernel/axiom gate | `lean -D warningAsError=true`, zero `sorry`/`admit`/`native_decide`/custom `axiom`, axioms ⊆ `{propext, Quot.sound, Classical.choice}`. | Same zero-`sorry`/zero-custom-axiom discipline through `FermixFormalCore`, `AuditAxioms.lean`, `SpecCheck.lean`, and `nanoda`. |

## 1. Design Principles

1. **Zero external dependencies**: Emitted `.lean` files MUST NOT `import` Mathlib or any external
   package. `fmx-lean-v1` obligation files MUST contain zero `import` statements and rely exclusively
   on the Lean 4 standard library (`BitVec 64`, `Int`, `omega`, `grind`, `decide`). `fmx-lean-v2`
   extracted blocks live inside zero-dependency `FermixFormal/*` modules using only Lean 4 core
   types (`UInt8`, `UInt32`, `UInt64`, `Array`, `Option`, `Nat`).
2. **Pure-kernel verification**: Discharged obligation files and extracted bridge modules MUST
   contain zero `sorry`, zero `admit`, zero `native_decide`, and zero custom `axiom` declarations,
   with axioms strictly within `{propext, Quot.sound, Classical.choice}`.
3. **Soundness & implementation fidelity**:
   - Under `fmx-lean-v1`, as proved in `FermixFormal.EmitLean.emit_lean_discharge_sound`, proving the
     exported obligation theorem implies that the concrete `static requires` comparison holds for
     every runtime `BitVec 64` valuation matching the compiler's interval hypotheses.
   - Under `fmx-lean-v2`, theorems are proved directly on the mechanically extracted executable Lean 4
     definitions (zero hand-transcribed abstraction gap), guarded by CI drift checks (`--check`)
     and a 20,000-vector Lean 4 ↔ C99 differential oracle.

## 2. Canonical Standalone `.lean` Template (`fmx-lean-v1`)

```lean
-- fermix1 emit-lean schema: fmx-lean-v1
-- function: <module>::<fn_name>
-- span: <file>:<line>:<col>
-- obligation_id: <nat>

namespace FermixObligation

abbrev I64 := BitVec 64

/-- Exported proof obligation #<nat> for `static requires <lhs> <op> <rhs>`. -/
theorem obligation_0
    (x y : I64)
    (hx_lo : (0 : Int) ≤ x.toInt)
    (hx_hi : x.toInt ≤ 10)
    (hy_lo : (11 : Int) ≤ y.toInt)
    (hy_hi : y.toInt ≤ 20) :
    x.toInt < y.toInt := by
  omega

#print axioms obligation_0

end FermixObligation
```

## 3. Standalone Verification (`fmx-lean-v1`)

Any emitted and discharged `fmx-lean-v1` `.lean` file can be verified directly with Lean 4 and
[scripts/verify_emitted_lean.py](../scripts/verify_emitted_lean.py):

```bash
python3 scripts/verify_emitted_lean.py path/to/obligation_0.lean
```

The verifier enforces:
- Header marker `-- fermix1 emit-lean schema: fmx-lean-v1` is present;
- Zero `import` statements (strictly standalone);
- Zero `sorry`, `admit`, `native_decide`, or custom `axiom` tokens outside comments;
- Clean compilation under `lean -D warningAsError=true`;
- Every `#print axioms` output stays within `{propext, Quot.sound, Classical.choice}`.

## 4. Implementation-Level Functional Extraction Contract (`fmx-lean-v2`)

`fmx-lean-v2` extends proof export from isolated `static requires` obligations to direct 1-to-1
functional extraction of pure-Fermix (`--profile=verify`, `@no_recursion`, zero `raw`, zero heap)
kernel modules into executable Lean 4 definitions.

### 4.1 Extraction Markers & Sync Protocol

Target Lean 4 modules embed the mechanically extracted block between exact delimiter comments
maintained by [bridge/fmx_to_lean.py](../bridge/fmx_to_lean.py):

```lean
-- BEGIN EXTRACTED (bridge/fmx_to_lean.py --sync)
...
-- END EXTRACTED (bridge/fmx_to_lean.py --sync)
```

Everything inside the markers is overwritten deterministically by `--sync` and checked for exact
byte-for-byte equality by `--check`. Security and safety theorems live below `-- END EXTRACTED` in
the same namespace and operate directly on the extracted `def`s.

### 4.2 Supported Pure-Fermix → Lean 4 Schema Mapping

| Fermix construct (`--profile=verify`) | Extracted Lean 4 representation (`fmx-lean-v2`) |
| :--- | :--- |
| `u8`, `u32`, `u64` | `UInt8`, `UInt32`, `UInt64` |
| `[u8]`, `[u32]` | `Array UInt8`, `Array UInt32` |
| `pub enum E { V0, V1, ... }` | `inductive E` (`deriving DecidableEq, Repr, BEq`), `Inhabited E`, and `E.toNat : E → Nat` |
| `pub frozen struct S { f : T, ... }` | `structure S` (`deriving DecidableEq, Repr, BEq`) and `Inhabited S` |
| `@no_recursion export "C" fn f(...) -> R` | Total pure `def f (...) : R := ...` |
| `@checked_mul.[u32](a, b, inout v)` / `@checked_add.[u32](a, b, inout v)` | `match checkedMulU32 a b with` / `match checkedAddU32 a b with` (`Option UInt32`) |
| `var x: T = @zeroed()` | `let x : T := default` |
| `s.len as u32`, `s[i]`, `&` | `(UInt32.ofNat s.size)`, `(s.getD (i).toNat 0)`, `&&&` |
| `v.field = rhs` | `let v := { v with field := rhs }` |
| `if cond { ... }` / `match scrut { Pat => { ... } }` | Pure Lean `if ... then ... else ...` / `match ... with` |

#### 4.2.1 F-Core v2 Four-Table Mapping (Lean 4 landed; extractor pending — `fermix#167`)

> **Status:** The Lean 4 formalization has landed in `FermixFormal/FCoreV2.lean`,
> `FCoreV2Lowering.lean`, `FCoreV2C23Bridge.lean`, `FCoreV2PureExprAnf.lean`,
> `FCoreV2ControlExprAndCast.lean`, and `FCoreV2TrappingAndShortCircuit.lean`. `bridge/fmx_to_lean.py`
> extractor support and `TvCli.lean` `kind: "fcore-v2"` decoding are not yet implemented.

Planned F-Core v2 lowering supplies four well-formed metadata tables that map into Lean 4 data types
without external dependencies:

| F-Core v2 table | Draft Lean 4 mapping | Intended well-formedness invariant |
| :--- | :--- | :--- |
| Type table | `inductive FCoreType` / `structure TypeEntry` indexed by `Nat` id | unique ids; fixed widths for integers; no unconstrained raw/float type escapes |
| Function table | `structure FunctionEntry` with signature and table `typeId` references | every referenced `typeId` exists; entry/body linkage is closed |
| Symbol table | `structure SymbolEntry` with SSA/local `symbolId`, `typeId`, drop/uninit flags | unique `symbolId` per function; every `typeId` resolves; drop/uninit flags agree with type table |
| CFG / block-layout table | `structure BlockEntry` with successor list and terminator | at least one block; entry block exists; all successor block ids resolve; terminators match edge shape |

The planned witness contract is sketched (as a draft) in
[docs/TRANSLATION_VALIDATION_SCHEMA.md](TRANSLATION_VALIDATION_SCHEMA.md) under `kind: "fcore-v2"`.

#### 4.2.2 Radix-Independent `Simd[T, N]` Mapping (Lean 4 landed; extractor pending — `fermix#167`)

> **Status:** The Lean 4 formalization has landed in `FermixFormal/SimdVec.lean` and
> `FermixFormal/SimdPow2TailEquiv.lean`. `bridge/fmx_to_lean.py` extractor support and `TvCli.lean`
> `kind: "simd-vec"` decoding are not yet implemented.

Planned `Simd[T, N]` extraction is radix-independent and width-exact:

- Represent lanes as `Vector T N` or equivalently `Fin N → BitVec w` (where `w` is the exact element
  bit width for `T ∈ {u8, u16, u32, u64, i8, i16, i32, i64}`), avoiding any host-endianness or
  machine-width assumption.
- Lane operations are defined per-lane on `BitVec w` with explicit wrap/bitwise semantics
  (`add_wrapv`, `sub_wrapv`, `mul_wrapv`, `and`, `or`, `xor`, `shl`, `shr`, `load`, `store`).
- **Floating-point reassociation redline:** MUST NOT introduce floating-point associativity or
  distributivity axioms (or any custom `axiom`) to justify SIMD vectorization. Only kernel-proved
  laws over `{propext, Quot.sound, Classical.choice}` are admissible.
- The planned draft schema appears under `kind: "simd-vec"` in
  [docs/TRANSLATION_VALIDATION_SCHEMA.md](TRANSLATION_VALIDATION_SCHEMA.md).

### 4.3 Reference Bridge & Verification Gate (`fmx-lean-v2`)

The canonical `fmx-lean-v2` reference pair in this repository is
[bridge/cap_kernel.fmx](../bridge/cap_kernel.fmx) ↔
[FermixFormal/CapKernelBridge.lean](../FermixFormal/CapKernelBridge.lean), which proves
`cap_attenuate_monotonic`, `cap_verify_mul_overflow_safe`, `cap_verify_ok_sound`, and
`cap_derive_no_escalation` directly on the extracted `CapTable` functions.

Verify an `fmx-lean-v2` bridge with:

```bash
# 1. Fail if the Lean 4 extracted block drifted from the .fmx implementation
python3 bridge/fmx_to_lean.py bridge/cap_kernel.fmx --check FermixFormal/CapKernelBridge.lean

# 2. Run the 20,000-vector adversarial Lean 4 oracle (pass --fermix1 /path/to/fermix1 for C99 diff)
python3 bridge/verify_bridge.py

# 3. Verify theorems under Lean 4's pure kernel and axiom audit
lake build -KwarningAsError=true FermixFormalCore Solution SpecCheck
python3 scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice
```
