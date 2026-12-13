# `fermix1 emit-lean` Proof-Obligation Export Contract (`fmx-lean-v1`)

This document specifies the minimal, zero-external-dependency `.lean` proof-obligation format emitted by `fermix1 emit-lean` when a `static requires` contract evaluates to `ContractVerdict.unknown` in Fermix's `BitVec 64` interval domain (aligned with [FermixFormal/EmitLean.lean](../FermixFormal/EmitLean.lean) and `fermix#34` G7).

## 1. Design Principles

1. **Zero external dependencies**: Emitted `.lean` files MUST NOT `import` Mathlib, `FermixFormal`, or any external package. They rely exclusively on the Lean 4 standard library (`BitVec 64`, `Int`, `omega`, `grind`, `decide`).
2. **Pure-kernel verification**: Discharged obligation files MUST contain zero `sorry`, zero `admit`, zero `native_decide`, and zero custom `axiom` declarations, with axioms strictly within `{propext, Quot.sound, Classical.choice}`.
3. **Soundness bridge**: As proved in `FermixFormal.EmitLean.emit_lean_discharge_sound`, proving the exported obligation theorem implies that the concrete `static requires` comparison holds for every runtime `BitVec 64` valuation matching the compiler's interval hypotheses.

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

## 3. Standalone Verification

Any emitted and discharged `.lean` file can be verified directly with Lean 4 and [scripts/verify_emitted_lean.py](../scripts/verify_emitted_lean.py):

```bash
python3 scripts/verify_emitted_lean.py path/to/obligation_0.lean
```

The verifier enforces:
- Header marker `-- fermix1 emit-lean schema: fmx-lean-v1` is present;
- Zero `import` statements (strictly standalone);
- Zero `sorry`, `admit`, `native_decide`, or custom `axiom` tokens outside comments;
- Clean compilation under `lean -D warningAsError=true`;
- Every `#print axioms` output stays within `{propext, Quot.sound, Classical.choice}`.
