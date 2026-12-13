import FermixFormal.Types
import FermixFormal.Interval

/-!
# `FermixFormal.EmitLean` — Standalone `.lean` Proof-Obligation Export Contract (`fermix1 emit-lean`)

Formalizes the proof-obligation export contract for `fermix1 emit-lean` (`fermix#34` G7, ADR-04/05):
- When a `static requires` contract evaluates to `ContractVerdict.unknown` in the compiler's
  `BitVec 64` interval domain, `fermix1 emit-lean` emits a standalone, zero-dependency `.lean`
  file conforming to schema `"fmx-lean-v1"`.
- Models the exported obligation (`ProofObligation`) consisting of variable interval hypotheses
  and a target `BitVec 64` comparison (`CmpOp`).
- Proves (`emit_lean_discharge_sound`): discharging an exported `ProofObligation` in Lean 4
  guarantees the concrete `BitVec 64` contract holds for every runtime valuation consistent
  with the compiler's interval facts (justifying static elision of runtime checks).
- Proves (`emit_lean_proven_implies_obligation_holds`): any contract already proven by
  `Interval.evalCmp` automatically satisfies `ObligationHolds`.
- Exhibits an `Unknown` verdict witness (`emit_lean_unknown_needs_export`) that triggers export.
-/

namespace FermixFormal.EmitLean

/-- Canonical schema version string emitted in the header of `fermix1 emit-lean` files. -/
def OBLIGATION_SCHEMA_VERSION : String := "fmx-lean-v1"

/-- A single interval hypothesis `x ∈ iv` exported for variable `varId`. -/
structure VarBound where
  varId : VarId
  interval : Interval.Interval
  deriving DecidableEq, Repr

/-- Standalone proof obligation exported by `fermix1 emit-lean` when `static requires` is `Unknown`. -/
structure ProofObligation where
  id : Nat
  schemaVersion : String
  hyps : List VarBound
  op : Interval.CmpOp
  lhs : VarId
  rhs : VarId
  deriving DecidableEq, Repr

/-- Runtime valuation `ρ` satisfies all compiler-exported interval hypotheses `hyps`. -/
def EnvSatisfies (hyps : List VarBound) (ρ : VarId → Interval.I64) : Prop :=
  ∀ b ∈ hyps, b.interval.contains (ρ b.varId)

/-- Semantic validity of an exported `ProofObligation`: for every `BitVec 64` valuation
consistent with the hypotheses, the concrete `static requires` predicate evaluates to `true`. -/
def ObligationHolds (ob : ProofObligation) : Prop :=
  ∀ ρ : VarId → Interval.I64,
    EnvSatisfies ob.hyps ρ → ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true

/-- Predicate determining when `fermix1 emit-lean` should emit an external `.lean` obligation. -/
def NeedsExport (verdict : Interval.ContractVerdict) : Bool :=
  verdict == .unknown

/-- Main Theorem (`fermix1 emit-lean` Discharge Soundness):
If an exported obligation is discharged (`ObligationHolds ob`), then for every runtime state
matching the compiler's interval environment, the concrete `static requires` check holds. -/
theorem emit_lean_discharge_sound {ob : ProofObligation} (hdis : ObligationHolds ob)
    {ρ : VarId → Interval.I64} (henv : EnvSatisfies ob.hyps ρ) :
    ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true :=
  hdis ρ henv

/-- Consistency Theorem: if the compiler's own `Interval.evalCmp` already proves `ob.op` from
the exported hypotheses for `ob.lhs` and `ob.rhs`, then `ObligationHolds ob` holds directly. -/
theorem emit_lean_proven_implies_obligation_holds
    {ob : ProofObligation} {ivL ivR : Interval.Interval}
    (hl : ⟨ob.lhs, ivL⟩ ∈ ob.hyps) (hr : ⟨ob.rhs, ivR⟩ ∈ ob.hyps)
    (hprov : Interval.evalCmp ob.op ivL ivR = .proven) :
    ObligationHolds ob := by
  intro ρ henv
  have hL : ivL.contains (ρ ob.lhs) := henv ⟨ob.lhs, ivL⟩ hl
  have hR : ivR.contains (ρ ob.rhs) := henv ⟨ob.rhs, ivR⟩ hr
  exact (Interval.eval_cmp_sound ob.op ivL ivR (ρ ob.lhs) (ρ ob.rhs) hL hR).1 hprov

/-- Concrete trigger witness: overlapping intervals `[0, 10] < [5, 15]` yield `Unknown`,
which triggers `fermix1 emit-lean` export (`NeedsExport = true`). -/
theorem emit_lean_unknown_needs_export :
    NeedsExport (Interval.evalCmp .lt (Interval.Interval.range 0 10) (Interval.Interval.range 5 15)) = true := by
  decide

end FermixFormal.EmitLean
