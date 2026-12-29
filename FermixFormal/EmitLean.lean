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

/-! ## Non-Vacuous Operational Soundness (`#139` Upgrade) -/

/-- Looks up the interval hypothesis recorded for `vid` in `hyps`, defaulting to `Interval.top`. -/
def lookupInterval (hyps : List VarBound) (vid : VarId) : Interval.Interval :=
  match hyps with
  | [] => Interval.Interval.top
  | b :: rest => if b.varId == vid then b.interval else lookupInterval rest vid

private theorem lookupInterval_sound (hyps : List VarBound) (ρ : VarId → Interval.I64)
    (vid : VarId) (henv : EnvSatisfies hyps ρ) :
    (lookupInterval hyps vid).contains (ρ vid) := by
  induction hyps with
  | nil => exact Interval.Interval.top_contains (ρ vid)
  | cons b rest ih =>
      unfold lookupInterval
      by_cases h : b.varId = vid
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte]
        exact henv b (List.mem_cons_self ..)
      · have hne : (b.varId == vid) = false := beq_false_of_ne h
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun b' hb' => henv b' (List.mem_cons_of_mem b hb'))

/-- Evaluates a `ProofObligation` in the compiler's `BitVec 64` interval abstract domain. -/
def evalExportedVerdict (ob : ProofObligation) : Interval.ContractVerdict :=
  Interval.evalCmp ob.op (lookupInterval ob.hyps ob.lhs) (lookupInterval ob.hyps ob.rhs)

/-- Non-vacuous soundness connecting the executable interval checker (`evalExportedVerdict`)
to concrete `BitVec 64` evaluation across every matching runtime environment. -/
theorem stmt_emit_lean_verdict_sound (ob : ProofObligation)
    (hprov : evalExportedVerdict ob = .proven)
    (ρ : VarId → Interval.I64) (henv : EnvSatisfies ob.hyps ρ) :
    ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true := by
  have hL := lookupInterval_sound ob.hyps ρ ob.lhs henv
  have hR := lookupInterval_sound ob.hyps ρ ob.rhs henv
  exact (Interval.eval_cmp_sound ob.op _ _ (ρ ob.lhs) (ρ ob.rhs) hL hR).1 hprov

/-- Positive witness: non-overlapping intervals `x ∈ [0, 9]`, `y ∈ [10, 20]` cause
`evalExportedVerdict` to return `.proven` for `x < y`, and concrete valuation `ρ = (5, 12)`
satisfies both hypotheses and `evalConcrete`. -/
theorem stmt_emit_lean_verdict_pos_witness :
    ∃ (ob : ProofObligation) (ρ : VarId → Interval.I64),
      ob.schemaVersion = OBLIGATION_SCHEMA_VERSION ∧
      evalExportedVerdict ob = .proven ∧
      EnvSatisfies ob.hyps ρ ∧
      ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true := by
  let ob : ProofObligation := {
    id := 1
    schemaVersion := OBLIGATION_SCHEMA_VERSION
    hyps := [⟨0, Interval.Interval.range 0 9⟩, ⟨1, Interval.Interval.range 10 20⟩]
    op := .lt
    lhs := 0
    rhs := 1
  }
  let ρ : VarId → Interval.I64 := fun v => if v = 0 then (5 : Interval.I64) else (12 : Interval.I64)
  have hprov : evalExportedVerdict ob = .proven := by decide
  have henv : EnvSatisfies ob.hyps ρ := by
    intro b hb
    simp [ob] at hb
    rcases hb with rfl | rfl <;> simp [ρ, Interval.Interval.range, Interval.Interval.contains]
  exact ⟨ob, ρ, rfl, hprov, henv, stmt_emit_lean_verdict_sound ob hprov ρ henv⟩

/-- Negative counterexample: removing the upper bound on `lhs` drops `evalExportedVerdict` to
`.unknown` and admits a concrete valuation `(15, 12)` that falsifies `x < y`. -/
theorem stmt_emit_lean_verdict_neg_witness :
    ∃ (ob : ProofObligation) (ρ : VarId → Interval.I64),
      evalExportedVerdict ob ≠ .proven ∧
      EnvSatisfies ob.hyps ρ ∧
      ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = false := by
  let ob : ProofObligation := {
    id := 2
    schemaVersion := OBLIGATION_SCHEMA_VERSION
    hyps := [⟨1, Interval.Interval.range 10 20⟩]
    op := .lt
    lhs := 0
    rhs := 1
  }
  let ρ : VarId → Interval.I64 := fun v => if v = 0 then (15 : Interval.I64) else (12 : Interval.I64)
  refine ⟨ob, ρ, by decide, ?_, by decide⟩
  intro b hb
  simp [ob] at hb
  subst hb
  simp [ρ, Interval.Interval.range, Interval.Interval.contains]

end FermixFormal.EmitLean
