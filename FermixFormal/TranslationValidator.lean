import FermixFormal.VerifiedLowering

/-!
# `FermixFormal.TranslationValidator` — Phase 2 Verified Translation Validation Core (`fmx-tv`)

Pure-kernel translation validator core over `FermixFormal.VerifiedLowering`.
Zero external dependencies, zero `IO`, zero `sorry`, and zero custom axioms.

## Architecture
- **Pure-kernel core (this module, part of `FermixFormalCore`)**:
  Defines `ValidationResult` and the total decidable validator
  `validateWitness : SurfStmt → CoreStmt → ValidationResult`, together with machine-checked
  soundness, completeness, and regression-rejection theorems audited by `AuditAxioms.lean`,
  `SpecCheck.lean`, and `leanchecker FermixFormalCore`.
- **CLI & JSON I/O wrapper (`TvCli.lean`, built as `lake exe fmx-tv`)**:
  Decodes `fmx-tv-v1` JSON witness files (`docs/TRANSLATION_VALIDATION_SCHEMA.md`) into
  `(SurfStmt, CoreStmt)` and delegates directly to `validateWitness`.

## Key Theorems
1. `validateWitness_sound`: passing validation (`validateWitness surf core = .ok`)
   mathematically certifies `evalCore core = evalSurfProgram surf`.
2. `validateWitness_iff`: exact biconditional characterization of `validateWitness`.
3. `validateWitness_complete_for_ref`: the verified reference lowering `lowerProgram`
   always passes translation validation (`validateWitness surf (lowerProgram surf) = .ok`).
4. `validateWitness_mismatch_sound`: whenever validation fails with `.mismatch exp act`,
   `exp` is the exact surface result, `act` is the exact core result, and `act ≠ exp`.
5. `validateWitness_rejects_dropped_defer_builtin`: counterexample theorem proving
   `validateWitness` rejects any lowered `CoreStmt` that drops `@print(42)` from
   `defer @print(42); @print(1); return 0`.
-/

namespace FermixFormal.TranslationValidator

open FermixFormal.VerifiedLowering

/-! ## 1. Validation Verdict & Total Kernel Validator -/

/-- Result of validating a candidate lowered `CoreStmt` against its source `SurfStmt`. -/
inductive ValidationResult where
  | ok
  | mismatch (expected actual : Outcome × List TraceEvent)
  deriving Repr, DecidableEq

/-- Boolean convenience predicate for `ValidationResult`. -/
def ValidationResult.isOk : ValidationResult → Bool
  | .ok => true
  | .mismatch _ _ => false

/-- Pure-kernel translation validator comparing the observable outcome and trace of a
candidate compiler-lowered `CoreStmt` against the reference surface semantics
`evalSurfProgram`. -/
def validateWitness (surf : SurfStmt) (core : CoreStmt) : ValidationResult :=
  if evalCore core = evalSurfProgram surf then
    .ok
  else
    .mismatch (evalSurfProgram surf) (evalCore core)

/-! ## 2. Soundness, Completeness, and Mismatch Characterization -/

/-- Exact biconditional characterization: `validateWitness` returns `.ok` if and only if
the lowered `CoreStmt` evaluates to the exact same `(Outcome, List TraceEvent)` as the
surface program. -/
theorem validateWitness_iff (surf : SurfStmt) (core : CoreStmt) :
    validateWitness surf core = .ok ↔ evalCore core = evalSurfProgram surf := by
  simp only [validateWitness]
  split <;> simp_all

/-- Theorem 1 (Translation Validation Soundness):
If `validateWitness surf core = .ok`, then `evalCore core = evalSurfProgram surf` —
certifying identical control-flow outcome and observable `@print`/`@assert`/`@panic`/
`call`/`assign`/`drop`/`sinkReinit` event trace. -/
theorem validateWitness_sound (surf : SurfStmt) (core : CoreStmt)
    (h : validateWitness surf core = .ok) :
    evalCore core = evalSurfProgram surf :=
  (validateWitness_iff surf core).mp h

/-- Theorem 2 (Completeness for Reference Lowering):
The verified reference lowering `lowerProgram` always passes translation validation. -/
theorem validateWitness_complete_for_ref (surf : SurfStmt) :
    validateWitness surf (lowerProgram surf) = .ok := by
  rw [validateWitness_iff]
  exact lower_defer_preserves_semantics surf

/-- Theorem 3 (Mismatch Witness Soundness):
When `validateWitness` rejects a witness with `.mismatch exp act`, `exp` is the exact
surface semantics, `act` is the exact core semantics, and `act ≠ exp`. -/
theorem validateWitness_mismatch_sound (surf : SurfStmt) (core : CoreStmt)
    (exp act : Outcome × List TraceEvent)
    (h : validateWitness surf core = .mismatch exp act) :
    exp = evalSurfProgram surf ∧ act = evalCore core ∧ act ≠ exp := by
  simp only [validateWitness] at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl, ‹_›⟩

/-! ## 3. Counterexample & Bug-Catching Theorems -/

/-- Theorem 4 (Dropped `@print` in `defer` Rejection):
`validateWitness` rejects ANY lowered `CoreStmt` whose evaluation drops `@print(42)` from
`defer @print(42); @print(1); return 0`. -/
theorem validateWitness_rejects_dropped_defer_builtin (core : CoreStmt)
    (hDrop : evalCore core = (.retOk 0, [.evPrint 1])) :
    validateWitness
      (.seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0)))
      core ≠ .ok := by
  intro hOk
  have hEq := validateWitness_sound _ core hOk
  rw [hDrop] at hEq
  exact absurd hEq (by decide)

/-- Concrete mismatch witness for `buggyLowerDeferBody` dropping `@print(42)`. -/
theorem validateWitness_rejects_buggy_lower_defer_builtin :
    let prog : SurfStmt := .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    let buggyCore : CoreStmt :=
      .seq (.builtinPrint 1) (.seq (buggyLowerDeferBody (.builtinPrint 42)) (.retOk 0))
    validateWitness prog buggyCore =
      .mismatch (.retOk 0, [.evPrint 1, .evPrint 42]) (.retOk 0, [.evPrint 1]) := by
  decide

/-- Counterexample: swapped LIFO order (`[evPrint 1, evPrint 2]` instead of `[evPrint 2, evPrint 1]`)
is rejected by `validateWitness`. -/
theorem validateWitness_rejects_swapped_lifo :
    let prog : SurfStmt :=
      .seq (.defer (.builtinPrint 1)) (.seq (.defer (.builtinPrint 2)) (.retOk 0))
    let swappedCore : CoreStmt :=
      .seq (.builtinPrint 1) (.seq (.builtinPrint 2) (.retOk 0))
    validateWitness prog swappedCore =
      .mismatch (.retOk 0, [.evPrint 2, .evPrint 1]) (.retOk 0, [.evPrint 1, .evPrint 2]) := by
  decide

/-- Counterexample: `errdefer` firing erroneously on `retOk` is rejected by `validateWitness`. -/
theorem validateWitness_rejects_errdefer_on_retOk :
    let prog : SurfStmt := .seq (.errdefer (.builtinPrint 99)) (.retOk 0)
    let buggyCore : CoreStmt := .seq (.builtinPrint 99) (.retOk 0)
    validateWitness prog buggyCore =
      .mismatch (.retOk 0, []) (.retOk 0, [.evPrint 99]) := by
  decide

/-- Counterexample: dropping `sinkReinit` (or replacing it with `assign`) is rejected by
`validateWitness`. -/
theorem validateWitness_rejects_missing_sinkReinit :
    let prog : SurfStmt :=
      .seq (.defer (.builtinPrint 77)) (.seq (.sinkReinit 0 10) (.retOk 0))
    let buggyCore : CoreStmt :=
      .seq (.assign 0 10) (.seq (.builtinPrint 77) (.retOk 0))
    validateWitness prog buggyCore =
      .mismatch
        (.retOk 0, [.evDrop 0, .evSinkReinit 0 10, .evPrint 77])
        (.retOk 0, [.evAssign 0 10, .evPrint 77]) := by
  decide

end FermixFormal.TranslationValidator
