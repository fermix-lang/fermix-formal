import FermixFormal.VerifiedLowering
import FermixFormal.VerifiedDropBceLowering
import FermixFormal.DynamicCursorBce

/-!
# `FermixFormal.TranslationValidator` — Verified Translation Validation Core (`fmx-tv-v1` & `fmx-tv-v2`)

Pure-kernel translation validator core over `FermixFormal.VerifiedLowering` (`fmx-tv-v1`),
`FermixFormal.VerifiedDropBceLowering` (`fmx-tv-v2`: `drop` and `bce`), and
`FermixFormal.DynamicCursorBce` (`fmx-tv-v2`: `cursor-bce`).
Zero external dependencies, zero `IO`, zero `sorry`, and zero custom axioms.

## Architecture
- **Pure-kernel core (this module, part of `FermixFormalCore`)**:
  - `fmx-tv-v1` (`defer` / `errdefer` / `@builtin` / `sinkReinit`):
    `ValidationResult` and `validateWitness : SurfStmt → CoreStmt → ValidationResult`.
  - `fmx-tv-v2` (`kind: "drop"` — automatic `_fmx_drop_<x>` drop-flag lowering):
    `DropValidationResult` and `validateDropWitness : DropSurfStmt → DropCoreStmt → DropValidationResult`.
  - `fmx-tv-v2` (`kind: "bce"` — interval-guarded bounds-check elimination):
    `BceValidationResult` and `validateBceWitness : BceSurfStmt → BceCoreStmt → BceValidationResult`.
  All soundness, completeness, mismatch characterization, and regression-rejection theorems are
  audited by `AuditAxioms.lean`, `SpecCheck.lean`, and `leanchecker FermixFormalCore`.
- **CLI & JSON I/O wrapper (`TvCli.lean`, built as `lake exe fmx-tv`)**:
  Decodes `fmx-tv-v1` and `fmx-tv-v2` JSON witness files (`docs/TRANSLATION_VALIDATION_SCHEMA.md`)
  and delegates directly to `validateWitness`, `validateDropWitness`, and `validateBceWitness`.

## Key Theorems
### `fmx-tv-v1` (`defer` / `errdefer` / `@builtin` / `sinkReinit`)
1. `validateWitness_sound`: passing validation certifies `evalCore core = evalSurfProgram surf`.
2. `validateWitness_iff`: exact biconditional characterization of `validateWitness`.
3. `validateWitness_complete_for_ref`: `lowerProgram` always passes translation validation.
4. `validateWitness_mismatch_sound`: `.mismatch exp act` certifies `exp`, `act`, and `act ≠ exp`.
5. `validateWitness_rejects_dropped_defer_builtin` (+ concrete LIFO / `errdefer` / `sinkReinit` witnesses).

### `fmx-tv-v2` (`kind: "drop"`)
6. `validateDropWitness_sound`: passing validation certifies `evalDropCore core = evalDropSurfProgram surf`.
7. `validateDropWitness_iff`: exact biconditional characterization of `validateDropWitness`.
8. `validateDropWitness_complete_for_ref`: `lowerDropProgram` always passes translation validation.
9. `validateDropWitness_mismatch_sound`: `.mismatch exp act` certifies `exp`, `act`, and `act ≠ exp`.
10. `validateDropWitness_rejects_double_drop` & `validateDropWitness_rejects_missed_drop`:
    counterexample theorems rejecting drop-after-move / double-drop and missed scope-exit drops.

### `fmx-tv-v2` (`kind: "bce"`)
11. `validateBceWitness_sound`: passing validation certifies `evalBceCore core = evalBceSurf surf`.
12. `validateBceWitness_iff`: exact biconditional characterization of `validateBceWitness`.
13. `validateBceWitness_complete_for_ref`: `lowerBceStmt` always passes translation validation.
14. `validateBceWitness_mismatch_sound`: `.mismatch exp act` certifies `exp`, `act`, and `act ≠ exp`.
15. `validateBceWitness_rejects_unguarded_oob_bce` & `validateBceWitness_rejects_elided_guard_oob_bce`:
    counterexample theorems rejecting unguarded out-of-bounds BCE (`bound = 4`, `len = 3`).
-/

namespace FermixFormal.TranslationValidator

open FermixFormal.VerifiedLowering
open FermixFormal.VerifiedDropBceLowering
open FermixFormal.DynamicCursorBce

/-! ## 1. `fmx-tv-v1` Validation Verdict & Total Kernel Validator -/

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

/-! ## 2. `fmx-tv-v1` Soundness, Completeness, and Mismatch Characterization -/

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

/-! ## 3. `fmx-tv-v1` Counterexample & Bug-Catching Theorems -/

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

/-! ## 4. `fmx-tv-v2` Drop-Flag Validator (`kind: "drop"`) -/

/-- Result of validating a candidate lowered `DropCoreStmt` against its source `DropSurfStmt`. -/
inductive DropValidationResult where
  | ok
  | mismatch (expected actual : List DropEvent)
  deriving Repr, DecidableEq

/-- Boolean convenience predicate for `DropValidationResult`. -/
def DropValidationResult.isOk : DropValidationResult → Bool
  | .ok => true
  | .mismatch _ _ => false

/-- Pure-kernel translation validator comparing the observable drop trace of a candidate
compiler-lowered `DropCoreStmt` against the ownership-tracked surface semantics
`evalDropSurfProgram`. -/
def validateDropWitness (surf : DropSurfStmt) (core : DropCoreStmt) : DropValidationResult :=
  if evalDropCore core = evalDropSurfProgram surf then
    .ok
  else
    .mismatch (evalDropSurfProgram surf) (evalDropCore core)

/-- Exact biconditional characterization of `validateDropWitness`. -/
theorem validateDropWitness_iff (surf : DropSurfStmt) (core : DropCoreStmt) :
    validateDropWitness surf core = .ok ↔ evalDropCore core = evalDropSurfProgram surf := by
  simp only [validateDropWitness]
  split <;> simp_all

/-- Theorem 5 (Drop-Flag Translation Validation Soundness):
If `validateDropWitness surf core = .ok`, then `evalDropCore core = evalDropSurfProgram surf` —
certifying identical observable destructor traces across conditional moves, overwrites, and
LIFO scope unwinding. -/
theorem validateDropWitness_sound (surf : DropSurfStmt) (core : DropCoreStmt)
    (h : validateDropWitness surf core = .ok) :
    evalDropCore core = evalDropSurfProgram surf :=
  (validateDropWitness_iff surf core).mp h

/-- Theorem 6 (Drop-Flag Completeness for Reference Lowering):
The verified reference drop-flag lowering `lowerDropProgram` always passes validation. -/
theorem validateDropWitness_complete_for_ref (surf : DropSurfStmt) :
    validateDropWitness surf (lowerDropProgram surf) = .ok := by
  rw [validateDropWitness_iff]
  exact dropFlag_lowering_preserves_trace surf

/-- Mismatch characterization for `validateDropWitness`. -/
theorem validateDropWitness_mismatch_sound (surf : DropSurfStmt) (core : DropCoreStmt)
    (exp act : List DropEvent)
    (h : validateDropWitness surf core = .mismatch exp act) :
    exp = evalDropSurfProgram surf ∧ act = evalDropCore core ∧ act ≠ exp := by
  simp only [validateDropWitness] at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl, ‹_›⟩

/-- Counterexample (Double-Drop / Drop-After-Move Rejection):
If a buggy compiler omits `flagClear 0` on `sinkMove 0` inside `branch true`, variable `0` is
erroneously dropped at scope exit after having been moved; `validateDropWitness` rejects it. -/
theorem validateDropWitness_rejects_double_drop :
    let prog : DropSurfStmt := .seq (.varDecl 0) (.branch true (.sinkMove 0) .skip)
    let buggyCore : DropCoreStmt :=
      .seq (.flagSet 0) (.seq (.branch true .skip .skip) (.ifFlagDrop 0))
    validateDropWitness prog buggyCore = .mismatch [] [.evDrop 0] := by
  decide

/-- Counterexample (Missed Scope-Exit Drop Rejection):
If a buggy compiler omits `ifFlagDrop 0` at scope exit when variable `0` remained live
(`branch false`), `validateDropWitness` rejects the leaked resource. -/
theorem validateDropWitness_rejects_missed_drop :
    let prog : DropSurfStmt := .seq (.varDecl 0) (.branch false (.sinkMove 0) .skip)
    let buggyCore : DropCoreStmt :=
      .seq (.flagSet 0) (.branch false (.flagClear 0) .skip)
    validateDropWitness prog buggyCore = .mismatch [.evDrop 0] [] := by
  decide

/-! ## 5. `fmx-tv-v2` Interval-Guarded BCE Validator (`kind: "bce"`) -/

/-- Result of validating a candidate lowered `BceCoreStmt` against its source `BceSurfStmt`. -/
inductive BceValidationResult where
  | ok
  | mismatch (expected actual : BceOutcome × List BceEvent)
  deriving Repr, DecidableEq

/-- Boolean convenience predicate for `BceValidationResult`. -/
def BceValidationResult.isOk : BceValidationResult → Bool
  | .ok => true
  | .mismatch _ _ => false

/-- Pure-kernel translation validator comparing the observable outcome and slice-access trace
of a candidate compiler-lowered `BceCoreStmt` against the checked surface semantics
`evalBceSurf`. -/
def validateBceWitness (surf : BceSurfStmt) (core : BceCoreStmt) : BceValidationResult :=
  if evalBceCore core = evalBceSurf surf then
    .ok
  else
    .mismatch (evalBceSurf surf) (evalBceCore core)

/-- Exact biconditional characterization of `validateBceWitness`. -/
theorem validateBceWitness_iff (surf : BceSurfStmt) (core : BceCoreStmt) :
    validateBceWitness surf core = .ok ↔ evalBceCore core = evalBceSurf surf := by
  simp only [validateBceWitness]
  split <;> simp_all

/-- Theorem 7 (BCE Translation Validation Soundness):
If `validateBceWitness surf core = .ok`, then `evalBceCore core = evalBceSurf surf` —
certifying identical trap behavior and slice-access event trace. -/
theorem validateBceWitness_sound (surf : BceSurfStmt) (core : BceCoreStmt)
    (h : validateBceWitness surf core = .ok) :
    evalBceCore core = evalBceSurf surf :=
  (validateBceWitness_iff surf core).mp h

/-- Theorem 8 (BCE Completeness for Reference Lowering):
The verified reference BCE lowering `lowerBceStmt` always passes validation. -/
theorem validateBceWitness_complete_for_ref (surf : BceSurfStmt) :
    validateBceWitness surf (lowerBceStmt surf) = .ok := by
  rw [validateBceWitness_iff]
  exact lowerBce_preserves_semantics surf

/-- Mismatch characterization for `validateBceWitness`. -/
theorem validateBceWitness_mismatch_sound (surf : BceSurfStmt) (core : BceCoreStmt)
    (exp act : BceOutcome × List BceEvent)
    (h : validateBceWitness surf core = .mismatch exp act) :
    exp = evalBceSurf surf ∧ act = evalBceCore core ∧ act ≠ exp := by
  simp only [validateBceWitness] at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl, ‹_›⟩

/-- Counterexample (Unguarded Out-of-Bounds BCE Rejection, `bound = 4`, `len = 3`):
Eliding bounds checks on `checkedLoop 4 3` without a dominating `bound ≤ len` guard diverges
from surface semantics (surface traps with `oobTrap 3 3`, buggy unchecked loop silently
accesses index `3`); `validateBceWitness` rejects it. -/
theorem validateBceWitness_rejects_unguarded_oob_bce :
    validateBceWitness (.checkedLoop 4 3) (.uncheckedLoop 4) =
      .mismatch
        (.oobTrap 3 3, [.evAccess 0, .evAccess 1, .evAccess 2])
        (.ok, [.evAccess 0, .evAccess 1, .evAccess 2, .evAccess 3]) := by
  decide

/-- Counterexample (Elided Guard Out-of-Bounds BCE Rejection, `bound = 4`, `len = 3`):
Lowering a guarded loop `ifBoundLeLen 4 3 (checkedLoop 4 3)` to an unguarded `uncheckedLoop 4`
diverges from surface semantics (surface skips the loop cleanly with `(.ok, [])`, while buggy
unguarded lowering executes 4 unchecked accesses); `validateBceWitness` rejects it. -/
theorem validateBceWitness_rejects_elided_guard_oob_bce :
    validateBceWitness (.ifBoundLeLen 4 3 (.checkedLoop 4 3)) (.uncheckedLoop 4) =
      .mismatch
        (.ok, [])
        (.ok, [.evAccess 0, .evAccess 1, .evAccess 2, .evAccess 3]) := by
  decide


/-! ## 6. `fmx-tv-v2` Dynamic Cursor-Guard BCE Validator (`kind: "cursor-bce"`) -/

/-- Supported cursor-guard access operations in `fmx-tv-v2` `kind: "cursor-bce"`. -/
inductive CursorAccessOp where
  | idx
  | loadU16Le
  | loadU32Le
  | loadU64Le
  | copy8
  | copy16
  deriving Repr, DecidableEq

/-- Required byte width for each `CursorAccessOp`. -/
def CursorAccessOp.expectedWidth : CursorAccessOp → Nat
  | .idx => 1
  | .loadU16Le => 2
  | .loadU32Le => 4
  | .loadU64Le => 8
  | .copy8 => 8
  | .copy16 => 16

/-- Dominating dynamic cursor guard `{ pos, margin, len }`. -/
structure CursorGuardSpec where
  pos : Nat
  margin : Nat
  len : Nat
  deriving Repr, DecidableEq

/-- Individual cursor access witness entry `{ op, offset, width, elided }`. -/
structure CursorAccessSpec where
  op : CursorAccessOp
  offset : Nat
  width : Nat
  elided : Bool
  deriving Repr, DecidableEq

/-- Failure diagnostic when a `cursor-bce` access entry violates validation rules. -/
inductive CursorBceFailure where
  | widthMismatch (index : Nat) (op : CursorAccessOp) (expected actual : Nat)
  | guardViolated (index : Nat) (pos margin len : Nat)
  | offsetOutOfMargin (index : Nat) (offset width margin : Nat)
  deriving Repr, DecidableEq

/-- Result of validating a `fmx-tv-v2` `kind: "cursor-bce"` witness. -/
inductive CursorBceValidationResult where
  | ok
  | invalid (failure : CursorBceFailure)
  deriving Repr, DecidableEq

/-- Boolean convenience predicate for `CursorBceValidationResult`. -/
def CursorBceValidationResult.isOk : CursorBceValidationResult → Bool
  | .ok => true
  | .invalid _ => false

/-- Declarative validity predicate for a single cursor access entry under `g`:
1. `a.width = a.op.expectedWidth`, AND
2. if `a.elided = true`, then `CursorGuard g.pos g.margin g.len` (`pos + margin ≤ len`) and
   `a.offset + a.width ≤ g.margin`.
Non-elided accesses (`elided = false`) retain a runtime bounds check and are always safe. -/
def cursorAccessValid (g : CursorGuardSpec) (a : CursorAccessSpec) : Prop :=
  a.width = a.op.expectedWidth ∧
  (a.elided = true → CursorGuard g.pos g.margin g.len ∧ a.offset + a.width ≤ g.margin)

/-- Validate a single `CursorAccessSpec` at position `idx` under `g`. -/
def validateCursorAccess (g : CursorGuardSpec) (idx : Nat) (a : CursorAccessSpec) :
    CursorBceValidationResult :=
  if a.width = a.op.expectedWidth then
    if a.elided then
      if g.pos + g.margin ≤ g.len then
        if a.offset + a.width ≤ g.margin then
          .ok
        else
          .invalid (.offsetOutOfMargin idx a.offset a.width g.margin)
      else
        .invalid (.guardViolated idx g.pos g.margin g.len)
    else
      .ok
  else
    .invalid (.widthMismatch idx a.op a.op.expectedWidth a.width)

/-- Indexed helper validating a list of `CursorAccessSpec` entries left-to-right. -/
def validateCursorBceWitnessAux (g : CursorGuardSpec) (idx : Nat) :
    List CursorAccessSpec → CursorBceValidationResult
  | [] => .ok
  | a :: rest =>
      match validateCursorAccess g idx a with
      | .ok => validateCursorBceWitnessAux g (idx + 1) rest
      | .invalid f => .invalid f

/-- Pure-kernel translation validator for `fmx-tv-v2` `kind: "cursor-bce"` witnesses. -/
def validateCursorBceWitness (g : CursorGuardSpec) (accesses : List CursorAccessSpec) :
    CursorBceValidationResult :=
  validateCursorBceWitnessAux g 0 accesses

/-- Exact biconditional characterization of `validateCursorAccess`. -/
theorem validateCursorAccess_iff (g : CursorGuardSpec) (idx : Nat) (a : CursorAccessSpec) :
    validateCursorAccess g idx a = .ok ↔ cursorAccessValid g a := by
  unfold validateCursorAccess cursorAccessValid CursorGuard
  by_cases hw : a.width = a.op.expectedWidth
  · cases he : a.elided
    · simp [hw]
    · by_cases hg : g.pos + g.margin ≤ g.len
      · split <;> simp [*]
      · simp [hw, hg]
  · simp [hw]

/-- Helper: indexed `validateCursorBceWitnessAux` returns `.ok` iff every entry is valid. -/
theorem validateCursorBceWitnessAux_iff (g : CursorGuardSpec) (accesses : List CursorAccessSpec) :
    ∀ idx, validateCursorBceWitnessAux g idx accesses = .ok ↔
      ∀ a ∈ accesses, cursorAccessValid g a := by
  induction accesses with
  | nil =>
      intro idx
      simp [validateCursorBceWitnessAux]
  | cons a rest ih =>
      intro idx
      simp only [validateCursorBceWitnessAux, List.mem_cons, forall_eq_or_imp]
      cases hAcc : validateCursorAccess g idx a with
      | ok =>
          have hValid : cursorAccessValid g a := (validateCursorAccess_iff g idx a).mp hAcc
          rw [ih (idx + 1)]
          exact ⟨fun hRest => ⟨hValid, hRest⟩, fun ⟨_, hRest⟩ => hRest⟩
      | invalid f =>
          constructor
          · intro hContra
            cases hContra
          · intro ⟨hValid, _⟩
            have hOk : validateCursorAccess g idx a = .ok :=
              (validateCursorAccess_iff g idx a).mpr hValid
            rw [hOk] at hAcc
            cases hAcc

/-- Exact biconditional characterization of `validateCursorBceWitness`. -/
theorem validateCursorBceWitness_iff (g : CursorGuardSpec) (accesses : List CursorAccessSpec) :
    validateCursorBceWitness g accesses = .ok ↔ ∀ a ∈ accesses, cursorAccessValid g a :=
  validateCursorBceWitnessAux_iff g accesses 0

/-- Theorem 9 (`cursor-bce` Translation Validation Soundness):
If `validateCursorBceWitness g accesses = .ok`, then for every entry `a ∈ accesses`:
- `a.width` matches `a.op.expectedWidth`, and
- if `a.elided = true`, then `CursorGuard g.pos g.margin g.len` holds,
  `g.pos + a.offset + a.width ≤ g.len`, and every accessed byte satisfies
  `g.pos + a.offset + j < g.len` for all `j < a.width`. -/
theorem validateCursorBceWitness_sound (g : CursorGuardSpec) (accesses : List CursorAccessSpec)
    (h : validateCursorBceWitness g accesses = .ok) :
    ∀ a ∈ accesses,
      a.width = a.op.expectedWidth ∧
      (a.elided = true →
        CursorGuard g.pos g.margin g.len ∧
        g.pos + a.offset + a.width ≤ g.len ∧
        ∀ j < a.width, g.pos + a.offset + j < g.len) := by
  have hAll := (validateCursorBceWitness_iff g accesses).mp h
  intro a ha
  rcases hAll a ha with ⟨hw, hElided⟩
  refine ⟨hw, fun hel => ?_⟩
  rcases hElided hel with ⟨hGuard, hOff⟩
  have hTotal : (g.pos + a.offset) + a.width ≤ g.len := by
    unfold CursorGuard at hGuard
    omega
  exact ⟨hGuard, hTotal, fixed_width_load_bytes_in_bounds (g.pos + a.offset) a.width g.len hTotal⟩

/-- Theorem 10 (`cursor-bce` Translation Validation Completeness):
Whenever every access in `accesses` satisfies `cursorAccessValid g a`,
`validateCursorBceWitness g accesses = .ok`. -/
theorem validateCursorBceWitness_complete (g : CursorGuardSpec) (accesses : List CursorAccessSpec)
    (h : ∀ a ∈ accesses, cursorAccessValid g a) :
    validateCursorBceWitness g accesses = .ok :=
  (validateCursorBceWitness_iff g accesses).mpr h

/-- Counterexample (Elided OOB `@load_u64_le` Rejection):
Under `guard = { pos := 0, margin := 16, len := 64 }`, an elided `@load_u64_le` at
`offset = 10` (`10 + 8 = 18 > 16`) is rejected with `.invalid (.offsetOutOfMargin 0 10 8 16)`. -/
theorem validateCursorBceWitness_rejects_elided_oob_load_u64_le :
    let g : CursorGuardSpec := { pos := 0, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 10, width := 8, elided := true }]
    validateCursorBceWitness g accesses = .invalid (.offsetOutOfMargin 0 10 8 16) := by
  decide

/-- Counterexample (Violated Cursor Guard Rejection):
When `pos + margin > len` (`56 + 16 = 72 > 64`), an elided `@load_u64_le` at `offset = 0`
is rejected with `.invalid (.guardViolated 0 56 16 64)`. -/
theorem validateCursorBceWitness_rejects_violated_guard :
    let g : CursorGuardSpec := { pos := 56, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 0, width := 8, elided := true }]
    validateCursorBceWitness g accesses = .invalid (.guardViolated 0 56 16 64) := by
  decide

/-- Counterexample (Width Mismatch Rejection):
Declaring `@load_u64_le` with `width = 4` (expected `8`) is rejected with `.widthMismatch`. -/
theorem validateCursorBceWitness_rejects_width_mismatch :
    let g : CursorGuardSpec := { pos := 0, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 0, width := 4, elided := true }]
    validateCursorBceWitness g accesses = .invalid (.widthMismatch 0 .loadU64Le 8 4) := by
  decide

/-- Non-elided accesses retain a runtime bounds check and are accepted even when
`pos + margin > len` or `offset + width > margin`, provided `width` matches `op`. -/
theorem validateCursorBceWitness_accepts_non_elided_even_when_guard_violated :
    let g : CursorGuardSpec := { pos := 60, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 20, width := 8, elided := false }]
    validateCursorBceWitness g accesses = .ok := by
  decide

end FermixFormal.TranslationValidator
