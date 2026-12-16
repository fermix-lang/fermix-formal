import FermixFormal.Interval

/-!
# `FermixFormal.FlattenAudit` — Zero-Cost Abstraction Formal Audit (`fermix#120` Z1)

Pure-kernel Lean 4 formalization of Fermix's `@flatten` zero-cost abstraction audit
contract (`fmx-tv-v3`, `kind: "flatten-audit"`), verifying that every `@flatten`-annotated
function is free of the five structural LLVM/C23 optimization blockers:
1. **No Address Escape (SROA)**: `escapeMax = NoEscape` and every symbol in `symbols` has
   `escape = NoEscape` under the escape join-semilattice `NoEscape < ArgEscape < GlobalEscape`
   (`no_escape_sroa_eligible`).
2. **No Pointer Aliasing Entanglement (Vectorization/LICM)**: `aliasingDisjoint = true`,
   reflecting MVS exclusivity and `FMX_RESTRICT` non-aliasing (`disjoint_aliasing_vectorizable`).
3. **No Unresolved Indirect Calls (Inlining/IPA)**: `indirectCallCount = 0`, ensuring all
   callees are statically direct (`direct_calls_inlinable`).
4. **No Top Wraparound Interval (SCEV)**: `topIntervalCount = 0`, ensuring induction variables
   and bounds intervals never widen to `Top` (`no_top_interval_scev_bounded`).
5. **No Implicit Effect Barriers & Zero Residual Asserts**: `effectMask = 0` (`CORE_EFF_NONE`)
   and `residualAssertCount = 0`, ensuring pure, trap-free instruction reordering
   (`pure_no_assert_reorderable`).

Functions with `flattenAnnotated = false` are permitted in the witness without failing the
audit, provided at least one function in the non-empty witness is `@flatten`-annotated.

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FermixFormal.FlattenAudit

/-! ## 1. Escape Join-Semilattice (`NoEscape < ArgEscape < GlobalEscape`) -/

/-- Escape analysis lattice for local stack/value symbols in `@flatten` functions:
`NoEscape < ArgEscape < GlobalEscape`. -/
inductive EscapeState where
  | noEscape
  | argEscape
  | globalEscape
  deriving Repr, DecidableEq

/-- Numeric rank of an `EscapeState` (`NoEscape = 0`, `ArgEscape = 1`, `GlobalEscape = 2`). -/
def EscapeState.toNat : EscapeState → Nat
  | .noEscape => 0
  | .argEscape => 1
  | .globalEscape => 2

/-- Wire-format string encoding matching `fmx-tv-v3` `kind: "flatten-audit"`. -/
def EscapeState.toString : EscapeState → String
  | .noEscape => "NoEscape"
  | .argEscape => "ArgEscape"
  | .globalEscape => "GlobalEscape"

/-- Parse a wire-format escape string into `EscapeState`. -/
def EscapeState.ofString? : String → Option EscapeState
  | "NoEscape" => some .noEscape
  | "ArgEscape" => some .argEscape
  | "GlobalEscape" => some .globalEscape
  | _ => none

/-- Partial order on `EscapeState`: `NoEscape ≤ ArgEscape ≤ GlobalEscape`. -/
def EscapeState.le (a b : EscapeState) : Prop :=
  a.toNat ≤ b.toNat

/-- Decidable Boolean order on `EscapeState`. -/
def EscapeState.ble (a b : EscapeState) : Bool :=
  decide (a.toNat ≤ b.toNat)

/-- Join (least upper bound) on `EscapeState`. -/
def EscapeState.join : EscapeState → EscapeState → EscapeState
  | .noEscape, b => b
  | a, .noEscape => a
  | .argEscape, .argEscape => .argEscape
  | .argEscape, .globalEscape => .globalEscape
  | .globalEscape, _ => .globalEscape

theorem EscapeState.join_comm (a b : EscapeState) :
    EscapeState.join a b = EscapeState.join b a := by
  cases a <;> cases b <;> rfl

theorem EscapeState.join_assoc (a b c : EscapeState) :
    EscapeState.join (EscapeState.join a b) c = EscapeState.join a (EscapeState.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem EscapeState.join_idem (a : EscapeState) :
    EscapeState.join a a = a := by
  cases a <;> rfl

theorem EscapeState.join_bot_left (a : EscapeState) :
    EscapeState.join .noEscape a = a := by
  cases a <;> rfl

theorem EscapeState.join_bot_right (a : EscapeState) :
    EscapeState.join a .noEscape = a := by
  cases a <;> rfl

theorem EscapeState.le_refl (a : EscapeState) :
    EscapeState.le a a := by
  cases a <;> simp [EscapeState.le, EscapeState.toNat]

theorem EscapeState.le_antisymm {a b : EscapeState}
    (hab : EscapeState.le a b) (hba : EscapeState.le b a) : a = b := by
  cases a <;> cases b <;> simp [EscapeState.le, EscapeState.toNat] at hab hba ⊢

theorem EscapeState.le_trans {a b c : EscapeState}
    (hab : EscapeState.le a b) (hbc : EscapeState.le b c) :
    EscapeState.le a c := by
  unfold EscapeState.le at *
  omega

theorem EscapeState.le_join_left (a b : EscapeState) :
    EscapeState.le a (EscapeState.join a b) := by
  cases a <;> cases b <;> simp [EscapeState.le, EscapeState.join, EscapeState.toNat]

theorem EscapeState.le_join_right (a b : EscapeState) :
    EscapeState.le b (EscapeState.join a b) := by
  cases a <;> cases b <;> simp [EscapeState.le, EscapeState.join, EscapeState.toNat]

theorem EscapeState.join_mono {a₁ a₂ b₁ b₂ : EscapeState}
    (ha : EscapeState.le a₁ a₂) (hb : EscapeState.le b₁ b₂) :
    EscapeState.le (EscapeState.join a₁ b₁) (EscapeState.join a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [EscapeState.le, EscapeState.join, EscapeState.toNat] at ha hb ⊢

theorem EscapeState.join_eq_noEscape_iff (a b : EscapeState) :
    EscapeState.join a b = .noEscape ↔ a = .noEscape ∧ b = .noEscape := by
  cases a <;> cases b <;> simp [EscapeState.join]

/-! ## 2. Witness Data Model & `FlattenableFn` Specification -/

/-- Per-symbol escape record emitted in a `fmx-tv-v3` `kind: "flatten-audit"` witness. -/
structure FlattenSymbol where
  name : String
  escape : EscapeState
  deriving Repr, DecidableEq

/-- Least upper bound of `escape` across a list of symbols, with `.noEscape` as bottom. -/
def maxEscape : List FlattenSymbol → EscapeState
  | [] => .noEscape
  | s :: rest => EscapeState.join s.escape (maxEscape rest)

theorem maxEscape_eq_noEscape_iff (syms : List FlattenSymbol) :
    maxEscape syms = .noEscape ↔ ∀ s ∈ syms, s.escape = .noEscape := by
  induction syms with
  | nil => simp [maxEscape]
  | cons hd tl ih =>
      simp only [maxEscape, EscapeState.join_eq_noEscape_iff, ih]
      constructor
      · rintro ⟨hHd, hTl⟩ s hs
        cases hs with
        | head => exact hHd
        | tail _ hmem => exact hTl s hmem
      · intro hAll
        exact ⟨hAll hd List.mem_cons_self, fun s hs => hAll s (List.mem_cons_of_mem hd hs)⟩

/-- Function-level zero-cost abstraction audit record in `fmx-tv-v3` `kind: "flatten-audit"`. -/
structure FlattenFn where
  name : String
  flattenAnnotated : Bool
  escapeMax : EscapeState
  aliasingDisjoint : Bool
  indirectCallCount : Nat
  topIntervalCount : Nat
  residualAssertCount : Nat
  effectMask : Nat
  symbols : List FlattenSymbol
  deriving Repr, DecidableEq

/-- Top-level `fmx-tv-v3` `kind: "flatten-audit"` witness payload. -/
structure FlattenWitness where
  source : String
  functions : List FlattenFn
  deriving Repr, DecidableEq

/-- Structural predicate capturing all five non-blocking zero-cost abstraction invariants
required for a `@flatten`-annotated function. -/
def FlattenableFn (fn : FlattenFn) : Prop :=
  fn.name ≠ "" ∧
  fn.escapeMax = .noEscape ∧
  (∀ s ∈ fn.symbols, s.escape = .noEscape) ∧
  fn.aliasingDisjoint = true ∧
  fn.indirectCallCount = 0 ∧
  fn.topIntervalCount = 0 ∧
  fn.effectMask = 0 ∧
  fn.residualAssertCount = 0

/-- Condition 1 (SROA): no symbol address escapes its stack frame. -/
def SroaEligible (fn : FlattenFn) : Prop :=
  fn.escapeMax = .noEscape ∧
  maxEscape fn.symbols = .noEscape ∧
  ∀ s ∈ fn.symbols, s.escape = .noEscape

/-- Condition 2 (Vectorization / LICM): MVS / `FMX_RESTRICT` pointer non-aliasing holds. -/
def Vectorizable (fn : FlattenFn) : Prop :=
  fn.aliasingDisjoint = true

/-- Condition 3 (Inlining / IPA): zero unresolved indirect calls. -/
def DirectCallInlinable (fn : FlattenFn) : Prop :=
  fn.indirectCallCount = 0

/-- Condition 4 (SCEV): zero `Top` wraparound intervals. -/
def ScevBounded (fn : FlattenFn) : Prop :=
  fn.topIntervalCount = 0

/-- Condition 5 (Reordering / Pure & Trap-Free): `CORE_EFF_NONE` (`effectMask = 0`) and zero
residual runtime asserts. -/
def PureTrapFreeReorderable (fn : FlattenFn) : Prop :=
  fn.effectMask = 0 ∧ fn.residualAssertCount = 0

/-! ## 3. Structural Non-Blocking Soundness Theorems -/

/-- Soundness Theorem 1 (SROA): a `FlattenableFn` has `escapeMax = NoEscape`,
`maxEscape symbols = NoEscape`, and every symbol non-escaping, making all local aggregates
eligible for scalar replacement of aggregates (SROA). -/
theorem no_escape_sroa_eligible (fn : FlattenFn) (h : FlattenableFn fn) :
    SroaEligible fn := by
  rcases h with ⟨_, hEscMax, hSyms, _, _, _, _, _⟩
  exact ⟨hEscMax, (maxEscape_eq_noEscape_iff fn.symbols).2 hSyms, hSyms⟩

/-- Soundness Theorem 2 (Vectorization / LICM): a `FlattenableFn` guarantees disjoint pointer
aliasing (`aliasingDisjoint = true`), enabling MVS / `FMX_RESTRICT` auto-vectorization and LICM. -/
theorem disjoint_aliasing_vectorizable (fn : FlattenFn) (h : FlattenableFn fn) :
    Vectorizable fn := by
  rcases h with ⟨_, _, _, hAlias, _, _, _, _⟩
  exact hAlias

/-- Soundness Theorem 3 (Inlining / IPA): a `FlattenableFn` has zero unresolved indirect calls
(`indirectCallCount = 0`), enabling direct-call inlining and interprocedural optimization. -/
theorem direct_calls_inlinable (fn : FlattenFn) (h : FlattenableFn fn) :
    DirectCallInlinable fn := by
  rcases h with ⟨_, _, _, _, hIndirect, _, _, _⟩
  exact hIndirect

/-- Soundness Theorem 4 (SCEV): a `FlattenableFn` has zero `Top` wraparound intervals
(`topIntervalCount = 0`), keeping loop trip counts and bounds intervals SCEV-bounded. -/
theorem no_top_interval_scev_bounded (fn : FlattenFn) (h : FlattenableFn fn) :
    ScevBounded fn := by
  rcases h with ⟨_, _, _, _, _, hTop, _, _⟩
  exact hTop

/-- Soundness Theorem 5 (Pure & Trap-Free Reordering): a `FlattenableFn` carries zero effect
barriers (`effectMask = 0`) and zero residual asserts (`residualAssertCount = 0`), allowing
barrier-free instruction scheduling and code motion. -/
theorem pure_no_assert_reorderable (fn : FlattenFn) (h : FlattenableFn fn) :
    PureTrapFreeReorderable fn := by
  rcases h with ⟨_, _, _, _, _, _, hEff, hAssert⟩
  exact ⟨hEff, hAssert⟩

/-! ## 4. Executable Witness Validator & Soundness Proofs -/

/-- Structured failure reasons emitted by `validateFlattenWitness`. -/
inductive FlattenFailure where
  | emptyFunctions
  | noFlattenAnnotatedFunction
  | emptyFunctionName
  | escapeBlocker (fnName : String) (escapeMax : EscapeState)
  | symbolEscapeBlocker (fnName : String) (symName : String) (escape : EscapeState)
  | aliasingBlocker (fnName : String)
  | indirectCallBlocker (fnName : String) (count : Nat)
  | topIntervalBlocker (fnName : String) (count : Nat)
  | effectBarrierBlocker (fnName : String) (effectMask : Nat)
  | residualAssertBlocker (fnName : String) (count : Nat)
  deriving Repr, DecidableEq

/-- Result of checking a `FlattenWitness`. -/
inductive FlattenValidationResult where
  | ok
  | invalid (failure : FlattenFailure)
  deriving Repr, DecidableEq

def FlattenValidationResult.isOk : FlattenValidationResult → Bool
  | .ok => true
  | .invalid _ => false

/-- Validate that every symbol in a `@flatten`-annotated function has `escape = NoEscape`. -/
def validateFlattenSymbols (fnName : String) : List FlattenSymbol → FlattenValidationResult
  | [] => .ok
  | s :: rest =>
      if s.escape != .noEscape then
        .invalid (.symbolEscapeBlocker fnName s.name s.escape)
      else
        validateFlattenSymbols fnName rest

/-- Validate a single function record. Non-`@flatten` functions (`flattenAnnotated = false`)
pass without failing the audit; `@flatten`-annotated functions must satisfy all 5 structural
non-blocking invariants and have a non-empty name. -/
def validateFlattenFn (fn : FlattenFn) : FlattenValidationResult :=
  if !fn.flattenAnnotated then
    .ok
  else if fn.name == "" then
    .invalid .emptyFunctionName
  else if fn.escapeMax != .noEscape then
    .invalid (.escapeBlocker fn.name fn.escapeMax)
  else
    match validateFlattenSymbols fn.name fn.symbols with
    | .invalid f => .invalid f
    | .ok =>
        if !fn.aliasingDisjoint then
          .invalid (.aliasingBlocker fn.name)
        else if fn.indirectCallCount != 0 then
          .invalid (.indirectCallBlocker fn.name fn.indirectCallCount)
        else if fn.topIntervalCount != 0 then
          .invalid (.topIntervalBlocker fn.name fn.topIntervalCount)
        else if fn.effectMask != 0 then
          .invalid (.effectBarrierBlocker fn.name fn.effectMask)
        else if fn.residualAssertCount != 0 then
          .invalid (.residualAssertBlocker fn.name fn.residualAssertCount)
        else
          .ok

/-- Validate all function records in a witness. -/
def validateFlattenFns : List FlattenFn → FlattenValidationResult
  | [] => .ok
  | fn :: rest =>
      match validateFlattenFn fn with
      | .invalid f => .invalid f
      | .ok => validateFlattenFns rest

/-- Validate a complete `fmx-tv-v3` `kind: "flatten-audit"` witness:
- `functions` is non-empty,
- at least one function has `flattenAnnotated = true`, and
- every `@flatten`-annotated function passes `validateFlattenFn`. -/
def validateFlattenWitness (w : FlattenWitness) : FlattenValidationResult :=
  if w.functions.isEmpty then
    .invalid .emptyFunctions
  else if !(w.functions.any (fun fn => fn.flattenAnnotated)) then
    .invalid .noFlattenAnnotatedFunction
  else
    validateFlattenFns w.functions

private theorem validateFlattenSymbols_sound (fnName : String) (syms : List FlattenSymbol)
    (h : validateFlattenSymbols fnName syms = .ok) :
    ∀ s ∈ syms, s.escape = .noEscape := by
  induction syms with
  | nil => intro s hs; cases hs
  | cons hd tl ih =>
      simp only [validateFlattenSymbols] at h
      by_cases hEsc : hd.escape != .noEscape
      · simp [hEsc] at h
      · simp only [hEsc, Bool.false_eq_true, ↓reduceIte] at h
        have hHd : hd.escape = .noEscape := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEsc
          exact hEsc
        intro s hs
        cases hs with
        | head => exact hHd
        | tail _ hmem => exact ih h s hmem

/-- Function-level validator soundness: if `validateFlattenFn fn = .ok` and
`fn.flattenAnnotated = true`, then `FlattenableFn fn` holds. -/
theorem validateFlattenFn_sound (fn : FlattenFn)
    (h : validateFlattenFn fn = .ok)
    (hAnn : fn.flattenAnnotated = true) :
    FlattenableFn fn := by
  unfold validateFlattenFn at h
  simp only [hAnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hName : fn.name == ""
  · simp [hName] at h
  · simp only [hName, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hEscMax : fn.escapeMax != .noEscape
    · simp [hEscMax] at h
    · simp only [hEscMax, Bool.false_eq_true, ↓reduceIte] at h
      cases hSyms : validateFlattenSymbols fn.name fn.symbols with
      | invalid f => simp [hSyms] at h
      | ok =>
          simp only [hSyms] at h
          by_cases hAlias : !fn.aliasingDisjoint
          · simp [hAlias] at h
          · simp only [hAlias, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hInd : fn.indirectCallCount != 0
            · simp [hInd] at h
            · simp only [hInd, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hTop : fn.topIntervalCount != 0
              · simp [hTop] at h
              · simp only [hTop, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hEff : fn.effectMask != 0
                · simp [hEff] at h
                · simp only [hEff, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hAssert : fn.residualAssertCount != 0
                  · simp [hAssert] at h
                  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · simp only [beq_iff_eq] at hName
                      exact hName
                    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEscMax
                      exact hEscMax
                    · exact validateFlattenSymbols_sound fn.name fn.symbols hSyms
                    · cases ha : fn.aliasingDisjoint with
                      | true => rfl
                      | false => simp [ha] at hAlias
                    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hInd
                      exact hInd
                    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hTop
                      exact hTop
                    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEff
                      exact hEff
                    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hAssert
                      exact hAssert

private theorem validateFlattenFns_mem {fns : List FlattenFn}
    (h : validateFlattenFns fns = .ok) :
    ∀ fn ∈ fns, validateFlattenFn fn = .ok := by
  induction fns with
  | nil => intro fn hfn; cases hfn
  | cons hd tl ih =>
      simp only [validateFlattenFns] at h
      cases h1 : validateFlattenFn hd with
      | invalid f => simp [h1] at h
      | ok =>
          simp only [h1] at h
          intro fn hfn
          cases hfn with
          | head => exact h1
          | tail _ hmem => exact ih h fn hmem

/-- Main Theorem (`fermix#120` Z1 — Zero-Cost Abstraction Formal Audit Soundness):
If `validateFlattenWitness w = .ok`, then `w.functions` is non-empty, at least one function
is `@flatten`-annotated, and every `@flatten`-annotated function satisfies `FlattenableFn`
(and therefore all five optimization-eligibility theorems). -/
theorem validateFlattenWitness_sound (w : FlattenWitness)
    (h : validateFlattenWitness w = .ok) :
    w.functions ≠ [] ∧
    (∃ fn ∈ w.functions, fn.flattenAnnotated = true) ∧
    ∀ fn ∈ w.functions, fn.flattenAnnotated = true → FlattenableFn fn := by
  unfold validateFlattenWitness at h
  by_cases hEmpty : w.functions = []
  · simp [hEmpty] at h
  · by_cases hAny : w.functions.any (fun fn => fn.flattenAnnotated) = true
    · simp only [List.isEmpty_iff, hEmpty, hAny, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hExists : ∃ fn ∈ w.functions, fn.flattenAnnotated = true := by
        simpa [List.any_eq_true] using hAny
      exact ⟨hEmpty, hExists, fun fn hmem hAnn =>
        validateFlattenFn_sound fn (validateFlattenFns_mem h fn hmem) hAnn⟩
    · simp [List.isEmpty_iff, hEmpty, hAny] at h

/-! ## 5. Counterexample & Blocker-Rejection Theorems -/

/-- Counterexample 1a: `escapeMax = ArgEscape` is rejected as an SROA escape blocker. -/
theorem validateFlattenWitness_rejects_arg_escape :
    let w : FlattenWitness := {
      source := "test_escape.fmx",
      functions := [{
        name := "hot_kernel", flattenAnnotated := true,
        escapeMax := .argEscape, aliasingDisjoint := true,
        indirectCallCount := 0, topIntervalCount := 0,
        residualAssertCount := 0, effectMask := 0,
        symbols := [{ name := "x", escape := .noEscape }]
      }]
    }
    validateFlattenWitness w = .invalid (.escapeBlocker "hot_kernel" .argEscape) := by
  decide

/-- Counterexample 1b: a symbol with `GlobalEscape` is rejected as an SROA escape blocker. -/
theorem validateFlattenWitness_rejects_symbol_global_escape :
    let w : FlattenWitness := {
      source := "test_sym_escape.fmx",
      functions := [{
        name := "hot_kernel", flattenAnnotated := true,
        escapeMax := .noEscape, aliasingDisjoint := true,
        indirectCallCount := 0, topIntervalCount := 0,
        residualAssertCount := 0, effectMask := 0,
        symbols := [{ name := "buf", escape := .globalEscape }]
      }]
    }
    validateFlattenWitness w = .invalid (.symbolEscapeBlocker "hot_kernel" "buf" .globalEscape) := by
  decide

/-- Counterexample 2: `aliasingDisjoint = false` is rejected as a vectorization/LICM blocker. -/
theorem validateFlattenWitness_rejects_aliasing_blocker :
    let w : FlattenWitness := {
      source := "test_alias.fmx",
      functions := [{
        name := "hot_kernel", flattenAnnotated := true,
        escapeMax := .noEscape, aliasingDisjoint := false,
        indirectCallCount := 0, topIntervalCount := 0,
        residualAssertCount := 0, effectMask := 0,
        symbols := [{ name := "x", escape := .noEscape }]
      }]
    }
    validateFlattenWitness w = .invalid (.aliasingBlocker "hot_kernel") := by
  decide

/-- Counterexample 3: `indirectCallCount > 0` is rejected as an inlining/IPA blocker. -/
theorem validateFlattenWitness_rejects_indirect_call_blocker :
    let w : FlattenWitness := {
      source := "test_indirect.fmx",
      functions := [{
        name := "hot_kernel", flattenAnnotated := true,
        escapeMax := .noEscape, aliasingDisjoint := true,
        indirectCallCount := 2, topIntervalCount := 0,
        residualAssertCount := 0, effectMask := 0,
        symbols := [{ name := "x", escape := .noEscape }]
      }]
    }
    validateFlattenWitness w = .invalid (.indirectCallBlocker "hot_kernel" 2) := by
  decide

/-- Counterexample 4: `topIntervalCount > 0` is rejected as an SCEV wraparound blocker. -/
theorem validateFlattenWitness_rejects_top_interval_blocker :
    let w : FlattenWitness := {
      source := "test_top_interval.fmx",
      functions := [{
        name := "hot_kernel", flattenAnnotated := true,
        escapeMax := .noEscape, aliasingDisjoint := true,
        indirectCallCount := 0, topIntervalCount := 1,
        residualAssertCount := 0, effectMask := 0,
        symbols := [{ name := "i", escape := .noEscape }]
      }]
    }
    validateFlattenWitness w = .invalid (.topIntervalBlocker "hot_kernel" 1) := by
  decide

/-- Counterexample 5a: non-zero `effectMask` is rejected as an implicit effect-barrier blocker. -/
theorem validateFlattenWitness_rejects_effect_barrier_blocker :
    let w : FlattenWitness := {
      source := "test_effect.fmx",
      functions := [{
        name := "hot_kernel", flattenAnnotated := true,
        escapeMax := .noEscape, aliasingDisjoint := true,
        indirectCallCount := 0, topIntervalCount := 0,
        residualAssertCount := 0, effectMask := 4,
        symbols := [{ name := "x", escape := .noEscape }]
      }]
    }
    validateFlattenWitness w = .invalid (.effectBarrierBlocker "hot_kernel" 4) := by
  decide

/-- Counterexample 5b: non-zero `residualAssertCount` is rejected as a residual-assert blocker. -/
theorem validateFlattenWitness_rejects_residual_assert_blocker :
    let w : FlattenWitness := {
      source := "test_assert.fmx",
      functions := [{
        name := "hot_kernel", flattenAnnotated := true,
        escapeMax := .noEscape, aliasingDisjoint := true,
        indirectCallCount := 0, topIntervalCount := 0,
        residualAssertCount := 3, effectMask := 0,
        symbols := [{ name := "x", escape := .noEscape }]
      }]
    }
    validateFlattenWitness w = .invalid (.residualAssertBlocker "hot_kernel" 3) := by
  decide


/-! ## 6. Dynamic Lower-Bound Zero-Copy Sub-Slice Flatten-Safety Preservation -/

/-- Extend a `@flatten` function's symbol table with a non-escaping zero-copy sub-slice view
`s[lo..hi]` derived under a dominating `lo ≤ hi ≤ len` guard. Because the sub-slice is a
non-escaping stack-local `(ptr + lo, hi - lo)` pair sharing the parent's disjoint MVS root,
its escape rank is `NoEscape` and it introduces zero aliasing conflicts, zero indirect calls,
zero `Top` intervals, zero effect barriers, and zero residual asserts. -/
def subsliceFlattenFn (fn : FlattenFn) (subSymName : String) : FlattenFn :=
  { fn with symbols := { name := subSymName, escape := .noEscape } :: fn.symbols }

/-- Sub-slicing a `NoEscape` disjoint slice under a dominating `lo ≤ hi ≤ len` guard preserves
all `@flatten` zero-cost abstraction invariants (`FlattenableFn`, `SroaEligible` / `NoEscape`,
disjoint aliasing / `Vectorizable`, zero indirect calls / `DirectCallInlinable`, zero `Top`
intervals / `ScevBounded`, and zero effect barriers & residual asserts / `PureTrapFreeReorderable`),
while guaranteeing non-underflowing length `(hi - lo) + lo = hi ∧ hi - lo ≤ len`. -/
theorem subslice_preserves_flatten_safety
    (fn : FlattenFn) (subSymName : String) (lo hi len : Nat)
    (hFlat : FlattenableFn fn)
    (hlo : lo ≤ hi) (hhi : hi ≤ len) :
    (hi - lo) + lo = hi ∧
    hi - lo ≤ len ∧
    FlattenableFn (subsliceFlattenFn fn subSymName) ∧
    SroaEligible (subsliceFlattenFn fn subSymName) ∧
    Vectorizable (subsliceFlattenFn fn subSymName) ∧
    DirectCallInlinable (subsliceFlattenFn fn subSymName) ∧
    ScevBounded (subsliceFlattenFn fn subSymName) ∧
    PureTrapFreeReorderable (subsliceFlattenFn fn subSymName) := by
  rcases hFlat with ⟨hName, hEscMax, hSyms, hAlias, hInd, hTop, hEff, hAssert⟩
  have hFlat' : FlattenableFn (subsliceFlattenFn fn subSymName) := by
    refine ⟨hName, hEscMax, ?_, hAlias, hInd, hTop, hEff, hAssert⟩
    intro s hs
    cases hs with
    | head => rfl
    | tail _ hmem => exact hSyms s hmem
  exact ⟨by omega, by omega, hFlat',
    no_escape_sroa_eligible _ hFlat',
    disjoint_aliasing_vectorizable _ hFlat',
    direct_calls_inlinable _ hFlat',
    no_top_interval_scev_bounded _ hFlat',
    pure_no_assert_reorderable _ hFlat'⟩


/-! ## 7. Unsigned Subtraction Lower-Bound & BCE Soundness (`fermix-formal#26` U1) -/

/-- Record the interval-analysis outcome of an unsigned subtraction `x - k` (`k > 0`) into a
`@flatten` function's audit record: if `iv.subConstUnsigned k` widens to `UIntInterval.top`
(e.g., because `lo(x) < k` risks unsigned underflow), `topIntervalCount` MUST be incremented
so BCE is forbidden; otherwise the non-underflowing shifted interval leaves `topIntervalCount`
unchanged. -/
def recordUnsignedSubInterval (fn : FlattenFn) (iv : Interval.UIntInterval) (k : Nat) : FlattenFn :=
  if iv.subConstUnsigned k == Interval.UIntInterval.top then
    { fn with topIntervalCount := fn.topIntervalCount + 1 }
  else
    fn

/-- Positive U1 Theorem: when `lo ≥ k` (`lo ≤ hi ≤ U64_MAX`), unsigned subtraction `x - k`
produces the exact non-underflowing shifted interval `[lo - k, hi - k]` and preserves
`topIntervalCount = 0`, `FlattenableFn`, and `ScevBounded` (allowing sound BCE). -/
theorem unsigned_sub_guarded_preserves_flatten_bce
    (fn : FlattenFn) (lo hi k : Nat)
    (hFlat : FlattenableFn fn)
    (hge : k ≤ lo) (hle : lo ≤ hi) (hmax : hi ≤ Interval.U64_MAX) :
    (Interval.UIntInterval.range lo hi).subConstUnsigned k =
      Interval.UIntInterval.range (lo - k) (hi - k) ∧
    (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k).topIntervalCount = 0 ∧
    FlattenableFn (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k) ∧
    ScevBounded (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k) := by
  have hshift := Interval.unsigned_sub_const_shifted_of_ge lo hi k hge hle hmax
  have hne : (Interval.UIntInterval.range (lo - k) (hi - k) == Interval.UIntInterval.top) = false := by
    simp [Interval.UIntInterval.range, Interval.UIntInterval.top]
  have hrec : recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k = fn := by
    unfold recordUnsignedSubInterval
    rw [hshift, hne]
    rfl
  rw [hrec]
  have hScev : ScevBounded fn := no_top_interval_scev_bounded fn hFlat
  exact ⟨hshift, hScev, hFlat, hScev⟩

/-- Negative U1 Theorem: when `lo < k`, unsigned subtraction `x - k` widens to `UIntInterval.top`,
forces `topIntervalCount > 0`, and strictly forbids BCE (`¬ ScevBounded` and `¬ FlattenableFn`). -/
theorem unsigned_sub_unguarded_forces_top_forbids_bce
    (fn : FlattenFn) (lo hi k : Nat) (hlt : lo < k) :
    (Interval.UIntInterval.range lo hi).subConstUnsigned k = Interval.UIntInterval.top ∧
    (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k).topIntervalCount > 0 ∧
    ¬ ScevBounded (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k) ∧
    ¬ FlattenableFn (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k) := by
  have htop := Interval.unsigned_sub_const_top_of_lt lo hi k hlt
  have hrec : recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k =
      { fn with topIntervalCount := fn.topIntervalCount + 1 } := by
    unfold recordUnsignedSubInterval
    rw [htop]
    simp
  rw [hrec]
  refine ⟨htop, by simp, ?_, ?_⟩
  · intro hScev
    unfold ScevBounded at hScev
    simp at hScev
  · intro hFlat
    have hScev := no_top_interval_scev_bounded _ hFlat
    unfold ScevBounded at hScev
    simp at hScev

/-- Validator Rejection Corollary: any `@flatten`-annotated function containing an unguarded
unsigned subtraction (`lo < k`) is deterministically rejected by `validateFlattenFn`. -/
theorem validateFlattenFn_rejects_unguarded_unsigned_sub
    (fn : FlattenFn) (lo hi k : Nat)
    (hAnn : fn.flattenAnnotated = true) (hlt : lo < k) :
    validateFlattenFn (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k) ≠ .ok := by
  intro hOk
  have hFlat : FlattenableFn (recordUnsignedSubInterval fn (Interval.UIntInterval.range lo hi) k) := by
    apply validateFlattenFn_sound _ hOk
    unfold recordUnsignedSubInterval
    rw [Interval.unsigned_sub_const_top_of_lt lo hi k hlt]
    simpa using hAnn
  exact (unsigned_sub_unguarded_forces_top_forbids_bce fn lo hi k hlt).2.2.2 hFlat

end FermixFormal.FlattenAudit
