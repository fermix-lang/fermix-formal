/-!
# `FermixFormal.BorrowSlice` — Explicit Read-Only Borrow `in` & Non-Escaping `Slice` MVS Semantics

Formalizes `fermix#124` (A1/A2):
1. **Explicit parameter modes & slice kinds**:
   - `ParamMode`: `byVal | inBorrow | inoutBorrow`
   - `SliceKind`: `readSlice | mutSlice`
2. **MVS shared-read / exclusive-write aliasing (`mvsPairCompatible`, `mvsCallValid`)**:
   - `inBorrow` and `readSlice` may safely share-alias the same root (`read × read` permitted,
     `in_borrow_shared_read_sound`).
   - `inoutBorrow` and `mutSlice` are strictly exclusive against any other access to the same
     root (`inout × inout`, `inout × in`, `mutSlice × readSlice`, `mutSlice × mutSlice` rejected:
     `inout_in_alias_rejected`, `mut_slice_overlap_rejected`).
3. **Immutability, zero-copy C23 lowering, and non-escape (`NoEscape`)**:
   - `inBorrow` and `readSlice` prohibit mutation (`canMutate = false`,
     `in_borrow_mutation_rejected`).
   - `inBorrow` lowers to zero-copy `const T * restrict` without address escape
     (`in_borrow_zero_copy_no_escape`).
   - `SliceView` `(ptr, len)` stays lexically scoped (`NoEscape`, `slice_escape_rejected`) and
     enforces `0 ≤ idx < len` bounds safety (`slice_inbounds_safe`).

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FermixFormal.BorrowSlice

abbrev RootId := Nat
abbrev ScopeDepth := Nat

/-! ## 1. Parameter Modes, Slice Kinds, and Mutability -/

/-- Explicit parameter passing modes in Fermix MVS (`fermix#124` A1). -/
inductive ParamMode where
  | byVal
  | inBorrow
  | inoutBorrow
  deriving DecidableEq, Repr, BEq

/-- Slice view mutability kinds (`fermix#124` A2). -/
inductive SliceKind where
  | readSlice
  | mutSlice
  deriving DecidableEq, Repr, BEq

/-- Unified borrow/slice access kind at a call site or within a lexical scope. -/
inductive AccessKind where
  | param (mode : ParamMode)
  | slice (kind : SliceKind)
  deriving DecidableEq, Repr, BEq

/-- Whether a `ParamMode` permits mutation of the underlying storage. -/
def ParamMode.canMutate : ParamMode → Bool
  | .byVal => false
  | .inBorrow => false
  | .inoutBorrow => true

/-- Whether a `SliceKind` permits mutation of the underlying slice elements. -/
def SliceKind.canMutate : SliceKind → Bool
  | .readSlice => false
  | .mutSlice => true

/-- Whether an `AccessKind` permits mutation of the underlying storage. -/
def AccessKind.canMutate : AccessKind → Bool
  | .param m => m.canMutate
  | .slice k => k.canMutate

theorem inBorrow_cannot_mutate : ParamMode.inBorrow.canMutate = false := rfl

theorem readSlice_cannot_mutate : SliceKind.readSlice.canMutate = false := rfl

/-! ## 2. Zero-Copy C23 Lowering & Non-Escape (`NoEscape`) -/

/-- Escape classification for borrows and slice views. -/
inductive EscapeState where
  | noEscape
  | escapesScope
  deriving DecidableEq, Repr, BEq

/-- C23 ABI parameter lowering target. -/
inductive CParamLowering where
  | valueCopy
  | constRestrictPtr
  | mutRestrictPtr
  deriving DecidableEq, Repr, BEq

/-- Map a Fermix `ParamMode` to its C23 ABI parameter lowering. -/
def ParamMode.cLowering : ParamMode → CParamLowering
  | .byVal => .valueCopy
  | .inBorrow => .constRestrictPtr
  | .inoutBorrow => .mutRestrictPtr

/-- Whether a `ParamMode` is passed zero-copy without cloning the argument value. -/
def ParamMode.isZeroCopy : ParamMode → Bool
  | .byVal => false
  | .inBorrow => true
  | .inoutBorrow => true

/-- Lowered parameter binding capturing C23 type, zero-copy flag, and escape invariant. -/
structure BorrowBinding where
  mode : ParamMode
  cLower : CParamLowering
  zeroCopy : Bool
  escape : EscapeState
  deriving DecidableEq, Repr, BEq

/-- Lower a parameter mode to its C23 ABI binding and escape classification. -/
def lowerParam (m : ParamMode) : BorrowBinding :=
  { mode := m
  , cLower := m.cLowering
  , zeroCopy := m.isZeroCopy
  , escape := match m with
      | .byVal => .escapesScope
      | .inBorrow => .noEscape
      | .inoutBorrow => .noEscape }

/-- `inBorrow` lowers to zero-copy `const T * restrict` without address escape (`NoEscape`)
    and prohibits mutation (`canMutate = false`). -/
theorem in_borrow_zero_copy_no_escape :
    let b := lowerParam .inBorrow
    b.cLower = .constRestrictPtr ∧
    b.zeroCopy = true ∧
    b.escape = .noEscape ∧
    b.mode.canMutate = false := by
  decide

/-! ## 3. MVS Shared-Read / Exclusive-Write Aliasing -/

/-- A call-site or scoped access binding a storage root to an `AccessKind`. -/
structure Access where
  root : RootId
  kind : AccessKind
  deriving DecidableEq, Repr, BEq

/-- MVS shared-read / exclusive-write pairwise compatibility predicate:
    disjoint roots never conflict; same-root accesses are compatible iff
    neither access is mutable/exclusive (`inoutBorrow` or `mutSlice`). -/
def mvsPairCompatible (a b : Access) : Bool :=
  (a.root != b.root) || (!a.kind.canMutate && !b.kind.canMutate)

/-- Pairwise compatibility is symmetric. -/
theorem mvsPairCompatible_symm (a b : Access) :
    mvsPairCompatible a b = mvsPairCompatible b a := by
  simp only [mvsPairCompatible]
  grind

/-- A call-site argument list is MVS-valid iff every distinct pair of arguments
    satisfies `mvsPairCompatible`. -/
def mvsCallValid (args : List Access) : Prop :=
  ∀ i j (hi : i < args.length) (hj : j < args.length),
    i ≠ j → mvsPairCompatible args[i] args[j] = true

/-- Soundness of shared-read borrows and read-only slices:
    any list of non-mutating accesses (`inBorrow`, `readSlice`, `byVal`) is MVS-valid,
    even when multiple arguments alias the exact same root. -/
theorem in_borrow_shared_read_sound {args : List Access}
    (hreads : ∀ a ∈ args, a.kind.canMutate = false) :
    mvsCallValid args := by
  intro i j hi hj _
  have hai := hreads args[i] (List.getElem_mem hi)
  have haj := hreads args[j] (List.getElem_mem hj)
  simp [mvsPairCompatible, hai, haj]

/-- Distinct roots are always MVS-valid regardless of mutability. -/
theorem mvsCallValid_disjoint_roots {a b : Access} (hne : a.root ≠ b.root) :
    mvsCallValid [a, b] := by
  intro i j hi hj hij
  simp only [List.length_cons, List.length_nil] at hi hj
  have hi2 : i = 0 ∨ i = 1 := by omega
  have hj2 : j = 0 ∨ j = 1 := by omega
  rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
  · exact absurd rfl hij
  · simp [mvsPairCompatible, hne]
  · simp [mvsPairCompatible, Ne.symm hne]
  · exact absurd rfl hij

/-- Concrete witness: `f(in x, in x)` on the same root `r` is MVS-valid (`read × read`). -/
theorem in_in_same_root_permitted (r : RootId) :
    mvsCallValid [⟨r, .param .inBorrow⟩, ⟨r, .param .inBorrow⟩] := by
  apply in_borrow_shared_read_sound
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> rfl

/-- Concrete witness: `f(in x, slice x)` on the same root `r` is MVS-valid (`read × read`). -/
theorem in_and_read_slice_same_root_permitted (r : RootId) :
    mvsCallValid [⟨r, .param .inBorrow⟩, ⟨r, .slice .readSlice⟩] := by
  apply in_borrow_shared_read_sound
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> rfl

/-- Counterexample: `inout × in` aliasing the same root `r` is rejected by MVS. -/
theorem inout_in_alias_rejected (r : RootId) :
    ¬ mvsCallValid [⟨r, .param .inoutBorrow⟩, ⟨r, .param .inBorrow⟩] := by
  intro hvalid
  have h := hvalid 0 1 (by simp) (by simp) (by decide)
  simp [mvsPairCompatible, AccessKind.canMutate, ParamMode.canMutate] at h

/-- Counterexample: `inout × inout` aliasing the same root `r` is rejected by MVS. -/
theorem inout_inout_alias_rejected (r : RootId) :
    ¬ mvsCallValid [⟨r, .param .inoutBorrow⟩, ⟨r, .param .inoutBorrow⟩] := by
  intro hvalid
  have h := hvalid 0 1 (by simp) (by simp) (by decide)
  simp [mvsPairCompatible, AccessKind.canMutate, ParamMode.canMutate] at h

/-- Counterexample: `mutSlice × readSlice` and `mutSlice × mutSlice` overlapping on the
    same root `r` are both rejected by MVS. -/
theorem mut_slice_overlap_rejected (r : RootId) :
    ¬ mvsCallValid [⟨r, .slice .mutSlice⟩, ⟨r, .slice .readSlice⟩] ∧
    ¬ mvsCallValid [⟨r, .slice .mutSlice⟩, ⟨r, .slice .mutSlice⟩] := by
  constructor
  · intro hvalid
    have h := hvalid 0 1 (by simp) (by simp) (by decide)
    simp [mvsPairCompatible, AccessKind.canMutate, SliceKind.canMutate] at h
  · intro hvalid
    have h := hvalid 0 1 (by simp) (by simp) (by decide)
    simp [mvsPairCompatible, AccessKind.canMutate, SliceKind.canMutate] at h

/-! ## 4. Mutation Prohibition & Non-Escaping `SliceView` `(ptr, len)` Bounds Safety -/

/-- Static/runtime safety errors for borrow mutation, slice escape, and out-of-bounds indexing. -/
inductive AccessError where
  | mutatingReadOnlyBorrow
  | escapingView
  | outOfBounds (idx : Int) (len : Nat)
  deriving DecidableEq, Repr, BEq

/-- Checked write through an `AccessKind`: rejected whenever `canMutate = false`. -/
def writeThrough (k : AccessKind) (val : Int) : Except AccessError Int :=
  if k.canMutate then .ok val else .error .mutatingReadOnlyBorrow

/-- General immutability theorem: any non-mutating access rejects writes. -/
theorem readonly_mutation_rejected {k : AccessKind} (hk : k.canMutate = false) (v : Int) :
    writeThrough k v = .error .mutatingReadOnlyBorrow := by
  simp [writeThrough, hk]

/-- `inBorrow` prohibits mutation. -/
theorem in_borrow_mutation_rejected (v : Int) :
    writeThrough (.param .inBorrow) v = .error .mutatingReadOnlyBorrow :=
  readonly_mutation_rejected rfl v

/-- `readSlice` prohibits mutation. -/
theorem read_slice_mutation_rejected (v : Int) :
    writeThrough (.slice .readSlice) v = .error .mutatingReadOnlyBorrow :=
  readonly_mutation_rejected rfl v

/-- Non-escaping slice view `(ptr, len)` bound to a lexical scope depth (`fermix#124` A2). -/
structure SliceView where
  root : RootId
  ptr : Nat
  len : Nat
  kind : SliceKind
  scope : ScopeDepth
  deriving DecidableEq, Repr, BEq

/-- A `SliceView` is escape-valid iff its destination scope is at least as deep as its
    defining lexical scope (`view.scope ≤ targetScope`) and its escape state is `noEscape`. -/
def sliceEscapeValid (view : SliceView) (targetScope : ScopeDepth) (esc : EscapeState) : Bool :=
  decide (view.scope ≤ targetScope) && (esc == .noEscape)

/-- Checked return/store of a `SliceView` into `callerScope`: rejected if `callerScope < view.scope`. -/
def checkSliceReturn (view : SliceView) (callerScope : ScopeDepth) : Except AccessError SliceView :=
  if callerScope < view.scope then
    .error .escapingView
  else
    .ok view

/-- Returning or storing a `SliceView` into a shallower scope or with `escapesScope` is rejected. -/
theorem slice_escape_rejected (view : SliceView) (callerScope : ScopeDepth)
    (hlt : callerScope < view.scope) :
    checkSliceReturn view callerScope = .error .escapingView ∧
    sliceEscapeValid view callerScope .noEscape = false ∧
    sliceEscapeValid view view.scope .escapesScope = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [checkSliceReturn, hlt]
  · have hnotle : ¬ view.scope ≤ callerScope := Nat.not_le_of_gt hlt
    simp [sliceEscapeValid, hnotle]
  · simp [sliceEscapeValid]; decide

/-- Checked slice element address calculation: succeeds iff `0 ≤ idx < view.len`,
    returning `view.ptr + idx.toNat`. -/
def SliceView.indexAddr (view : SliceView) (idx : Int) : Except AccessError Nat :=
  if 0 ≤ idx ∧ idx < (view.len : Int) then
    .ok (view.ptr + idx.toNat)
  else
    .error (.outOfBounds idx view.len)

/-- Bounds-safety theorem: any index satisfying `0 ≤ idx < view.len` succeeds in-bounds
    and yields `view.ptr + idx.toNat` with `idx.toNat < view.len`. -/
theorem slice_inbounds_safe (view : SliceView) (idx : Int)
    (hge : 0 ≤ idx) (hlt : idx < (view.len : Int)) :
    ∃ addr, view.indexAddr idx = .ok addr ∧
      addr = view.ptr + idx.toNat ∧
      idx.toNat < view.len := by
  refine ⟨view.ptr + idx.toNat, ?_, rfl, ?_⟩
  · simp [SliceView.indexAddr, hge, hlt]
  · omega

/-- Out-of-bounds rejection theorem: negative or `≥ len` indices are rejected. -/
theorem slice_oob_rejected (view : SliceView) (idx : Int)
    (hoob : idx < 0 ∨ (view.len : Int) ≤ idx) :
    view.indexAddr idx = .error (.outOfBounds idx view.len) := by
  have hnot : ¬ (0 ≤ idx ∧ idx < (view.len : Int)) := by omega
  simp [SliceView.indexAddr, hnot]


/-! ## 5. `fmx-tv-v3` `kind: "borrow-slice"` Witness Validator & Soundness (`fermix#124` A1/A2) -/

/-- Maximum `byVal` parameter size in bytes allowed in `@flatten` functions. -/
def flattenByValMaxBytes : Nat := 64

/-- Parse a `ParamMode` from its canonical `fmx-tv-v3` JSON string representation. -/
def ParamMode.ofString? : String → Option ParamMode
  | "byVal" => some .byVal
  | "in" | "inBorrow" => some .inBorrow
  | "inout" | "inoutBorrow" => some .inoutBorrow
  | _ => none

/-- Canonical string name of a `ParamMode`. -/
def ParamMode.toString : ParamMode → String
  | .byVal => "byVal"
  | .inBorrow => "in"
  | .inoutBorrow => "inout"

/-- Parse a `SliceKind` from its canonical `fmx-tv-v3` JSON string representation. -/
def SliceKind.ofString? : String → Option SliceKind
  | "read" | "readSlice" => some .readSlice
  | "mut" | "mutSlice" => some .mutSlice
  | _ => none

/-- Canonical string name of a `SliceKind`. -/
def SliceKind.toString : SliceKind → String
  | .readSlice => "readSlice"
  | .mutSlice => "mutSlice"

/-- Parse an `AccessKind` from its canonical `fmx-tv-v3` JSON string representation. -/
def AccessKind.ofString? : String → Option AccessKind
  | "byVal" => some (.param .byVal)
  | "in" | "inBorrow" => some (.param .inBorrow)
  | "inout" | "inoutBorrow" => some (.param .inoutBorrow)
  | "read" | "readSlice" => some (.slice .readSlice)
  | "mut" | "mutSlice" => some (.slice .mutSlice)
  | _ => none

/-- A function parameter record in a `fmx-tv-v3` `kind: "borrow-slice"` witness. -/
structure BorrowParamSpec where
  name : String
  mode : ParamMode
  sizeBytes : Nat
  mutated : Bool
  deriving DecidableEq, Repr, BEq

/-- A call-site aliasing record in a `fmx-tv-v3` `kind: "borrow-slice"` witness. -/
structure BorrowCallSiteSpec where
  callee : String
  args : List Access
  deriving DecidableEq, Repr, BEq

/-- A `Slice` view record in a `fmx-tv-v3` `kind: "borrow-slice"` witness. -/
structure BorrowSliceViewSpec where
  name : String
  root : RootId
  kind : SliceKind
  escapesScope : Bool
  deriving DecidableEq, Repr, BEq

/-- A single function in a `fmx-tv-v3` `kind: "borrow-slice"` witness. -/
structure BorrowSliceFn where
  name : String
  flattenAnnotated : Bool
  params : List BorrowParamSpec
  callSites : List BorrowCallSiteSpec
  slices : List BorrowSliceViewSpec
  deriving DecidableEq, Repr, BEq

/-- Top-level `fmx-tv-v3` `kind: "borrow-slice"` witness payload. -/
structure BorrowSliceWitness where
  source : String
  functions : List BorrowSliceFn
  deriving DecidableEq, Repr, BEq

/-- Failure diagnostic for `fmx-tv-v3` `kind: "borrow-slice"` validation. -/
inductive BorrowSliceFailure where
  | emptyFunctions
  | emptyFunctionName
  | emptyParamName (fnName : String)
  | mutatedInParam (fnName : String) (paramName : String)
  | flattenLargeByVal (fnName : String) (paramName : String) (sizeBytes : Nat)
  | emptyCalleeName (fnName : String)
  | aliasingConflict (fnName : String) (callee : String) (root : RootId)
  | emptySliceName (fnName : String)
  | escapingSliceView (fnName : String) (sliceName : String)
  deriving DecidableEq, Repr, BEq

/-- Validation result for `fmx-tv-v3` `kind: "borrow-slice"` witnesses. -/
inductive BorrowSliceValidationResult where
  | ok
  | invalid (failure : BorrowSliceFailure)
  deriving DecidableEq, Repr, BEq

def BorrowSliceValidationResult.isOk : BorrowSliceValidationResult → Bool
  | .ok => true
  | .invalid _ => false

/-- Check whether `a` is MVS-compatible with every element of `rest`. -/
def findIncompatibleWith (a : Access) : List Access → Option Access
  | [] => none
  | b :: rest =>
      if mvsPairCompatible a b then findIncompatibleWith a rest else some b

/-- Pairwise MVS aliasing checker over a call-site argument list. -/
def checkPairwiseMvs : List Access → Option RootId
  | [] => none
  | a :: rest =>
      match findIncompatibleWith a rest with
      | some _ => some a.root
      | none => checkPairwiseMvs rest

private theorem findIncompatibleWith_none_mem {a : Access} {xs : List Access}
    (h : findIncompatibleWith a xs = none) :
    ∀ b ∈ xs, mvsPairCompatible a b = true := by
  induction xs with
  | nil => intro b hb; cases hb
  | cons hd tl ih =>
      simp only [findIncompatibleWith] at h
      split at h
      · rename_i hComp
        intro b hb
        cases hb with
        | head => exact hComp
        | tail _ hmem => exact ih h b hmem
      · cases h

/-- If `checkPairwiseMvs args = none`, then `args` satisfies the declarative `mvsCallValid`
shared-read / exclusive-write invariant. -/
theorem checkPairwiseMvs_none_implies_mvsCallValid :
    ∀ (args : List Access), checkPairwiseMvs args = none → mvsCallValid args
  | [], _ => by
      intro i _ hi
      cases hi
  | a :: rest, h => by
      simp only [checkPairwiseMvs] at h
      cases hFind : findIncompatibleWith a rest with
      | some _ => simp [hFind] at h
      | none =>
          simp only [hFind] at h
          have hAll := findIncompatibleWith_none_mem hFind
          have hRest := checkPairwiseMvs_none_implies_mvsCallValid rest h
          intro i j hi hj hij
          cases i with
          | zero =>
              cases j with
              | zero => exact absurd rfl hij
              | succ j' =>
                  have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
                  exact hAll rest[j'] (List.getElem_mem hj')
          | succ i' =>
              cases j with
              | zero =>
                  have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
                  rw [mvsPairCompatible_symm]
                  exact hAll rest[i'] (List.getElem_mem hi')
              | succ j' =>
                  have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
                  have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
                  have hij' : i' ≠ j' := fun heq => hij (congrArg Nat.succ heq)
                  exact hRest i' j' hi' hj' hij'

/-- Validate all parameters of a `BorrowSliceFn`. -/
def validateBorrowParams (fnName : String) (flattenAnnotated : Bool) :
    List BorrowParamSpec → BorrowSliceValidationResult
  | [] => .ok
  | p :: rest =>
      if p.name.isEmpty then
        .invalid (.emptyParamName fnName)
      else if p.mode == .inBorrow && p.mutated then
        .invalid (.mutatedInParam fnName p.name)
      else if flattenAnnotated && p.mode == .byVal && p.sizeBytes > flattenByValMaxBytes then
        .invalid (.flattenLargeByVal fnName p.name p.sizeBytes)
      else
        validateBorrowParams fnName flattenAnnotated rest

/-- Validate all call sites of a `BorrowSliceFn`. -/
def validateBorrowCallSites (fnName : String) :
    List BorrowCallSiteSpec → BorrowSliceValidationResult
  | [] => .ok
  | cs :: rest =>
      if cs.callee.isEmpty then
        .invalid (.emptyCalleeName fnName)
      else
        match checkPairwiseMvs cs.args with
        | some root => .invalid (.aliasingConflict fnName cs.callee root)
        | none => validateBorrowCallSites fnName rest

/-- Validate all `Slice` views of a `BorrowSliceFn`. -/
def validateBorrowSliceViews (fnName : String) :
    List BorrowSliceViewSpec → BorrowSliceValidationResult
  | [] => .ok
  | sv :: rest =>
      if sv.name.isEmpty then
        .invalid (.emptySliceName fnName)
      else if sv.escapesScope then
        .invalid (.escapingSliceView fnName sv.name)
      else
        validateBorrowSliceViews fnName rest

/-- Pure-kernel validator for a single `BorrowSliceFn`. -/
def validateBorrowSliceFn (fn : BorrowSliceFn) : BorrowSliceValidationResult :=
  if fn.name.isEmpty then
    .invalid .emptyFunctionName
  else
    match validateBorrowParams fn.name fn.flattenAnnotated fn.params with
    | .invalid f => .invalid f
    | .ok =>
        match validateBorrowCallSites fn.name fn.callSites with
        | .invalid f => .invalid f
        | .ok => validateBorrowSliceViews fn.name fn.slices

/-- Validate a list of `BorrowSliceFn`s. -/
def validateBorrowSliceFns : List BorrowSliceFn → BorrowSliceValidationResult
  | [] => .ok
  | fn :: rest =>
      match validateBorrowSliceFn fn with
      | .ok => validateBorrowSliceFns rest
      | .invalid f => .invalid f

/-- Pure-kernel validator for a complete `fmx-tv-v3` `kind: "borrow-slice"` witness. -/
def validateBorrowSliceWitness (w : BorrowSliceWitness) : BorrowSliceValidationResult :=
  if w.functions.isEmpty then
    .invalid .emptyFunctions
  else
    validateBorrowSliceFns w.functions

/-- Declarative soundness predicate for a `BorrowSliceFn`. -/
def borrowSliceFnValid (fn : BorrowSliceFn) : Prop :=
  fn.name ≠ "" ∧
  (∀ p ∈ fn.params,
    p.name ≠ "" ∧
    (p.mode = .inBorrow → p.mutated = false) ∧
    (fn.flattenAnnotated = true → p.mode = .byVal → p.sizeBytes ≤ flattenByValMaxBytes)) ∧
  (∀ cs ∈ fn.callSites,
    cs.callee ≠ "" ∧ mvsCallValid cs.args) ∧
  (∀ sv ∈ fn.slices,
    sv.name ≠ "" ∧ sv.escapesScope = false)

private theorem validateBorrowParams_sound (fnName : String) (flattenAnnotated : Bool) :
    ∀ (params : List BorrowParamSpec),
      validateBorrowParams fnName flattenAnnotated params = .ok →
      ∀ p ∈ params,
        p.name ≠ "" ∧
        (p.mode = .inBorrow → p.mutated = false) ∧
        (flattenAnnotated = true → p.mode = .byVal → p.sizeBytes ≤ flattenByValMaxBytes)
  | [], _, p, hp => by cases hp
  | hd :: tl, h, p, hp => by
      simp only [validateBorrowParams] at h
      by_cases hEmpty : hd.name.isEmpty = true
      · simp [hEmpty] at h
      · by_cases hMut : (hd.mode == .inBorrow && hd.mutated) = true
        · simp [hEmpty, hMut] at h
        · by_cases hLarge : (flattenAnnotated && (hd.mode == .byVal) &&
              decide (hd.sizeBytes > flattenByValMaxBytes)) = true
          · simp [hEmpty, hLarge, hMut] at h
          · simp only [hEmpty, hMut, hLarge, Bool.false_eq_true, ↓reduceIte] at h
            cases hp with
            | head =>
                refine ⟨?_, ?_, ?_⟩
                · simpa [String.isEmpty_iff] using hEmpty
                · intro hMode
                  cases hM : hd.mutated
                  · rfl
                  · exfalso
                    apply hMut
                    simp [hMode, hM]; decide
                · intro hFlat hByVal
                  have hNotGt : ¬ (hd.sizeBytes > flattenByValMaxBytes) := by
                    intro hGt
                    apply hLarge
                    simp [hFlat, hByVal, hGt]; decide
                  omega
            | tail _ hmem =>
                exact validateBorrowParams_sound fnName flattenAnnotated tl h p hmem

private theorem validateBorrowCallSites_sound (fnName : String) :
    ∀ (sites : List BorrowCallSiteSpec),
      validateBorrowCallSites fnName sites = .ok →
      ∀ cs ∈ sites, cs.callee ≠ "" ∧ mvsCallValid cs.args
  | [], _, cs, hcs => by cases hcs
  | hd :: tl, h, cs, hcs => by
      simp only [validateBorrowCallSites] at h
      by_cases hEmpty : hd.callee.isEmpty = true
      · simp [hEmpty] at h
      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
        cases hMvs : checkPairwiseMvs hd.args with
        | some root => simp [hMvs] at h
        | none =>
            simp only [hMvs] at h
            cases hcs with
            | head =>
                exact ⟨by simpa [String.isEmpty_iff] using hEmpty,
                  checkPairwiseMvs_none_implies_mvsCallValid hd.args hMvs⟩
            | tail _ hmem =>
                exact validateBorrowCallSites_sound fnName tl h cs hmem

private theorem validateBorrowSliceViews_sound (fnName : String) :
    ∀ (views : List BorrowSliceViewSpec),
      validateBorrowSliceViews fnName views = .ok →
      ∀ sv ∈ views, sv.name ≠ "" ∧ sv.escapesScope = false
  | [], _, sv, hsv => by cases hsv
  | hd :: tl, h, sv, hsv => by
      simp only [validateBorrowSliceViews] at h
      by_cases hEmpty : hd.name.isEmpty = true
      · simp [hEmpty] at h
      · by_cases hEsc : hd.escapesScope = true
        · simp [hEmpty, hEsc] at h
        · simp only [hEmpty, hEsc, Bool.false_eq_true, ↓reduceIte] at h
          cases hsv with
          | head =>
              exact ⟨by simpa [String.isEmpty_iff] using hEmpty,
                by cases hE : hd.escapesScope <;> simp_all⟩
          | tail _ hmem =>
              exact validateBorrowSliceViews_sound fnName tl h sv hmem

/-- Soundness theorem for a single `BorrowSliceFn`. -/
theorem validateBorrowSliceFn_sound (fn : BorrowSliceFn)
    (h : validateBorrowSliceFn fn = .ok) :
    borrowSliceFnValid fn := by
  unfold validateBorrowSliceFn at h
  by_cases hName : fn.name.isEmpty = true
  · simp [hName] at h
  · simp only [hName, Bool.false_eq_true, ↓reduceIte] at h
    cases hP : validateBorrowParams fn.name fn.flattenAnnotated fn.params with
    | invalid f => simp [hP] at h
    | ok =>
        simp only [hP] at h
        cases hC : validateBorrowCallSites fn.name fn.callSites with
        | invalid f => simp [hC] at h
        | ok =>
            simp only [hC] at h
            exact ⟨by simpa [String.isEmpty_iff] using hName,
              validateBorrowParams_sound fn.name fn.flattenAnnotated fn.params hP,
              validateBorrowCallSites_sound fn.name fn.callSites hC,
              validateBorrowSliceViews_sound fn.name fn.slices h⟩

private theorem validateBorrowSliceFns_mem {fns : List BorrowSliceFn}
    (h : validateBorrowSliceFns fns = .ok) :
    ∀ fn ∈ fns, validateBorrowSliceFn fn = .ok := by
  induction fns with
  | nil => intro fn hfn; cases hfn
  | cons hd tl ih =>
      simp only [validateBorrowSliceFns] at h
      cases h1 : validateBorrowSliceFn hd with
      | invalid f => simp [h1] at h
      | ok =>
          simp only [h1] at h
          intro fn hfn
          cases hfn with
          | head => exact h1
          | tail _ hmem => exact ih h fn hmem

/-- Main Soundness Theorem (`fermix#124` A1/A2 — `fmx-tv-v3` `borrow-slice` Witness Soundness):
If `validateBorrowSliceWitness w = .ok`, then `w.functions` is non-empty and every function
satisfies `borrowSliceFnValid`:
1. `in` parameters never mutate (`mutated = false`),
2. every call site satisfies `mvsCallValid` (`in × in` shared reads pass; `inout × in` and
   `inout × inout` on the same root are rejected),
3. every `Slice` view has `escapesScope = false`,
4. `@flatten` functions have zero `byVal` parameters with `sizeBytes > 64`. -/
theorem validateBorrowSliceWitness_sound (w : BorrowSliceWitness)
    (h : validateBorrowSliceWitness w = .ok) :
    w.functions ≠ [] ∧ ∀ fn ∈ w.functions, borrowSliceFnValid fn := by
  unfold validateBorrowSliceWitness at h
  by_cases hEmpty : w.functions.isEmpty = true
  · simp [hEmpty] at h
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨by simpa [List.isEmpty_iff] using hEmpty, fun fn hfn => ?_⟩
    exact validateBorrowSliceFn_sound fn (validateBorrowSliceFns_mem h fn hfn)

/-! ## 6. Concrete Positive & Counterexample Witnesses (`validateBorrowSliceWitness`) -/

/-- Positive witness: `in × in` shared reads, non-escaping `Slice`, and `byVal` `≤ 64` bytes
in a `@flatten` function are accepted. -/
theorem validateBorrowSliceWitness_accepts_in_in_shared_read :
    let w : BorrowSliceWitness := {
      source := "test_ok.fmx",
      functions := [{
        name := "dot_in", flattenAnnotated := true,
        params := [
          { name := "a", mode := .inBorrow, sizeBytes := 128, mutated := false },
          { name := "b", mode := .inBorrow, sizeBytes := 128, mutated := false },
          { name := "n", mode := .byVal, sizeBytes := 8, mutated := false }
        ],
        callSites := [{
          callee := "sum_pair",
          args := [⟨0, .param .inBorrow⟩, ⟨0, .param .inBorrow⟩]
        }],
        slices := [{ name := "win", root := 0, kind := .readSlice, escapesScope := false }]
      }]
    }
    validateBorrowSliceWitness w = .ok := by
  decide

/-- Counterexample: mutating an `in` parameter is rejected. -/
theorem validateBorrowSliceWitness_rejects_mutated_in_param :
    let w : BorrowSliceWitness := {
      source := "test_mut_in.fmx",
      functions := [{
        name := "bad_in", flattenAnnotated := false,
        params := [{ name := "x", mode := .inBorrow, sizeBytes := 64, mutated := true }],
        callSites := [], slices := []
      }]
    }
    validateBorrowSliceWitness w = .invalid (.mutatedInParam "bad_in" "x") := by
  decide

/-- Counterexample: `inout × in` aliasing on the same root is rejected. -/
theorem validateBorrowSliceWitness_rejects_inout_in_alias :
    let w : BorrowSliceWitness := {
      source := "test_alias_rw.fmx",
      functions := [{
        name := "bad_rw", flattenAnnotated := false,
        params := [],
        callSites := [{
          callee := "mix",
          args := [⟨0, .param .inoutBorrow⟩, ⟨0, .param .inBorrow⟩]
        }],
        slices := []
      }]
    }
    validateBorrowSliceWitness w = .invalid (.aliasingConflict "bad_rw" "mix" 0) := by
  decide

/-- Counterexample: `inout × inout` aliasing on the same root is rejected. -/
theorem validateBorrowSliceWitness_rejects_inout_inout_alias :
    let w : BorrowSliceWitness := {
      source := "test_alias_ww.fmx",
      functions := [{
        name := "bad_ww", flattenAnnotated := false,
        params := [],
        callSites := [{
          callee := "swap",
          args := [⟨3, .param .inoutBorrow⟩, ⟨3, .param .inoutBorrow⟩]
        }],
        slices := []
      }]
    }
    validateBorrowSliceWitness w = .invalid (.aliasingConflict "bad_ww" "swap" 3) := by
  decide

/-- Counterexample: escaping `Slice` view (`escapesScope = true`) is rejected. -/
theorem validateBorrowSliceWitness_rejects_escaping_slice :
    let w : BorrowSliceWitness := {
      source := "test_esc_slice.fmx",
      functions := [{
        name := "bad_slice", flattenAnnotated := false,
        params := [], callSites := [],
        slices := [{ name := "view", root := 0, kind := .readSlice, escapesScope := true }]
      }]
    }
    validateBorrowSliceWitness w = .invalid (.escapingSliceView "bad_slice" "view") := by
  decide

/-- Counterexample: `@flatten` function with `byVal` parameter `> 64` bytes is rejected. -/
theorem validateBorrowSliceWitness_rejects_flatten_large_byval :
    let w : BorrowSliceWitness := {
      source := "test_flatten_byval.fmx",
      functions := [{
        name := "hot_copy", flattenAnnotated := true,
        params := [{ name := "big", mode := .byVal, sizeBytes := 128, mutated := false }],
        callSites := [], slices := []
      }]
    }
    validateBorrowSliceWitness w = .invalid (.flattenLargeByVal "hot_copy" "big" 128) := by
  decide


/-! ## 7. Dynamic Lower-Bound Zero-Copy Sub-Slice (`s[lo..hi]`) Soundness -/

/-- Dominating bounds guard for a zero-copy sub-slice `s[lo..hi]` of a slice with length `len`.
Covers dynamic-bound slicing patterns such as `wire[17..ct_end]` (`17 ≤ ct_end ∧ ct_end ≤ wire.len`)
and `pkt[q_next..pkt.len]` (`q_next ≤ pkt.len`). -/
def SubSliceGuard (lo hi len : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ len

/-- Checked zero-copy sub-slice projection `view[lo..hi]`:
advances `ptr` by `lo`, sets `len := hi - lo`, and preserves `root`, `kind`, and `scope`
without copying backing storage or widening escape scope. -/
def SliceView.subSlice (view : SliceView) (lo hi : Nat) : Except AccessError SliceView :=
  if lo ≤ hi ∧ hi ≤ view.len then
    .ok { root := view.root
        , ptr := view.ptr + lo
        , len := hi - lo
        , kind := view.kind
        , scope := view.scope }
  else
    .error (.outOfBounds (hi : Int) view.len)

/-- Dynamic lower-bound sub-slice length never underflows and never exceeds parent length:
given `lo ≤ hi` and `hi ≤ len`, `(hi - lo) + lo = hi` and `hi - lo ≤ len`. -/
theorem subslice_bounds_no_underflow (lo hi len : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ len) :
    (hi - lo) + lo = hi ∧ hi - lo ≤ len := by
  omega

/-- Every element index `i` in-bounds of `s[lo..hi]` (`i < hi - lo`) maps to a parent offset
`lo + i` strictly below both `hi` and `len`. -/
theorem subslice_offset_in_bounds (lo hi len i : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ len) (hi_lt : i < hi - lo) :
    lo + i < hi ∧ lo + i < len := by
  omega

/-- Empty one-past-the-end sub-slice safety (`s[len..len]` or any `lo = hi ≤ len`):
produces a valid zero-length slice (`hi - lo = 0`) with zero dereferenceable elements. -/
theorem subslice_empty_one_past_end_safe (lo hi len : Nat)
    (heq : lo = hi) (_hhi : hi ≤ len) :
    hi - lo = 0 := by
  omega

/-- Zero-copy `SliceView.subSlice` soundness: under `lo ≤ hi ≤ view.len`, `view.subSlice lo hi`
succeeds, preserves `root`/`kind`/`scope` (`NoEscape`), and agrees address-for-address with
indexing the parent `view` at `lo + i` for every `i < hi - lo`. -/
theorem subslice_view_sound (view : SliceView) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ view.len) :
    ∃ sub, view.subSlice lo hi = .ok sub ∧
      sub.root = view.root ∧
      sub.ptr = view.ptr + lo ∧
      sub.len = hi - lo ∧
      sub.kind = view.kind ∧
      sub.scope = view.scope ∧
      sliceEscapeValid sub view.scope .noEscape = true ∧
      ∀ i, i < sub.len → sub.indexAddr (i : Int) = view.indexAddr ((lo + i : Nat) : Int) := by
  refine ⟨{ root := view.root, ptr := view.ptr + lo, len := hi - lo,
            kind := view.kind, scope := view.scope }, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [SliceView.subSlice, hlo, hhi]
  · simp [sliceEscapeValid]; decide
  · intro i hi_lt
    dsimp only at hi_lt
    have hparent : lo + i < view.len := (subslice_offset_in_bounds lo hi view.len i hlo hhi hi_lt).2
    have hi_int : (0 : Int) ≤ (i : Int) ∧ (i : Int) < ((hi - lo : Nat) : Int) := by omega
    have hp_int : (0 : Int) ≤ ((lo + i : Nat) : Int) ∧ ((lo + i : Nat) : Int) < (view.len : Int) := by omega
    simp only [SliceView.indexAddr, hi_int, hp_int, and_self, ↓reduceIte, Int.toNat_natCast]
    congr 1
    omega

/-- Concrete pattern witness 1 (`wire[17..ct_end]`):
under `17 ≤ ct_end ∧ ct_end ≤ wireLen`, the dynamic sub-slice has length `ct_end - 17 ≤ wireLen`
and every index `i < ct_end - 17` accesses `17 + i < wireLen`. -/
theorem subslice_wire_17_ct_end_sound (ct_end wireLen : Nat)
    (hlo : 17 ≤ ct_end) (hhi : ct_end ≤ wireLen) :
    (ct_end - 17) + 17 = ct_end ∧ ct_end - 17 ≤ wireLen ∧
    ∀ i < ct_end - 17, 17 + i < ct_end ∧ 17 + i < wireLen :=
  ⟨(subslice_bounds_no_underflow 17 ct_end wireLen hlo hhi).1,
   (subslice_bounds_no_underflow 17 ct_end wireLen hlo hhi).2,
   fun i hi_lt => subslice_offset_in_bounds 17 ct_end wireLen i hlo hhi hi_lt⟩

/-- Concrete pattern witness 2 (`pkt[q_next..pkt.len]`):
under `q_next ≤ pktLen`, the suffix sub-slice has length `pktLen - q_next ≤ pktLen`,
is empty when `q_next = pktLen` (one-past-end safe), and every index `i < pktLen - q_next`
accesses `q_next + i < pktLen`. -/
theorem subslice_pkt_q_next_len_sound (q_next pktLen : Nat)
    (hlo : q_next ≤ pktLen) :
    (pktLen - q_next) + q_next = pktLen ∧ pktLen - q_next ≤ pktLen ∧
    (q_next = pktLen → pktLen - q_next = 0) ∧
    ∀ i < pktLen - q_next, q_next + i < pktLen :=
  ⟨(subslice_bounds_no_underflow q_next pktLen pktLen hlo (Nat.le_refl pktLen)).1,
   (subslice_bounds_no_underflow q_next pktLen pktLen hlo (Nat.le_refl pktLen)).2,
   fun heq => subslice_empty_one_past_end_safe q_next pktLen pktLen heq (Nat.le_refl pktLen),
   fun i hi_lt => (subslice_offset_in_bounds q_next pktLen pktLen i hlo (Nat.le_refl pktLen) hi_lt).2⟩

/-! ## 8. Dynamic Signed-`i64` Subslice Lowering & Triple `N_TRAP(1)` Guards (`#708`) -/

/-- Native backend trap code emitted for out-of-bounds or invalid subslice bounds (`N_TRAP(1)`). -/
abbrev trapCodeSubsliceOob : Nat := 1

/-- Outcome of lowering a dynamic subslice expression with runtime trap guards. -/
inductive SubsliceResult (α : Type) where
  | ok (val : α)
  | trap (code : Nat)
  deriving DecidableEq, Repr, BEq

/-- All four syntactic subslice range forms for signed `i64` bounds. -/
inductive SubsliceForm where
  /-- Explicit range `s[lo..hi]`. -/
  | range (lo hi : BitVec 64)
  /-- Open-ended suffix `s[lo..]`, resolved to `(lo, len)`. -/
  | toEnd (lo : BitVec 64)
  /-- Open-started prefix `s[..hi]`, resolved to `(0, hi)`. -/
  | fromStart (hi : BitVec 64)
  /-- Full slice `s[..]`, resolved to `(0, len)`. -/
  | full
  deriving DecidableEq, Repr, BEq

/-- Resolve omitted bounds against the runtime slice length `len`. -/
def SubsliceForm.resolve (len : BitVec 64) : SubsliceForm → BitVec 64 × BitVec 64
  | .range lo hi => (lo, hi)
  | .toEnd lo => (lo, len)
  | .fromStart hi => (0#64, hi)
  | .full => (0#64, len)

/-- Runtime fat slice representation `(ptr, len)` with 64-bit length word. -/
structure DynSlice where
  ptr : Nat
  len : BitVec 64
  deriving DecidableEq, Repr, BEq

/-- Guard 1 (`#708`): signed `i64` lower bound is negative (`lo < 0`). -/
def dynSubsliceGuard1NegLo (lo : BitVec 64) : Bool :=
  decide (lo.toInt < 0)

/-- Guard 2 (`#708`): signed `i64` bounds are reversed (`hi < lo`). -/
def dynSubsliceGuard2HiLtLo (lo hi : BitVec 64) : Bool :=
  decide (hi.toInt < lo.toInt)

/-- Guard 3 (`#708`): unsigned 64-bit upper bound exceeds length (`(u64)hi > (u64)len`). -/
def dynSubsliceGuard3U64HiGtLen (hi len : BitVec 64) : Bool :=
  decide (len.toNat < hi.toNat)

/-- Lowered dynamic subslice semantics enforcing the exact triple `N_TRAP(1)` runtime guards:
1. `lo < 0` (signed) → `trap 1`
2. `hi < lo` (signed) → `trap 1`
3. `(u64)hi > (u64)len` (unsigned) → `trap 1`
Otherwise returns `{ ptr := s.ptr + lo.toNat, len := hi - lo }`. -/
def lowerDynSubslice (s : DynSlice) (form : SubsliceForm) : SubsliceResult DynSlice :=
  let (lo, hi) := form.resolve s.len
  if dynSubsliceGuard1NegLo lo then
    .trap trapCodeSubsliceOob
  else if dynSubsliceGuard2HiLtLo lo hi then
    .trap trapCodeSubsliceOob
  else if dynSubsliceGuard3U64HiGtLen hi s.len then
    .trap trapCodeSubsliceOob
  else
    .ok { ptr := s.ptr + lo.toNat, len := hi - lo }

private theorem bitvec64_toNat_eq_toInt_of_nonneg (x : BitVec 64) (h : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  by_cases hlt : x.toNat < 2 ^ 63
  · simp [BitVec.toInt, show 2 * x.toNat < 2 ^ 64 by omega]
  · exfalso
    have : x.toInt = (x.toNat : Int) - 2 ^ 64 := by
      simp [BitVec.toInt, show ¬ (2 * x.toNat < 2 ^ 64) by omega]
    have hpow := x.isLt
    omega

/-- **Triple-guard success soundness**: passing all 3 guards implies `0 ≤ lo ≤ hi ≤ len`
(both signed and unsigned), zero subtraction underflow, `sub.len ≤ len`, and exact pointer
offset `s.ptr + lo.toNat`. -/
theorem dynSubslice_ok_implies_bounds (s sub : DynSlice) (lo hi : BitVec 64)
    (hok : lowerDynSubslice s (.range lo hi) = .ok sub) :
    0 ≤ lo.toInt ∧
    lo.toInt ≤ hi.toInt ∧
    lo.toNat ≤ hi.toNat ∧
    hi.toNat ≤ s.len.toNat ∧
    sub.len.toNat = hi.toNat - lo.toNat ∧
    sub.len.toNat ≤ s.len.toNat ∧
    sub.ptr = s.ptr + lo.toNat := by
  unfold lowerDynSubslice SubsliceForm.resolve at hok
  dsimp only at hok
  unfold dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo dynSubsliceGuard3U64HiGtLen at hok
  by_cases h1 : lo.toInt < 0
  · simp [h1] at hok
  · by_cases h2 : hi.toInt < lo.toInt
    · simp [h1, h2] at hok
    · by_cases h3 : s.len.toNat < hi.toNat
      · simp [h1, h2, h3] at hok
      · simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte,
          SubsliceResult.ok.injEq] at hok
        subst hok
        have hlo0 : 0 ≤ lo.toInt := by omega
        have hlo_hi_i : lo.toInt ≤ hi.toInt := by omega
        have hhi0 : 0 ≤ hi.toInt := by omega
        have hlo_nat : (lo.toNat : Int) = lo.toInt := bitvec64_toNat_eq_toInt_of_nonneg lo hlo0
        have hhi_nat : (hi.toNat : Int) = hi.toInt := bitvec64_toNat_eq_toInt_of_nonneg hi hhi0
        have hlo_le_hi : lo.toNat ≤ hi.toNat := by omega
        have hhi_le_len : hi.toNat ≤ s.len.toNat := by omega
        have hsub : (hi - lo).toNat = hi.toNat - lo.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlo_le_hi)]
        exact ⟨hlo0, hlo_hi_i, hlo_le_hi, hhi_le_len, hsub, by dsimp only; omega, rfl⟩

/-- **Refinement into Section 7's `SliceView.subSlice`**: when `lowerDynSubslice` succeeds on
`⟨view.ptr, BitVec.ofNat 64 view.len⟩`, `view.subSlice lo.toNat hi.toNat` succeeds with the
exact same pointer offset and length. -/
theorem dynSubslice_ok_refines_nat_subSlice (view : SliceView) (lo hi : BitVec 64)
    (sub : DynSlice) (hlen : view.len < 2 ^ 64)
    (hok : lowerDynSubslice ⟨view.ptr, BitVec.ofNat 64 view.len⟩ (.range lo hi) = .ok sub) :
    ∃ vsub, view.subSlice lo.toNat hi.toNat = .ok vsub ∧
      vsub.ptr = sub.ptr ∧ vsub.len = sub.len.toNat := by
  have hb := dynSubslice_ok_implies_bounds ⟨view.ptr, BitVec.ofNat 64 view.len⟩ sub lo hi hok
  rcases hb with ⟨_, _, hlo_hi, hhi_len, hsub_len, _, hptr⟩
  have hlen_nat : (BitVec.ofNat 64 view.len).toNat = view.len := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  rw [hlen_nat] at hhi_len
  refine ⟨{ root := view.root, ptr := view.ptr + lo.toNat, len := hi.toNat - lo.toNat,
            kind := view.kind, scope := view.scope }, ?_, hptr.symm, hsub_len.symm⟩
  simp [SliceView.subSlice, hlo_hi, hhi_len]

/-- **Guard 1 trap**: negative signed `lo` always triggers `N_TRAP(1)`. -/
theorem dynSubslice_guard1_neg_lo_traps (s : DynSlice) (lo hi : BitVec 64)
    (hneg : lo.toInt < 0) :
    lowerDynSubslice s (.range lo hi) = .trap 1 := by
  simp [lowerDynSubslice, SubsliceForm.resolve, dynSubsliceGuard1NegLo, hneg, trapCodeSubsliceOob]

/-- **Guard 2 trap**: reversed signed bounds (`hi < lo`) trigger `N_TRAP(1)`. -/
theorem dynSubslice_guard2_hi_lt_lo_traps (s : DynSlice) (lo hi : BitVec 64)
    (hrev : hi.toInt < lo.toInt) :
    lowerDynSubslice s (.range lo hi) = .trap 1 := by
  unfold lowerDynSubslice SubsliceForm.resolve dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo
  by_cases h1 : lo.toInt < 0 <;> simp [h1, hrev, trapCodeSubsliceOob]

/-- **Guard 3 trap**: unsigned `(u64)hi > (u64)len` triggers `N_TRAP(1)`. -/
theorem dynSubslice_guard3_u64_hi_gt_len_traps (s : DynSlice) (lo hi : BitVec 64)
    (hgt : s.len.toNat < hi.toNat) :
    lowerDynSubslice s (.range lo hi) = .trap 1 := by
  unfold lowerDynSubslice SubsliceForm.resolve
    dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo dynSubsliceGuard3U64HiGtLen
  by_cases h1 : lo.toInt < 0
  · simp [h1, trapCodeSubsliceOob]
  · by_cases h2 : hi.toInt < lo.toInt <;> simp [h1, h2, hgt, trapCodeSubsliceOob]

/-- **Exact triple-guard trap characterization**: `lowerDynSubslice` traps with `N_TRAP(1)` iff
at least one of the three guards is violated. -/
theorem dynSubslice_any_guard_violated_traps (s : DynSlice) (lo hi : BitVec 64) :
    lowerDynSubslice s (.range lo hi) = .trap 1 ↔
      lo.toInt < 0 ∨ hi.toInt < lo.toInt ∨ s.len.toNat < hi.toNat := by
  constructor
  · intro ht
    by_cases h1 : lo.toInt < 0
    · exact Or.inl h1
    · by_cases h2 : hi.toInt < lo.toInt
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : s.len.toNat < hi.toNat
        · exact Or.inr (Or.inr h3)
        · unfold lowerDynSubslice SubsliceForm.resolve
            dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo dynSubsliceGuard3U64HiGtLen at ht
          simp [h1, h2, h3] at ht
  · rintro (h1 | h2 | h3)
    · exact dynSubslice_guard1_neg_lo_traps s lo hi h1
    · exact dynSubslice_guard2_hi_lt_lo_traps s lo hi h2
    · exact dynSubslice_guard3_u64_hi_gt_len_traps s lo hi h3

/-- **Empty subslice soundness (`lo = hi ≤ len`)**: yields a valid zero-length slice at
`s.ptr + lo.toNat` with zero dereferenceable elements. -/
theorem dynSubslice_empty_eq_bounds_ok (s : DynSlice) (lo hi : BitVec 64)
    (hnonneg : 0 ≤ lo.toInt) (heq : lo = hi) (hle : hi.toNat ≤ s.len.toNat) :
    lowerDynSubslice s (.range lo hi) = .ok { ptr := s.ptr + lo.toNat, len := 0#64 } ∧
    ∀ i : Nat, ¬ i < (0#64).toNat := by
  subst heq
  refine ⟨?_, fun i hi_lt => by simp at hi_lt⟩
  unfold lowerDynSubslice SubsliceForm.resolve
    dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo dynSubsliceGuard3U64HiGtLen
  simp [show ¬ lo.toInt < 0 by omega, show ¬ s.len.toNat < lo.toNat by omega]

/-- **Omitted full slice (`s[..]`)**: identity whenever `s.len` is non-negative signed `i64`. -/
theorem dynSubslice_full_is_identity (s : DynSlice) (hlen : 0 ≤ s.len.toInt) :
    lowerDynSubslice s .full = .ok s := by
  unfold lowerDynSubslice SubsliceForm.resolve
    dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo dynSubsliceGuard3U64HiGtLen
  simp [show ¬ s.len.toInt < 0 by omega]

/-- **Omitted prefix slice (`s[..hi]`)**: succeeds iff `0 ≤ hi.toInt ∧ hi.toNat ≤ s.len.toNat`
with `ptr = s.ptr` and `len = hi`, else traps with `N_TRAP(1)`. -/
theorem dynSubslice_fromStart_sound (s : DynSlice) (hi : BitVec 64) :
    (0 ≤ hi.toInt ∧ hi.toNat ≤ s.len.toNat →
      lowerDynSubslice s (.fromStart hi) = .ok { ptr := s.ptr, len := hi }) ∧
    (hi.toInt < 0 ∨ s.len.toNat < hi.toNat →
      lowerDynSubslice s (.fromStart hi) = .trap 1) := by
  have heq : lowerDynSubslice s (.fromStart hi) = lowerDynSubslice s (.range 0#64 hi) := rfl
  rw [heq]
  constructor
  · rintro ⟨hhi0, hle⟩
    unfold lowerDynSubslice SubsliceForm.resolve
      dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo dynSubsliceGuard3U64HiGtLen
    simp [show ¬ hi.toInt < 0 by omega, show ¬ s.len.toNat < hi.toNat by omega]
  · rintro (hneg | hgt)
    · exact dynSubslice_guard2_hi_lt_lo_traps s 0#64 hi hneg
    · exact dynSubslice_guard3_u64_hi_gt_len_traps s 0#64 hi hgt

/-- **Omitted suffix slice (`s[lo..]`)**: for non-negative signed `s.len`, succeeds iff
`0 ≤ lo.toInt ∧ lo.toNat ≤ s.len.toNat` with `ptr = s.ptr + lo.toNat` and `len = s.len - lo`,
else traps with `N_TRAP(1)`. -/
theorem dynSubslice_toEnd_sound (s : DynSlice) (lo : BitVec 64) (hlen : 0 ≤ s.len.toInt) :
    (0 ≤ lo.toInt ∧ lo.toNat ≤ s.len.toNat →
      lowerDynSubslice s (.toEnd lo) = .ok { ptr := s.ptr + lo.toNat, len := s.len - lo }) ∧
    (lo.toInt < 0 ∨ s.len.toNat < lo.toNat →
      lowerDynSubslice s (.toEnd lo) = .trap 1) := by
  have heq : lowerDynSubslice s (.toEnd lo) = lowerDynSubslice s (.range lo s.len) := rfl
  rw [heq]
  have hlen_nat : (s.len.toNat : Int) = s.len.toInt := bitvec64_toNat_eq_toInt_of_nonneg s.len hlen
  constructor
  · rintro ⟨hlo0, hle⟩
    have hlo_nat : (lo.toNat : Int) = lo.toInt := bitvec64_toNat_eq_toInt_of_nonneg lo hlo0
    unfold lowerDynSubslice SubsliceForm.resolve
      dynSubsliceGuard1NegLo dynSubsliceGuard2HiLtLo dynSubsliceGuard3U64HiGtLen
    simp [show ¬ lo.toInt < 0 by omega, show ¬ s.len.toInt < lo.toInt by omega]
  · rintro (hneg | hgt)
    · exact dynSubslice_guard1_neg_lo_traps s lo s.len hneg
    · by_cases h1 : lo.toInt < 0
      · exact dynSubslice_guard1_neg_lo_traps s lo s.len h1
      · apply dynSubslice_guard2_hi_lt_lo_traps
        have hlo_nat : (lo.toNat : Int) = lo.toInt :=
          bitvec64_toNat_eq_toInt_of_nonneg lo (by omega)
        omega

/-- **Counterexample — negative `lo` (`s[-1..4]`) traps with `N_TRAP(1)`**. -/
theorem dynSubslice_neg_lo_counterexample :
    lowerDynSubslice ⟨0x1000, 8#64⟩ (.range (-1#64) 4#64) = .trap 1 := by
  decide

/-- **Counterexample — reversed bounds (`s[5..2]`) trap with `N_TRAP(1)`**. -/
theorem dynSubslice_reversed_bounds_counterexample :
    lowerDynSubslice ⟨0x1000, 8#64⟩ (.range 5#64 2#64) = .trap 1 := by
  decide

/-- **Counterexample — `hi > len` (`s[2..10]`) traps with `N_TRAP(1)`**. -/
theorem dynSubslice_hi_gt_len_counterexample :
    lowerDynSubslice ⟨0x1000, 8#64⟩ (.range 2#64 10#64) = .trap 1 := by
  decide

/-- **Counterexample — signed-negative `hi = -1` interpreted as unsigned `u64` (`2^64 - 1 > 8`)**:
Guard 3 itself fires on `(-1#64, 8#64)`, and both `s[0..-1]` and `s[..-1]` trap with `N_TRAP(1)`. -/
theorem dynSubslice_neg_hi_u64_wrap_trap_witness :
    dynSubsliceGuard3U64HiGtLen (-1#64) 8#64 = true ∧
    (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 ∧
    lowerDynSubslice ⟨0x1000, 8#64⟩ (.range 0#64 (-1#64)) = .trap 1 ∧
    lowerDynSubslice ⟨0x1000, 8#64⟩ (.fromStart (-1#64)) = .trap 1 := by
  decide

/-! ## 9. Byte-Buffer Checked Write Operational Semantics & Non-Mutation Soundness -/

/-- Functional single-byte update on a backing byte buffer `Nat → UInt8`. -/
def writeByteAt (buf : Nat → UInt8) (idx : Nat) (val : UInt8) : Nat → UInt8 :=
  fun i => if i = idx then val else buf i

/-- Operational checked write step through an `AccessKind`:
succeeds and updates byte `idx` to `val` iff `ak.canMutate = true`; otherwise fails with `none`. -/
def execSliceWrite (ak : AccessKind) (buf : Nat → UInt8) (idx : Nat) (val : UInt8) :
    Option (Nat → UInt8) :=
  if ak.canMutate then some (writeByteAt buf idx val) else none

/-- Single-step state transition driven by `execSliceWrite`: failed writes leave the buffer intact. -/
def execSliceWriteStep (ak : AccessKind) (buf : Nat → UInt8) (op : Nat × UInt8) :
    Nat → UInt8 :=
  match execSliceWrite ak buf op.1 op.2 with
  | some buf' => buf'
  | none => buf

/-- Execute a finite trace of checked byte writes through `ak`. -/
def execSliceWriteTrace (ak : AccessKind) (buf : Nat → UInt8) :
    List (Nat × UInt8) → Nat → UInt8
  | [] => buf
  | op :: rest => execSliceWriteTrace ak (execSliceWriteStep ak buf op) rest

/-- **General Read-Only Byte-Preservation Soundness**:
For ANY `AccessKind` with `ak.canMutate = false` (covering `.param .byVal`,
`.param .inBorrow`, and `.slice .readSlice`) and ANY trace of checked write operations
`ops : List (Nat × UInt8)`:
1. every single checked write fails (`none`), and
2. executing the entire trace preserves EVERY byte of the backing buffer identically. -/
theorem readonly_access_preserves_every_byte
    (ak : AccessKind) (buf : Nat → UInt8) (ops : List (Nat × UInt8))
    (hro : ak.canMutate = false) :
    (∀ idx val, execSliceWrite ak buf idx val = none) ∧
    (∀ i, execSliceWriteTrace ak buf ops i = buf i) := by
  refine ⟨fun idx val => by simp [execSliceWrite, hro], ?_⟩
  induction ops generalizing buf with
  | nil => intro i; rfl
  | cons op rest ih =>
      intro i
      simp only [execSliceWriteTrace, execSliceWriteStep, execSliceWrite, hro,
        Bool.false_eq_true, ↓reduceIte]
      exact ih buf i

/-- **In-Borrow, Read-Slice, and By-Val Trace Non-Mutation Corollary**:
Executing ANY finite sequence of checked writes through `AccessKind.param .inBorrow`,
`AccessKind.slice .readSlice`, or `AccessKind.param .byVal` strictly preserves the entire
backing buffer byte-for-byte. -/
theorem inBorrow_and_readSlice_trace_non_mutating
    (buf : Nat → UInt8) (ops : List (Nat × UInt8)) :
    (∀ i, execSliceWriteTrace (.param .inBorrow) buf ops i = buf i) ∧
    (∀ i, execSliceWriteTrace (.slice .readSlice) buf ops i = buf i) ∧
    (∀ i, execSliceWriteTrace (.param .byVal) buf ops i = buf i) :=
  ⟨(readonly_access_preserves_every_byte (.param .inBorrow) buf ops rfl).2,
   (readonly_access_preserves_every_byte (.slice .readSlice) buf ops rfl).2,
   (readonly_access_preserves_every_byte (.param .byVal) buf ops rfl).2⟩

/-- **Positive Satisfiability Witness**:
Writing through `.slice .mutSlice` succeeds, updates the target byte (`0 → 0xA5`),
and leaves every other byte unchanged. -/
theorem mut_slice_write_updates_byte_witness :
    let buf0 : Nat → UInt8 := fun _ => 0
    ∃ buf', execSliceWrite (.slice .mutSlice) buf0 3 0xA5 = some buf' ∧
      buf' 3 = 0xA5 ∧
      buf' 3 ≠ buf0 3 ∧
      ∀ i, i ≠ 3 → buf' i = buf0 i := by
  dsimp only
  refine ⟨writeByteAt (fun _ => 0) 3 0xA5, rfl, ?_, ?_, ?_⟩
  · simp [writeByteAt]
  · simp [writeByteAt]
  · intro i hne
    simp [writeByteAt, hne]

/-- Unchecked byte write bypassing `AccessKind.canMutate` (used strictly to witness
why the `canMutate` gate is essential). -/
def execSliceWriteUnchecked (_ak : AccessKind) (buf : Nat → UInt8) (idx : Nat) (val : UInt8) :
    Nat → UInt8 :=
  writeByteAt buf idx val

/-- **Destructive Negative Counterexample**:
Bypassing `canMutate` allows a write through `.param .inBorrow` to silently clobber
byte `2` (`0x11 → 0xFF`), whereas the checked operational step rejects it and preserves
byte `2` as `0x11`. -/
theorem unchecked_inborrow_write_clobbers_byte_witness :
    let buf0 : Nat → UInt8 := fun _ => 0x11
    execSliceWrite (.param .inBorrow) buf0 2 0xFF = none ∧
    execSliceWriteTrace (.param .inBorrow) buf0 [(2, 0xFF)] 2 = 0x11 ∧
    execSliceWriteUnchecked (.param .inBorrow) buf0 2 0xFF 2 = 0xFF ∧
    execSliceWriteUnchecked (.param .inBorrow) buf0 2 0xFF 2 ≠ buf0 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact (readonly_access_preserves_every_byte (.param .inBorrow) (fun _ => 0x11)
      [(2, 0xFF)] rfl).2 2
  · simp [execSliceWriteUnchecked, writeByteAt]
  · simp [execSliceWriteUnchecked, writeByteAt]

end FermixFormal.BorrowSlice
