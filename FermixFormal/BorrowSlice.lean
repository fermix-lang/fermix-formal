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

end FermixFormal.BorrowSlice
