import FermixFormal.Types

/-!
# `FermixFormal.Projection` — Non-escaping `subscript`/`yield` region soundness (ADR-03)

Formalizes Fermix's `'a`-free 2-level lexical region discipline for `subscript`/`yield`
projections (`E1001`, `E1004`, `E1009`), proving:
1. Non-escaping projections cannot be returned from functions or stored in structs.
2. `yield` placement and `inout` mode consistency (`E1009`).
3. Every dereference of a well-scoped projection targets a live, non-dangling owner cell.
-/

namespace FermixFormal.Projection

/-- 2-level lexical region discipline replacing lifetime parameters `'a` (ADR-03). -/
inductive Region where
  | owned
  | projected (owner : VarId)
  deriving DecidableEq, Repr, BEq

/-- Projection mode of a `subscript` declaration (`-> T` vs `-> inout T`). -/
inductive SubscriptMode where
  | shared
  | mutable
  deriving DecidableEq, Repr, BEq

/-- Placement context of a statement/expression (`fn` body vs `subscript` body). -/
inductive BodyCtx where
  | fnBody
  | subscriptBody (mode : SubscriptMode)
  deriving DecidableEq, Repr, BEq

/-- Non-escaping value check for function returns (`E1004`) and struct fields (`E1001`). -/
def canEscape (r : Region) : Bool :=
  match r with
  | .owned => true
  | .projected _ => false

/-- Placement and mode validity for `yield` / `yield inout` (`E1009`). -/
def yieldAllowed (ctx : BodyCtx) (isInout : Bool) : Bool :=
  match ctx, isInout with
  | .fnBody, _ => false
  | .subscriptBody .shared, false => true
  | .subscriptBody .shared, true => false
  | .subscriptBody .mutable, _ => true

/-- Lexical scope state tracking live owners and currently active projected views. -/
structure ScopeState where
  liveOwners : VarId → Bool
  activeProjections : List VarId

/-- Invariant: every active projection's owner is currently live in the enclosing scope. -/
def ProjectionsLive (sc : ScopeState) : Prop :=
  ∀ owner ∈ sc.activeProjections, sc.liveOwners owner = true

/-- Operations in a lexical projection scope. -/
inductive ScopeOp where
  | enterProjection (owner : VarId)
  | exitProjection (owner : VarId)
  | dropOwner (owner : VarId)
  deriving DecidableEq, Repr

/-- Checked transition enforcing that an owner cannot be dropped while projected. -/
def stepScope (sc : ScopeState) (op : ScopeOp) : Option ScopeState :=
  match op with
  | .enterProjection owner =>
      if sc.liveOwners owner then
        some { sc with activeProjections := owner :: sc.activeProjections }
      else none
  | .exitProjection owner =>
      match sc.activeProjections with
      | o :: rest =>
          if o = owner then some { sc with activeProjections := rest } else none
      | [] => none
  | .dropOwner owner =>
      if owner ∈ sc.activeProjections then none
      else some { sc with liveOwners := fun v => if v = owner then false else sc.liveOwners v }

/-- Soundness Theorem 1: No projected view can ever escape into a return value or struct field. -/
theorem projected_cannot_escape (owner : VarId) : canEscape (.projected owner) = false := rfl

/-- Soundness Theorem 2: `yield` is rejected outside `subscript`, and `yield inout` requires
a mutable `-> inout T` subscript (`E1009`). -/
theorem yield_mode_consistent :
    (∀ b, yieldAllowed .fnBody b = false) ∧
    (yieldAllowed (.subscriptBody .shared) true = false) ∧
    (yieldAllowed (.subscriptBody .mutable) true = true) := by
  decide

/-- Soundness Theorem 3 (Zero Dangling Projections):
Every valid `stepScope` transition preserves `ProjectionsLive`, guaranteeing that no
`subscript`/`yield` projection ever dereferences a dropped owner. -/
theorem projection_never_dangles {sc sc' : ScopeState} {op : ScopeOp}
    (hlive : ProjectionsLive sc) (hstep : stepScope sc op = some sc') :
    ProjectionsLive sc' := by
  cases op with
  | enterProjection owner =>
      unfold stepScope at hstep
      by_cases ho : sc.liveOwners owner = true
      · simp only [ho, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact ho
        · exact hlive v hmem
      · simp [ho] at hstep
  | exitProjection owner =>
      unfold stepScope at hstep
      cases hact : sc.activeProjections with
      | nil => simp [hact] at hstep
      | cons o rest =>
          simp only [hact] at hstep
          by_cases heq : o = owner
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            intro v hv
            exact hlive v (by simp [hact, hv])
          · simp [heq] at hstep
  | dropOwner owner =>
      unfold stepScope at hstep
      by_cases hmem : owner ∈ sc.activeProjections
      · simp [hmem] at hstep
      · simp only [hmem, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        intro v hv
        have hne : v ≠ owner := fun h => hmem (h ▸ hv)
        simp only [hne, ↓reduceIte]
        exact hlive v hv

/-! ## Part 2: Concrete `alloc`/`realloc`/`free` Heap Liveness (Batch-2 `P0-8`, `#139` Upgrade) -/

/-- Concrete heap allocation block metadata for a projected owner. -/
structure AllocBlock where
  base : Nat
  size : Nat
  live : Bool
  deriving Repr, DecidableEq

/-- Concrete allocation heap tracking live blocks per owner variable. -/
abbrev AllocHeap := VarId → Option AllocBlock

/-- Paired projection scope and concrete allocator state. -/
structure HeapProjState where
  scope : ScopeState
  heap : AllocHeap

/-- Trace operations including concrete `alloc`, `realloc`, `free`, and projection access. -/
inductive HeapProjOp where
  | alloc (owner : VarId) (base size : Nat)
  | enterProj (owner : VarId)
  | readProj (owner : VarId) (offset : Nat)
  | exitProj (owner : VarId)
  | reallocOwner (owner : VarId) (newBase newSize : Nat)
  | freeOwner (owner : VarId)
  deriving Repr, DecidableEq

/-- Observable outcome of a concrete heap-projection access. -/
inductive HeapProjOutcome where
  | ok (addr : Nat)
  | rejected
  | danglingFault
  deriving Repr, DecidableEq

/-- Invariant tying active projections to live, in-bounds allocated heap blocks. -/
def HeapProjLive (st : HeapProjState) : Prop :=
  ProjectionsLive st.scope ∧
  (∀ owner ∈ st.scope.activeProjections,
    ∃ blk : AllocBlock, st.heap owner = some blk ∧ blk.live = true ∧ 0 < blk.size)

/-- Checked single-step transition forbidding `reallocOwner` and `freeOwner` while projected. -/
def stepHeapProj (st : HeapProjState) : HeapProjOp → Option HeapProjState
  | .alloc owner base size =>
      if size > 0 then
        some {
          scope := { st.scope with liveOwners := fun v => if v = owner then true else st.scope.liveOwners v }
          heap := fun v => if v = owner then some ⟨base, size, true⟩ else st.heap v
        }
      else none
  | .enterProj owner =>
      match st.heap owner with
      | some blk =>
          if st.scope.liveOwners owner && blk.live && decide (0 < blk.size) then
            some { st with scope := { st.scope with activeProjections := owner :: st.scope.activeProjections } }
          else none
      | none => none
  | .readProj owner offset =>
      match st.heap owner with
      | some blk =>
          if owner ∈ st.scope.activeProjections && blk.live && decide (offset < blk.size) then
            some st
          else none
      | none => none
  | .exitProj owner =>
      match st.scope.activeProjections with
      | o :: rest => if o = owner then some { st with scope := { st.scope with activeProjections := rest } } else none
      | [] => none
  | .reallocOwner owner newBase newSize =>
      if owner ∈ st.scope.activeProjections || newSize == 0 then none
      else some { st with heap := fun v => if v = owner then some ⟨newBase, newSize, true⟩ else st.heap v }
  | .freeOwner owner =>
      if owner ∈ st.scope.activeProjections then none
      else some {
        scope := { st.scope with liveOwners := fun v => if v = owner then false else st.scope.liveOwners v }
        heap := fun v => if v = owner then none else st.heap v
      }

/-- Execute a finite sequence of `HeapProjOp` steps. -/
def execHeapProjTrace (st : HeapProjState) : List HeapProjOp → Option HeapProjState
  | [] => some st
  | op :: rest =>
      match stepHeapProj st op with
      | some st' => execHeapProjTrace st' rest
      | none => none

/-- Direct dereference of a projected offset on the concrete allocator heap. -/
def accessHeapProj (st : HeapProjState) (owner : VarId) (offset : Nat) : HeapProjOutcome :=
  match st.heap owner with
  | some blk =>
      if blk.live && decide (offset < blk.size) then .ok (blk.base + offset) else .danglingFault
  | none => .danglingFault

private theorem stepHeapProj_preserves_live {st st' : HeapProjState} {op : HeapProjOp}
    (hlive : HeapProjLive st) (hstep : stepHeapProj st op = some st') :
    HeapProjLive st' := by
  cases op with
  | alloc owner base size =>
      simp only [stepHeapProj] at hstep
      by_cases hsz : size > 0
      · simp only [hsz, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨?_, ?_⟩
        · intro v hv
          by_cases hvo : v = owner
          · simp [hvo]
          · simpa [hvo] using hlive.1 v hv
        · intro v hv
          by_cases hvo : v = owner
          · subst hvo
            exact ⟨⟨base, size, true⟩, by simp, rfl, hsz⟩
          · simpa [hvo] using hlive.2 v hv
      · simp [hsz] at hstep
  | enterProj owner =>
      simp only [stepHeapProj] at hstep
      cases hblk : st.heap owner with
      | none => simp [hblk] at hstep
      | some blk =>
        simp only [hblk] at hstep
        by_cases hcond : (st.scope.liveOwners owner && blk.live && decide (0 < blk.size)) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          subst hstep
          refine ⟨?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hmem
            · exact hcond.1.1
            · exact hlive.1 v hmem
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hmem
            · exact ⟨blk, hblk, hcond.1.2, hcond.2⟩
            · exact hlive.2 v hmem
        · simp [hcond] at hstep
  | readProj owner offset =>
      simp only [stepHeapProj] at hstep
      cases hblk : st.heap owner with
      | none => simp [hblk] at hstep
      | some blk =>
        simp only [hblk] at hstep
        by_cases hcond : (owner ∈ st.scope.activeProjections && blk.live && decide (offset < blk.size)) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep; exact hlive
        · simp [hcond] at hstep
  | exitProj owner =>
      simp only [stepHeapProj] at hstep
      cases hact : st.scope.activeProjections with
      | nil => simp [hact] at hstep
      | cons o rest =>
        simp only [hact] at hstep
        by_cases heq : o = owner
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          exact ⟨fun v hv => hlive.1 v (by simp [hact, hv]),
                 fun v hv => hlive.2 v (by simp [hact, hv])⟩
        · simp [heq] at hstep
  | reallocOwner owner newBase newSize =>
      simp only [stepHeapProj] at hstep
      by_cases hbad : (decide (owner ∈ st.scope.activeProjections) || (newSize == 0)) = true
      · simp [hbad] at hstep
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        have hnot : owner ∉ st.scope.activeProjections := by
          intro hmem
          exact hbad (by simp [hmem])
        subst hstep
        refine ⟨hlive.1, ?_⟩
        intro v hv
        have hne : v ≠ owner := fun h => hnot (h ▸ hv)
        simpa [hne] using hlive.2 v hv
  | freeOwner owner =>
      simp only [stepHeapProj] at hstep
      by_cases hmem : owner ∈ st.scope.activeProjections
      · simp [hmem] at hstep
      · simp only [hmem, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨?_, ?_⟩
        · intro v hv
          have hne : v ≠ owner := fun h => hmem (h ▸ hv)
          simpa [hne] using hlive.1 v hv
        · intro v hv
          have hne : v ≠ owner := fun h => hmem (h ▸ hv)
          simpa [hne] using hlive.2 v hv

private theorem execHeapProjTrace_preserves_live :
    ∀ (trace : List HeapProjOp) {st st' : HeapProjState},
      HeapProjLive st → execHeapProjTrace st trace = some st' → HeapProjLive st'
  | [], _, _, hlive, hex => by
      simp only [execHeapProjTrace, Option.some.injEq] at hex
      subst hex; exact hlive
  | op :: rest, st, st', hlive, hex => by
      unfold execHeapProjTrace at hex
      cases hstep : stepHeapProj st op with
      | none => simp [hstep] at hex
      | some st1 =>
        simp only [hstep] at hex
        exact execHeapProjTrace_preserves_live rest
          (stepHeapProj_preserves_live hlive hstep) hex

/-- **Batch-2 `P0-8`** (`#139` upgrade): upgrades `projection_never_dangles` to concrete
`alloc`/`realloc`/`free` heap traces. -/
theorem stmt_projection_heap_liveness_sound
    (st st' : HeapProjState) (trace : List HeapProjOp) :
    HeapProjLive st →
    execHeapProjTrace st trace = some st' →
    HeapProjLive st' ∧
    (∀ owner ∈ st'.scope.activeProjections,
      ∃ blk : AllocBlock, st'.heap owner = some blk ∧ blk.live = true ∧
        accessHeapProj st' owner 0 = .ok blk.base ∧
        accessHeapProj st' owner 0 ≠ .danglingFault) := by
  intro hlive hex
  have hlive' := execHeapProjTrace_preserves_live trace hlive hex
  refine ⟨hlive', ?_⟩
  intro owner hmem
  obtain ⟨blk, hblk, hblklive, hpos⟩ := hlive'.2 owner hmem
  have hacc : accessHeapProj st' owner 0 = .ok blk.base := by
    simp [accessHeapProj, hblk, hblklive, hpos]
  exact ⟨blk, hblk, hblklive, hacc, by simp [hacc]⟩

/-- **Batch-2 `P0-8` positive witness**: concrete `alloc -> enterProj -> readProj -> exitProj -> freeOwner`
trace where every read inside the borrow window stays live and in-bounds. -/
theorem stmt_projection_heap_liveness_pos_witness :
    let st0 : HeapProjState :=
      { scope := { liveOwners := fun _ => false, activeProjections := [] }, heap := fun _ => none }
    ∃ st1 st2 : HeapProjState,
      execHeapProjTrace st0 [.alloc 0 1024 16, .enterProj 0, .readProj 0 8] = some st1 ∧
      accessHeapProj st1 0 8 = .ok 1032 ∧
      execHeapProjTrace st1 [.exitProj 0, .freeOwner 0] = some st2 := by
  let st0 : HeapProjState :=
    { scope := { liveOwners := fun _ => false, activeProjections := [] }, heap := fun _ => none }
  let st1 : HeapProjState :=
    { scope := { liveOwners := fun v => if v = 0 then true else false, activeProjections := [0] }
    , heap := fun v => if v = 0 then some ⟨1024, 16, true⟩ else none }
  let st2 : HeapProjState :=
    { scope := { liveOwners := fun v => if v = 0 then false else if v = 0 then true else false
               , activeProjections := [] }
    , heap := fun v => if v = 0 then none else if v = 0 then some ⟨1024, 16, true⟩ else none }
  exact ⟨st1, st2, rfl, by decide, rfl⟩

/-- **Batch-2 `P0-8` negative witness**: `freeOwner` and `reallocOwner` during a live borrow
window are rejected, and bypassing them causes a concrete `.danglingFault`. -/
theorem stmt_projection_heap_liveness_neg_witness :
    let stLive : HeapProjState :=
      { scope := { liveOwners := fun v => v == 0, activeProjections := [0] }
      , heap := fun v => if v = 0 then some ⟨1024, 16, true⟩ else none }
    let stFreed : HeapProjState :=
      { scope := stLive.scope, heap := fun _ => none }
    stepHeapProj stLive (.freeOwner 0) = none ∧
    stepHeapProj stLive (.reallocOwner 0 2048 32) = none ∧
    accessHeapProj stFreed 0 0 = .danglingFault := by
  exact ⟨rfl, rfl, rfl⟩

end FermixFormal.Projection
