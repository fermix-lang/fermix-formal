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

end FermixFormal.Projection
