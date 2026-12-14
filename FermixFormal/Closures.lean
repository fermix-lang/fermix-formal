import FermixFormal.MVS

/-!
# `FermixFormal.Closures` — Non-Escaping Closures (`fermix#35` E2)

Formalizes lexical non-escaping closures that capture local variables by read (`let`)
or exclusive mutable (`inout`) access without `'a` lifetime annotations:

1. `closure_cannot_escape_captured_scope`: a well-scoped non-escaping closure cannot
   escape to an outer lexical scope shallower than any of its captured places.
2. `closure_captures_respect_exclusivity`: well-formed closure captures satisfy the
   MVS Law of Exclusivity (no `inout`/`inout` or `inout`/`read` aliasing).
-/

namespace FermixFormal.Closures

open FermixFormal.MVS

/-- Lexical scope depth: `0` is global/return-outermost; larger numbers are deeper blocks. -/
abbrev ScopeDepth := Nat

/-- Capture access mode inside a non-escaping closure. -/
inductive CaptureMode where
  | Read
  | Inout
  deriving DecidableEq, Repr, BEq

/-- A single captured local place with its defining lexical scope depth. -/
structure Capture where
  place : Place
  mode  : CaptureMode
  defScope : ScopeDepth
  deriving DecidableEq, Repr

/-- A non-escaping closure living at `closureScope` with a list of captured places. -/
structure NonEscapingClosure where
  closureScope : ScopeDepth
  captures : List Capture
  deriving DecidableEq, Repr

/-- Well-scopedness: every captured place outlives the closure (`defScope ≤ closureScope`). -/
def NonEscapingClosure.wellScoped (c : NonEscapingClosure) : Prop :=
  ∀ cap ∈ c.captures, cap.defScope ≤ c.closureScope

/-- A closure can legally flow into `targetScope` iff it does not escape its defining scope. -/
def canFlowTo (c : NonEscapingClosure) (targetScope : ScopeDepth) : Prop :=
  c.closureScope ≤ targetScope

/-- Theorem 1: Any target scope receiving a well-scoped non-escaping closure is at least
as deep as every captured place's defining scope (captures can never dangle). -/
theorem closure_cannot_escape_captured_scope
    (c : NonEscapingClosure) (targetScope : ScopeDepth)
    (hws : c.wellScoped) (hflow : canFlowTo c targetScope) :
    ∀ cap ∈ c.captures, cap.defScope ≤ targetScope := by
  intro cap hmem
  exact Nat.le_trans (hws cap hmem) hflow

/-- Two captures conflict if their places overlap and at least one is `Inout`. -/
def capturesConflict (a b : Capture) : Prop :=
  a.place.overlaps b.place ∧ (a.mode = .Inout ∨ b.mode = .Inout)

/-- Pairwise exclusivity across a closure's capture list. -/
def capturesExclusive : List Capture → Prop
  | [] => True
  | c :: cs => (∀ c' ∈ cs, ¬ capturesConflict c c') ∧ capturesExclusive cs

/-- Theorem 2: If a closure's capture list is exclusive, no `Inout` capture can alias
any later `Inout` or `Read` capture in the same closure. -/
theorem closure_captures_respect_exclusivity
    (c : Capture) (cs : List Capture)
    (hexcl : capturesExclusive (c :: cs))
    (hmode : c.mode = .Inout)
    (c' : Capture) (hmem : c' ∈ cs) :
    ¬ c.place.overlaps c'.place := by
  intro hov
  exact hexcl.1 c' hmem ⟨hov, Or.inl hmode⟩

end FermixFormal.Closures
