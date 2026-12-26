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

/-!
## Fallible Closures: Lexical Effect-Boundary Isolation & Result Trampoline (`fermix#694`, `#695`, `#703`)

Formalizes `fn(...) -> T ! E` closures:
- `FallibleSig`: `Option ErrTy` (`none` = infallible, `some E` = fallible returning `T ! E`).
- `checkEffectScope`: lexical effect-boundary checker that resets `currentSig := clSig`
  upon entering a closure literal (never inheriting the enclosing function's error signature).
- `ResVal` trampoline lowering for both block-body and expression-body (`=> expr`) closures.
-/

namespace FermixFormal.Closures

/-- Error type identifier in the effect-scope model. -/
abbrev ErrTy := Nat

/-- Function or closure fallibility signature:
    - `none` = infallible (`fn(...) -> T`)
    - `some E` = fallible (`fn(...) -> T ! E`) -/
abbrev FallibleSig := Option ErrTy

/-- Whether a closure body is a block `{ ... }` or a single expression `=> expr`. -/
inductive ClosureBodyKind where
  | block
  | expr
  deriving DecidableEq, Repr, BEq

/-- Lexical scope descriptor tracking the active error signature and enclosing kind. -/
inductive LexicalScope where
  | fnScope (sig : FallibleSig)
  | closureScope (clSig : FallibleSig) (enclosing : LexicalScope)
  | catchScope (handledErr : ErrTy) (enclosing : LexicalScope)
  deriving DecidableEq, Repr

/-- Active effect signature visible inside a lexical scope.
    Entering a `closureScope` **resets** the signature to `clSig` (isolation). -/
def LexicalScope.activeSig : LexicalScope → FallibleSig
  | .fnScope sig => sig
  | .closureScope clSig _ => clSig
  | .catchScope err _ => some err

/-- Expressions relevant to fallible effect propagation and closure isolation. -/
inductive EffExpr where
  | unit
  | val (v : Nat)
  | retOk (inner : EffExpr)
  | retErr (errTy : ErrTy) (inner : EffExpr)
  | tryProp (errTy : ErrTy) (inner : EffExpr)
  | catchExpr (handledErr : ErrTy) (body : EffExpr) (handler : EffExpr)
  | closureLit (clSig : FallibleSig) (kind : ClosureBodyKind) (body : EffExpr)
  | callClosure (callee : EffExpr) (arg : EffExpr)
  | seq (first : EffExpr) (rest : EffExpr)
  deriving DecidableEq, Repr

/-- Lexical effect checker for `EffExpr` under the current active `FallibleSig`.

Key rules:
- `closureLit clSig _ body`: **resets** `currentSig` to `clSig` (lexical isolation —
  never inherits the enclosing function's `Option ErrTy`).
- `tryProp errTy inner`: requires `currentSig = some errTy` and checks `inner` under `currentSig`.
- `retErr errTy inner`: requires `currentSig = some errTy` and checks `inner` under `currentSig`.
- `catchExpr handledErr body handler`: checks `body` under the local catch scope `some handledErr`,
  and checks `handler` under the enclosing `currentSig`.
- `callClosure callee arg`: checks both subexpressions under `currentSig`; calling a fallible
  closure yields a `ResVal` rather than implicitly propagating. -/
def checkEffectScope (currentSig : FallibleSig) : EffExpr → Bool
  | .unit => true
  | .val _ => true
  | .retOk inner => checkEffectScope currentSig inner
  | .retErr errTy inner =>
      (currentSig == some errTy) && checkEffectScope currentSig inner
  | .tryProp errTy inner =>
      (currentSig == some errTy) && checkEffectScope currentSig inner
  | .catchExpr handledErr body handler =>
      checkEffectScope (some handledErr) body && checkEffectScope currentSig handler
  | .closureLit clSig _ body =>
      checkEffectScope clSig body
  | .callClosure callee arg =>
      checkEffectScope currentSig callee && checkEffectScope currentSig arg
  | .seq first rest =>
      checkEffectScope currentSig first && checkEffectScope currentSig rest

/-- Check an expression directly under a `LexicalScope` stack. -/
def checkInScope (scope : LexicalScope) (e : EffExpr) : Bool :=
  checkEffectScope scope.activeSig e

/-- Theorem 3 (`fermix#694` `E2003`):
    Even when the enclosing function is fallible (`some E`), an infallible closure
    (`clSig = none`) containing `?` (`tryProp`) is ALWAYS rejected by `checkEffectScope`. -/
theorem tryProp_rejected_in_infallible_closure_inside_fallible_fn
    (outerErr propErr : ErrTy) (kind : ClosureBodyKind) (inner : EffExpr) :
    checkEffectScope (some outerErr) (.closureLit none kind (.tryProp propErr inner)) = false := by
  simp [checkEffectScope]

/-- Theorem 4 (`fermix#694` / `fermix#695`):
    Even when the enclosing function is infallible (`none`), a fallible closure
    (`clSig = some E`) containing `?` (`tryProp E inner`) with a well-scoped operand
    is accepted and isolates error propagation to the closure's own signature. -/
theorem tryProp_accepted_in_fallible_closure_inside_infallible_fn
    (err : ErrTy) (kind : ClosureBodyKind) (inner : EffExpr)
    (hinner : checkEffectScope (some err) inner = true) :
    checkEffectScope none (.closureLit (some err) kind (.tryProp err inner)) = true := by
  simp [checkEffectScope, hinner]

/-- Theorem 5:
    Checking a `closureLit` depends ONLY on `clSig` and `body`, completely independent
    of the enclosing function's `outerSig`. -/
theorem closure_effect_scope_independent_of_enclosing
    (outerSig₁ outerSig₂ clSig : FallibleSig) (kind : ClosureBodyKind) (body : EffExpr) :
    checkEffectScope outerSig₁ (.closureLit clSig kind body) =
    checkEffectScope outerSig₂ (.closureLit clSig kind body) := by
  rfl

/-- Corollary: `checkEffectScope` on a closure equals checking its body directly under `clSig`. -/
theorem closure_effect_scope_eq_body_under_clSig
    (outerSig clSig : FallibleSig) (kind : ClosureBodyKind) (body : EffExpr) :
    checkEffectScope outerSig (.closureLit clSig kind body) =
    checkEffectScope clSig body := by
  rfl

/-- Entering a nested `closureScope` resets `LexicalScope.activeSig` to `clSig`,
    regardless of the enclosing scope stack. -/
theorem lexical_closure_scope_resets_sig
    (clSig : FallibleSig) (enclosing : LexicalScope) :
    (LexicalScope.closureScope clSig enclosing).activeSig = clSig := by
  rfl

/-- Entering a `catchScope` introduces a local `some handledErr` effect boundary
    without mutating the enclosing function's signature. -/
theorem catch_scope_isolates_handled_err
    (outerSig : FallibleSig) (handledErr : ErrTy) (body handler : EffExpr) :
    checkEffectScope outerSig (.catchExpr handledErr body handler) =
    (checkEffectScope (some handledErr) body && checkEffectScope outerSig handler) := by
  rfl

/-!
### Result-Tagged Trampoline Lowering (`fermix#695`, `fermix#703`)

Models the runtime `Result<T, E>` representation used when lowering both block-body
and expression-body (`fn(...) -> T ! E => expr`) fallible closures through a trampoline.
-/

/-- Runtime Result-tagged value returned by a lowered fallible closure trampoline. -/
inductive ResVal (α : Type) (ε : Type) where
  | ok (v : α)
  | err (e : ε)
  deriving DecidableEq, Repr

/-- Map a pure function over the `ok` payload while leaving `err` untouched. -/
def ResVal.mapOk {α β ε : Type} (f : α → β) : ResVal α ε → ResVal β ε
  | .ok v => .ok (f v)
  | .err e => .err e

/-- Monadic bind used by `?` (`tryProp`) propagation inside a fallible closure body. -/
def ResVal.bind {α β ε : Type} (r : ResVal α ε) (k : α → ResVal β ε) : ResVal β ε :=
  match r with
  | .ok v => k v
  | .err e => .err e

/-- A lowered fallible closure body operating on an input argument `α` and returning `ResVal β ε`. -/
inductive LoweredClosureBody (α β ε : Type) where
  /-- Block body `{ ... }` that already constructs explicit `ResVal` returns. -/
  | blockBody (run : α → ResVal β ε)
  /-- Expression body `=> expr` that evaluates to a `ResVal` (auto-wrapping pure values as `.ok`
      and propagating `.err` from inner fallible subexpressions). -/
  | exprBody (eval : α → ResVal β ε)

/-- Direct evaluation of a fallible closure body on argument `x`. -/
def evalClosureDirect {α β ε : Type} (body : LoweredClosureBody α β ε) (x : α) : ResVal β ε :=
  match body with
  | .blockBody run => run x
  | .exprBody eval => eval x

/-- Lifted trampoline wrapper generated for a fallible closure:
    preserves `.ok v` tagging and short-circuits `.err e` without unwinding outer frames. -/
def liftTrampoline {α β ε : Type} (body : LoweredClosureBody α β ε) : α → ResVal β ε :=
  match body with
  | .blockBody run => fun x =>
      match run x with
      | .ok v => .ok v
      | .err e => .err e
  | .exprBody eval => fun x =>
      match eval x with
      | .ok v => .ok v
      | .err e => .err e

/-- Auto-wrapping constructor for a pure expression-body fallible closure (`fn(x) -> T ! E => pureExpr x`). -/
def wrapPureExprBody {α β ε : Type} (f : α → β) : LoweredClosureBody α β ε :=
  .exprBody (fun x => .ok (f x))

/-- Constructor for an error-propagating expression-body fallible closure (`fn(x) -> T ! E => g(x)?`). -/
def wrapTryExprBody {α β γ ε : Type} (step : α → ResVal β ε) (finish : β → γ) :
    LoweredClosureBody α γ ε :=
  .exprBody (fun x => (step x).bind (fun y => .ok (finish y)))

/-- Theorem 6: Calling a fallible closure through the lifted `ResVal` trampoline
    matches direct evaluation identically for both block-body and expression-body closures. -/
theorem trampoline_matches_direct {α β ε : Type}
    (body : LoweredClosureBody α β ε) (x : α) :
    liftTrampoline body x = evalClosureDirect body x := by
  cases body with
  | blockBody run =>
      cases h : run x <;> simp [liftTrampoline, evalClosureDirect, h]
  | exprBody eval =>
      cases h : eval x <;> simp [liftTrampoline, evalClosureDirect, h]

/-- Theorem 7 (`fermix#703`):
    Lowering an expression-body fallible closure preserves `ResVal` tagging:
    1. Pure `ok` values wrap as `.ok (f x)`.
    2. Error-propagating `=> step(x)?` returns `.ok (finish y)` on `.ok y` and `.err e` on `.err e`.
    3. Calling through the lifted trampoline agrees with direct evaluation in all cases. -/
theorem exprBody_fallible_closure_result_sound {α β γ ε : Type}
    (eval : α → ResVal β ε) (f : α → β)
    (step : α → ResVal β ε) (finish : β → γ) (x : α) :
    (liftTrampoline (.exprBody eval) x = evalClosureDirect (.exprBody eval) x) ∧
    (liftTrampoline (wrapPureExprBody (ε := ε) f) x = .ok (f x)) ∧
    (∀ y, step x = .ok y →
      liftTrampoline (wrapTryExprBody step finish) x = .ok (finish y)) ∧
    (∀ e, step x = .err e →
      liftTrampoline (wrapTryExprBody step finish) x = .err e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact trampoline_matches_direct (.exprBody eval) x
  · simp [liftTrampoline, wrapPureExprBody]
  · intro y hstep
    simp [liftTrampoline, wrapTryExprBody, ResVal.bind, hstep]
  · intro e hstep
    simp [liftTrampoline, wrapTryExprBody, ResVal.bind, hstep]

end FermixFormal.Closures
