/-!
# `FermixFormal.VerifiedLowering` — Phase 1 Verified Lowering & Translation Validation (`defer` / `errdefer` + `@builtin`)

Formalizes a closed-inductive Surface IR (`SurfStmt`) and a defer-free Core IR (`CoreStmt`),
a total reference lowering pass (`lowerStmt` / `lowerProgram`), and observable trace operational
semantics (`evalSurfProgram` / `evalCore`) with zero external dependencies, zero `sorry`, and
zero custom axioms.

## Motivation
Raw-token inline statement emitters (such as ad-hoc text rewriters that strip `@` or skip
`@builtin` forms inside `defer` / `errdefer`) can silently drop `@print`, `@assert`, or `@panic`
calls during lowering. Modeling both Surface IR and Core IR as closed inductive types in Lean 4
makes dropping a `@builtin` constructor structurally impossible, and the semantic preservation
theorem mechanically certifies exact trace and outcome equivalence across:

1. **Structural Defer-Freedom (`lower_is_defer_free`)**:
   - `CoreStmt` contains no `defer` or `errdefer` constructors, and `lowerProgram` produces
     a structurally defer-free `CoreStmt`.
2. **Full Semantic Preservation (`lower_defer_preserves_semantics`)**:
   - For every `s : SurfStmt`, `evalCore (lowerProgram s) = evalSurfProgram s` — preserving
     both `Outcome` (`normal`, `retOk`, `retErr`, `panicked`) and exact `List TraceEvent`
     across `seq`, `block`, `ifThenElse`, `defer`, `errdefer`, `retOk`, `retErr`,
     `@print`, `@assert`, `@panic`, `call`, `assign`, and `sinkReinit`.
3. **Builtin & `sinkReinit` Preservation (`lower_preserves_builtin_print`, `lower_preserves_sink_reinit`)**:
   - Direct theorems guaranteeing `@print` inside `defer`/`errdefer` and `inout`
     take-and-reinitialize (`sinkReinit`) traces are never dropped.
4. **Parametric LIFO Unwinding & Regression Witnesses**:
   - Parametric LIFO theorems for nested `defer` + `errdefer` on both `retErr` and `retOk`.
   - Concrete `rfl`/`decide` regression theorems mirroring the real-world `defer @print(42)`
     vs `defer { @print(42); }` bug, plus a counterexample witness
     (`buggy_drop_builtin_defer_unsound_witness`) proving that dropping `@builtin` inside
     `defer` violates semantic preservation.
-/

namespace FermixFormal.VerifiedLowering

/-! ## 1. Observable Trace Events & Execution Outcomes -/

/-- Observable runtime trace events produced by Surface IR and Core IR evaluation. -/
inductive TraceEvent where
  | evPrint (val : Int)
  | evAssert (ok : Bool)
  | evPanic (code : Int)
  | evCall (fnId : Nat)
  | evAssign (varId : Nat) (val : Int)
  | evDrop (varId : Nat)
  | evSinkReinit (varId : Nat) (val : Int)
  deriving Repr, DecidableEq

/-- Control-flow outcome of evaluating a statement or program. -/
inductive Outcome where
  | normal
  | retOk (val : Int)
  | retErr (errCode : Int)
  | panicked (code : Int)
  deriving Repr, DecidableEq

/-- Distinguishes unconditional `defer` from error-only `errdefer`. -/
inductive CleanupKind where
  | always
  | onErr
  deriving Repr, DecidableEq

/-! ## 2. Closed Inductive Surface IR (`SurfStmt`) & Defer-Free Core IR (`CoreStmt`) -/

/-- Closed inductive Surface IR explicitly modeling `@builtin` intrinsics,
`inout` take-and-reinitialize (`sinkReinit`), control flow, `defer`, and `errdefer`. -/
inductive SurfStmt where
  | skip
  | builtinPrint (val : Int)
  | builtinAssert (cond : Bool)
  | builtinPanic (code : Int)
  | call (fnId : Nat)
  | assign (varId : Nat) (val : Int)
  | sinkReinit (varId : Nat) (val : Int)
  | seq (s1 s2 : SurfStmt)
  | block (body : SurfStmt)
  | ifThenElse (cond : Bool) (tBranch fBranch : SurfStmt)
  | retOk (val : Int)
  | retErr (errCode : Int)
  | defer (body : SurfStmt)
  | errdefer (body : SurfStmt)
  deriving Repr, DecidableEq

/-- Closed inductive Core IR with zero `defer` / `errdefer` constructs: all cleanups
are explicitly materialized into sequential control flow prior to backend emission. -/
inductive CoreStmt where
  | skip
  | builtinPrint (val : Int)
  | builtinAssert (cond : Bool)
  | builtinPanic (code : Int)
  | call (fnId : Nat)
  | assign (varId : Nat) (val : Int)
  | sinkReinit (varId : Nat) (val : Int)
  | seq (s1 s2 : CoreStmt)
  | ifThenElse (cond : Bool) (tBranch fBranch : CoreStmt)
  | retOk (val : Int)
  | retErr (errCode : Int)
  deriving Repr, DecidableEq

/-- Structural predicate confirming a `CoreStmt` contains no residual `defer`/`errdefer`
constructs and consists exclusively of lowered Core IR nodes. -/
def CoreStmt.isDeferFree : CoreStmt → Bool
  | .skip => true
  | .builtinPrint _ => true
  | .builtinAssert _ => true
  | .builtinPanic _ => true
  | .call _ => true
  | .assign _ _ => true
  | .sinkReinit _ _ => true
  | .seq s1 s2 => s1.isDeferFree && s2.isDeferFree
  | .ifThenElse _ tBranch fBranch => tBranch.isDeferFree && fBranch.isDeferFree
  | .retOk _ => true
  | .retErr _ => true

/-! ## 3. Total Reference Lowering (`lowerStmt` / `lowerProgram`) -/

/-- Filter a LIFO cleanup stack to only unconditional (`defer`) entries,
skipping `errdefer` entries on normal exit or `retOk`. -/
def filterAlways {α : Type} : List (CleanupKind × α) → List α
  | [] => []
  | (.always, x) :: xs => x :: filterAlways xs
  | (.onErr, _) :: xs => filterAlways xs

/-- Extract all cleanup actions (both `defer` and `errdefer`) in exact LIFO order
for error unwinding (`retErr`). -/
def allCleanups {α : Type} : List (CleanupKind × α) → List α
  | [] => []
  | (_, x) :: xs => x :: allCleanups xs

/-- Materialize a LIFO list of `CoreStmt` cleanups into sequential `CoreStmt` execution. -/
def unwindCore : List CoreStmt → CoreStmt
  | [] => .skip
  | c :: cs => .seq c (unwindCore cs)

/-- Total reference lowering from Surface IR to defer-free Core IR.
Threads `outer` (enclosing-scope cleanups) and `localCleanups` (current-scope cleanups)
in LIFO order (head = most recently registered). -/
def lowerStmt (outer localCleanups : List (CleanupKind × CoreStmt)) :
    SurfStmt → CoreStmt × List (CleanupKind × CoreStmt)
  | .skip => (.skip, localCleanups)
  | .builtinPrint v => (.builtinPrint v, localCleanups)
  | .builtinAssert cond => (.builtinAssert cond, localCleanups)
  | .builtinPanic code => (.builtinPanic code, localCleanups)
  | .call fnId => (.call fnId, localCleanups)
  | .assign varId val => (.assign varId val, localCleanups)
  | .sinkReinit varId val => (.sinkReinit varId val, localCleanups)
  | .seq s1 s2 =>
      let (c1, local1) := lowerStmt outer localCleanups s1
      let (c2, local2) := lowerStmt outer local1 s2
      (.seq c1 c2, local2)
  | .block body =>
      let (cBody, bodyCleanups) := lowerStmt (localCleanups ++ outer) [] body
      (.seq cBody (unwindCore (filterAlways bodyCleanups)), localCleanups)
  | .ifThenElse cond tBranch fBranch =>
      let (cThen, tCleanups) := lowerStmt (localCleanups ++ outer) [] tBranch
      let (cElse, fCleanups) := lowerStmt (localCleanups ++ outer) [] fBranch
      (.ifThenElse cond
        (.seq cThen (unwindCore (filterAlways tCleanups)))
        (.seq cElse (unwindCore (filterAlways fCleanups))),
       localCleanups)
  | .retOk v =>
      (.seq (unwindCore (filterAlways (localCleanups ++ outer))) (.retOk v), localCleanups)
  | .retErr e =>
      (.seq (unwindCore (allCleanups (localCleanups ++ outer))) (.retErr e), localCleanups)
  | .defer body =>
      let (cBody, bodyCleanups) := lowerStmt [] [] body
      let loweredBody := CoreStmt.seq cBody (unwindCore (filterAlways bodyCleanups))
      (.skip, (.always, loweredBody) :: localCleanups)
  | .errdefer body =>
      let (cBody, bodyCleanups) := lowerStmt [] [] body
      let loweredBody := CoreStmt.seq cBody (unwindCore (filterAlways bodyCleanups))
      (.skip, (.onErr, loweredBody) :: localCleanups)

/-- Lower a top-level `SurfStmt` program into a defer-free `CoreStmt`. -/
def lowerProgram (s : SurfStmt) : CoreStmt :=
  let (cBody, localCleanups) := lowerStmt [] [] s
  .seq cBody (unwindCore (filterAlways localCleanups))

/-! ## 4. Observable Trace Semantics (`evalCore` & `evalSurf`) -/

/-- Big-step trace evaluator for defer-free `CoreStmt`. -/
def evalCore : CoreStmt → Outcome × List TraceEvent
  | .skip => (.normal, [])
  | .builtinPrint v => (.normal, [.evPrint v])
  | .builtinAssert cond =>
      if cond then (.normal, [.evAssert true])
      else (.panicked (-1), [.evAssert false, .evPanic (-1)])
  | .builtinPanic code => (.panicked code, [.evPanic code])
  | .call fnId => (.normal, [.evCall fnId])
  | .assign varId val => (.normal, [.evAssign varId val])
  | .sinkReinit varId val => (.normal, [.evDrop varId, .evSinkReinit varId val])
  | .seq s1 s2 =>
      let (out1, tr1) := evalCore s1
      match out1 with
      | .normal =>
          let (out2, tr2) := evalCore s2
          (out2, tr1 ++ tr2)
      | _ => (out1, tr1)
  | .ifThenElse cond tBranch fBranch =>
      if cond then evalCore tBranch else evalCore fBranch
  | .retOk v => (.retOk v, [])
  | .retErr e => (.retErr e, [])

/-- Replay a LIFO list of surface cleanup results sequentially. -/
def evalUnwindSurf : List (Outcome × List TraceEvent) → Outcome × List TraceEvent
  | [] => (.normal, [])
  | (out1, tr1) :: rest =>
      match out1 with
      | .normal =>
          let (out2, tr2) := evalUnwindSurf rest
          (out2, tr1 ++ tr2)
      | _ => (out1, tr1)

/-- Big-step trace evaluator for `SurfStmt`, maintaining LIFO cleanup stacks
for `defer` and `errdefer` in lexical scopes. -/
def evalSurf (outer localCleanups : List (CleanupKind × (Outcome × List TraceEvent))) :
    SurfStmt → Outcome × List TraceEvent × List (CleanupKind × (Outcome × List TraceEvent))
  | .skip => (.normal, [], localCleanups)
  | .builtinPrint v => (.normal, [.evPrint v], localCleanups)
  | .builtinAssert cond =>
      if cond then (.normal, [.evAssert true], localCleanups)
      else (.panicked (-1), [.evAssert false, .evPanic (-1)], localCleanups)
  | .builtinPanic code => (.panicked code, [.evPanic code], localCleanups)
  | .call fnId => (.normal, [.evCall fnId], localCleanups)
  | .assign varId val => (.normal, [.evAssign varId val], localCleanups)
  | .sinkReinit varId val => (.normal, [.evDrop varId, .evSinkReinit varId val], localCleanups)
  | .seq s1 s2 =>
      let (out1, tr1, local1) := evalSurf outer localCleanups s1
      match out1 with
      | .normal =>
          let (out2, tr2, local2) := evalSurf outer local1 s2
          (out2, tr1 ++ tr2, local2)
      | _ => (out1, tr1, local1)
  | .block body =>
      let (outB, trB, bodyCleanups) := evalSurf (localCleanups ++ outer) [] body
      match outB with
      | .normal =>
          let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
          (outU, trB ++ trU, localCleanups)
      | _ => (outB, trB, localCleanups)
  | .ifThenElse cond tBranch fBranch =>
      if cond then
        let (outB, trB, bodyCleanups) := evalSurf (localCleanups ++ outer) [] tBranch
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU, localCleanups)
        | _ => (outB, trB, localCleanups)
      else
        let (outB, trB, bodyCleanups) := evalSurf (localCleanups ++ outer) [] fBranch
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU, localCleanups)
        | _ => (outB, trB, localCleanups)
  | .retOk v =>
      let (outU, trU) := evalUnwindSurf (filterAlways (localCleanups ++ outer))
      match outU with
      | .normal => (.retOk v, trU, localCleanups)
      | _ => (outU, trU, localCleanups)
  | .retErr e =>
      let (outU, trU) := evalUnwindSurf (allCleanups (localCleanups ++ outer))
      match outU with
      | .normal => (.retErr e, trU, localCleanups)
      | _ => (outU, trU, localCleanups)
  | .defer body =>
      let (outB, trB, bodyCleanups) := evalSurf [] [] body
      let bodyRes :=
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU)
        | _ => (outB, trB)
      (.normal, [], (.always, bodyRes) :: localCleanups)
  | .errdefer body =>
      let (outB, trB, bodyCleanups) := evalSurf [] [] body
      let bodyRes :=
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU)
        | _ => (outB, trB)
      (.normal, [], (.onErr, bodyRes) :: localCleanups)

/-- Evaluate a top-level `SurfStmt` program, unwinding top-level `defer` cleanups on normal exit. -/
def evalSurfProgram (s : SurfStmt) : Outcome × List TraceEvent :=
  let (out, tr, localCleanups) := evalSurf [] [] s
  match out with
  | .normal =>
      let (outU, trU) := evalUnwindSurf (filterAlways localCleanups)
      (outU, tr ++ trU)
  | _ => (out, tr)

/-! ## 5. Machine-Checked Soundness & Semantic Preservation Theorems -/

/-- Every `CoreStmt` is structurally defer-free. -/
theorem core_stmt_is_defer_free (c : CoreStmt) : c.isDeferFree = true := by
  induction c with
  | seq _ _ ih1 ih2 => simp [CoreStmt.isDeferFree, ih1, ih2]
  | ifThenElse _ _ _ ih1 ih2 => simp [CoreStmt.isDeferFree, ih1, ih2]
  | _ => rfl

/-- Theorem 1 (Structural Defer-Freedom):
`lowerProgram` always produces a defer-free `CoreStmt`. -/
theorem lower_is_defer_free (s : SurfStmt) : (lowerProgram s).isDeferFree = true :=
  core_stmt_is_defer_free (lowerProgram s)

/-- Cleanup stack correspondence: every lowered Core cleanup evaluates to the exact
`(Outcome, List TraceEvent)` of the corresponding Surface cleanup. -/
def CleanupStackRel :
    List (CleanupKind × CoreStmt) →
    List (CleanupKind × (Outcome × List TraceEvent)) → Prop
  | [], [] => True
  | (kc, c) :: cs, (ks, r) :: rs => kc = ks ∧ evalCore c = r ∧ CleanupStackRel cs rs
  | _, _ => False

private theorem cleanupStackRel_append
    {c1 c2 : List (CleanupKind × CoreStmt)}
    {s1 s2 : List (CleanupKind × (Outcome × List TraceEvent))}
    (h1 : CleanupStackRel c1 s1) (h2 : CleanupStackRel c2 s2) :
    CleanupStackRel (c1 ++ c2) (s1 ++ s2) := by
  induction c1 generalizing s1 with
  | nil =>
      cases s1 with
      | nil => exact h2
      | cons _ _ => exact False.elim h1
  | cons p ps ih =>
      cases s1 with
      | nil => exact False.elim h1
      | cons q qs =>
          rcases h1 with ⟨hk, hev, hrest⟩
          exact ⟨hk, hev, ih hrest⟩

private theorem evalCore_unwind_filterAlways
    {cs : List (CleanupKind × CoreStmt)}
    {ss : List (CleanupKind × (Outcome × List TraceEvent))}
    (hrel : CleanupStackRel cs ss) :
    evalCore (unwindCore (filterAlways cs)) = evalUnwindSurf (filterAlways ss) := by
  induction cs generalizing ss with
  | nil =>
      cases ss with
      | nil => rfl
      | cons _ _ => exact False.elim hrel
  | cons p ps ih =>
      cases ss with
      | nil => exact False.elim hrel
      | cons q qs =>
          rcases p with ⟨kc, c⟩
          rcases q with ⟨ks, r⟩
          rcases hrel with ⟨hk, hev, hrest⟩
          subst hk
          cases kc with
          | always =>
              simp only [filterAlways, unwindCore, evalCore, evalUnwindSurf, hev]
              rcases r with ⟨out1, tr1⟩
              cases out1 with
              | normal =>
                  simp only [ih hrest]
              | retOk _ => rfl
              | retErr _ => rfl
              | panicked _ => rfl
          | onErr =>
              simp only [filterAlways]
              exact ih hrest

private theorem evalCore_unwind_allCleanups
    {cs : List (CleanupKind × CoreStmt)}
    {ss : List (CleanupKind × (Outcome × List TraceEvent))}
    (hrel : CleanupStackRel cs ss) :
    evalCore (unwindCore (allCleanups cs)) = evalUnwindSurf (allCleanups ss) := by
  induction cs generalizing ss with
  | nil =>
      cases ss with
      | nil => rfl
      | cons _ _ => exact False.elim hrel
  | cons p ps ih =>
      cases ss with
      | nil => exact False.elim hrel
      | cons q qs =>
          rcases p with ⟨kc, c⟩
          rcases q with ⟨ks, r⟩
          rcases hrel with ⟨hk, hev, hrest⟩
          simp only [allCleanups, unwindCore, evalCore, evalUnwindSurf, hev]
          rcases r with ⟨out1, tr1⟩
          cases out1 with
          | normal =>
              simp only [ih hrest]
          | retOk _ => rfl
          | retErr _ => rfl
          | panicked _ => rfl

/-- Generalized simulation invariant for `lowerStmt`:
under matching outer and local cleanup stacks, lowering preserves outcome and trace
exactly, and on normal exit preserves the updated local cleanup stack correspondence. -/
theorem lowerStmt_simulates (s : SurfStmt) :
    ∀ {outerC localC : List (CleanupKind × CoreStmt)}
      {outerS localS : List (CleanupKind × (Outcome × List TraceEvent))},
      CleanupStackRel outerC outerS →
      CleanupStackRel localC localS →
      let (c, localC') := lowerStmt outerC localC s
      let (out, tr, localS') := evalSurf outerS localS s
      evalCore c = (out, tr) ∧
      (out = .normal → CleanupStackRel localC' localS') := by
  induction s with
  | skip =>
      intro outerC localC outerS localS _ hLocal
      exact ⟨rfl, fun _ => hLocal⟩
  | builtinPrint v =>
      intro outerC localC outerS localS _ hLocal
      exact ⟨rfl, fun _ => hLocal⟩
  | builtinAssert cond =>
      intro outerC localC outerS localS _ hLocal
      cases cond <;> simp [lowerStmt, evalSurf, evalCore, hLocal]
  | builtinPanic code =>
      intro outerC localC outerS localS _ hLocal
      simp [lowerStmt, evalSurf, evalCore]
  | call fnId =>
      intro outerC localC outerS localS _ hLocal
      exact ⟨rfl, fun _ => hLocal⟩
  | assign varId val =>
      intro outerC localC outerS localS _ hLocal
      exact ⟨rfl, fun _ => hLocal⟩
  | sinkReinit varId val =>
      intro outerC localC outerS localS _ hLocal
      exact ⟨rfl, fun _ => hLocal⟩
  | seq s1 s2 ih1 ih2 =>
      intro outerC localC outerS localS hOuter hLocal
      have h1 := ih1 hOuter hLocal
      simp only [lowerStmt, evalSurf] at h1 ⊢
      rcases h1 with ⟨hev1, hnorm1⟩
      cases hOut1 : (evalSurf outerS localS s1).1 with
      | normal =>
          have hLocal1 : CleanupStackRel (lowerStmt outerC localC s1).2 (evalSurf outerS localS s1).2.2 :=
            hnorm1 hOut1
          have h2 := ih2 hOuter hLocal1
          rcases h2 with ⟨hev2, hnorm2⟩
          simp only [evalCore, hev1, hOut1, hev2]
          exact ⟨trivial, hnorm2⟩
      | retOk v =>
          simp only [evalCore, hev1, hOut1]
          exact ⟨trivial, fun h => nomatch h⟩
      | retErr e =>
          simp only [evalCore, hev1, hOut1]
          exact ⟨trivial, fun h => nomatch h⟩
      | panicked code =>
          simp only [evalCore, hev1, hOut1]
          exact ⟨trivial, fun h => nomatch h⟩
  | block body ih =>
      intro outerC localC outerS localS hOuter hLocal
      have hOuter' : CleanupStackRel (localC ++ outerC) (localS ++ outerS) :=
        cleanupStackRel_append hLocal hOuter
      have hB := ih hOuter' (by trivial : CleanupStackRel [] [])
      simp only [lowerStmt, evalSurf] at hB ⊢
      rcases hB with ⟨hevB, hnormB⟩
      cases hOutB : (evalSurf (localS ++ outerS) [] body).1 with
      | normal =>
          have hBodyCleanups := hnormB hOutB
          have hUnw := evalCore_unwind_filterAlways hBodyCleanups
          simp only [evalCore, hevB, hOutB, hUnw]
          exact ⟨trivial, fun _ => hLocal⟩
      | retOk v =>
          simp only [evalCore, hevB, hOutB]
          exact ⟨trivial, fun h => nomatch h⟩
      | retErr e =>
          simp only [evalCore, hevB, hOutB]
          exact ⟨trivial, fun h => nomatch h⟩
      | panicked code =>
          simp only [evalCore, hevB, hOutB]
          exact ⟨trivial, fun h => nomatch h⟩
  | ifThenElse cond tBranch fBranch iht ihf =>
      intro outerC localC outerS localS hOuter hLocal
      have hOuter' : CleanupStackRel (localC ++ outerC) (localS ++ outerS) :=
        cleanupStackRel_append hLocal hOuter
      cases cond with
      | true =>
          have hB := iht hOuter' (by trivial : CleanupStackRel [] [])
          simp only [lowerStmt, evalSurf] at hB ⊢
          rcases hB with ⟨hevB, hnormB⟩
          cases hOutB : (evalSurf (localS ++ outerS) [] tBranch).1 with
          | normal =>
              have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
              simp only [evalCore, hevB, hOutB, hUnw]
              exact ⟨rfl, fun _ => hLocal⟩
          | retOk v =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
          | retErr e =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
          | panicked code =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
      | false =>
          have hB := ihf hOuter' (by trivial : CleanupStackRel [] [])
          simp only [lowerStmt, evalSurf] at hB ⊢
          rcases hB with ⟨hevB, hnormB⟩
          cases hOutB : (evalSurf (localS ++ outerS) [] fBranch).1 with
          | normal =>
              have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
              simp only [evalCore, hevB, hOutB, hUnw]
              exact ⟨rfl, fun _ => hLocal⟩
          | retOk v =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
          | retErr e =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
          | panicked code =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
  | retOk v =>
      intro outerC localC outerS localS hOuter hLocal
      have hAll := cleanupStackRel_append hLocal hOuter
      have hUnw := evalCore_unwind_filterAlways hAll
      simp only [lowerStmt, evalSurf, evalCore, hUnw]
      cases hOutU : (evalUnwindSurf (filterAlways (localS ++ outerS))).1 with
      | normal =>
          simp only [List.append_nil]
          exact ⟨trivial, fun h => nomatch h⟩
      | retOk _ => exact ⟨rfl, fun h => nomatch h⟩
      | retErr _ => exact ⟨rfl, fun h => nomatch h⟩
      | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
  | retErr e =>
      intro outerC localC outerS localS hOuter hLocal
      have hAll := cleanupStackRel_append hLocal hOuter
      have hUnw := evalCore_unwind_allCleanups hAll
      simp only [lowerStmt, evalSurf, evalCore, hUnw]
      cases hOutU : (evalUnwindSurf (allCleanups (localS ++ outerS))).1 with
      | normal =>
          simp only [List.append_nil]
          exact ⟨trivial, fun h => nomatch h⟩
      | retOk _ => exact ⟨rfl, fun h => nomatch h⟩
      | retErr _ => exact ⟨rfl, fun h => nomatch h⟩
      | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
  | defer body ih =>
      intro outerC localC outerS localS _ hLocal
      have hB := ih (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
      rcases hB with ⟨hevB, hnormB⟩
      simp only [lowerStmt, evalSurf, evalCore]
      refine ⟨trivial, fun _ => ?_⟩
      refine ⟨rfl, ?_, hLocal⟩
      cases hOutB : (evalSurf [] [] body).1 with
      | normal =>
          have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
          simp only [evalCore, hevB, hOutB, hUnw]
      | retOk v =>
          simp only [evalCore, hevB, hOutB]
      | retErr e =>
          simp only [evalCore, hevB, hOutB]
      | panicked code =>
          simp only [evalCore, hevB, hOutB]
  | errdefer body ih =>
      intro outerC localC outerS localS _ hLocal
      have hB := ih (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
      rcases hB with ⟨hevB, hnormB⟩
      simp only [lowerStmt, evalSurf, evalCore]
      refine ⟨trivial, fun _ => ?_⟩
      refine ⟨rfl, ?_, hLocal⟩
      cases hOutB : (evalSurf [] [] body).1 with
      | normal =>
          have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
          simp only [evalCore, hevB, hOutB, hUnw]
      | retOk v =>
          simp only [evalCore, hevB, hOutB]
      | retErr e =>
          simp only [evalCore, hevB, hOutB]
      | panicked code =>
          simp only [evalCore, hevB, hOutB]

/-- Theorem 2 (Full Semantic Preservation):
For every Surface IR program `s : SurfStmt`, evaluating the lowered defer-free Core IR
`lowerProgram s` produces the exact same `(Outcome, List TraceEvent)` as `evalSurfProgram s`. -/
theorem lower_defer_preserves_semantics (s : SurfStmt) :
    evalCore (lowerProgram s) = evalSurfProgram s := by
  have h := lowerStmt_simulates s (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
  rcases h with ⟨hev, hnorm⟩
  simp only [lowerProgram, evalSurfProgram]
  cases hOut : (evalSurf [] [] s).1 with
  | normal =>
      have hUnw := evalCore_unwind_filterAlways (hnorm hOut)
      simp only [evalCore, hev, hOut, hUnw]
  | retOk v =>
      simp only [evalCore, hev, hOut]
  | retErr e =>
      simp only [evalCore, hev, hOut]
  | panicked code =>
      simp only [evalCore, hev, hOut]

/-- Theorem 3 (`@print` Preservation under `defer`):
Lowering `defer @print(v); @print(u); return ok r` preserves both `@print` events
in exact LIFO order `[evPrint u, evPrint v]`. -/
theorem lower_preserves_builtin_print (v u r : Int) :
    evalCore (lowerProgram (.seq (.defer (.builtinPrint v)) (.seq (.builtinPrint u) (.retOk r)))) =
      (.retOk r, [.evPrint u, .evPrint v]) := by
  rfl

/-- Theorem 4 (`inout` `sinkReinit` Preservation under Lowering):
Lowering preserves the drop-and-reinitialize trace `[evDrop varId, evSinkReinit varId val]`
even when combined with `defer`. -/
theorem lower_preserves_sink_reinit (varId : Nat) (val dVal r : Int) :
    evalCore (lowerProgram (.seq (.defer (.builtinPrint dVal)) (.seq (.sinkReinit varId val) (.retOk r)))) =
      (.retOk r, [.evDrop varId, .evSinkReinit varId val, .evPrint dVal]) := by
  rfl

/-- Theorem 5 (Parametric Nested LIFO Unwinding on `retErr`):
Nested `defer` and `errdefer` across nested lexical blocks unwind in exact LIFO order
on `retErr`. -/
theorem lifo_nested_defer_errdefer_retErr (a b c d e : Int) :
    let prog : SurfStmt :=
      .block (
        .seq (.defer (.builtinPrint a)) (
          .seq (.errdefer (.builtinPrint b)) (
            .block (
              .seq (.defer (.builtinPrint c)) (
                .seq (.errdefer (.builtinPrint d)) (
                  .retErr e))))))
    evalCore (lowerProgram prog) = (.retErr e, [.evPrint d, .evPrint c, .evPrint b, .evPrint a]) ∧
    evalSurfProgram prog = (.retErr e, [.evPrint d, .evPrint c, .evPrint b, .evPrint a]) := by
  exact ⟨rfl, rfl⟩

/-- Theorem 6 (Parametric Nested LIFO Unwinding on `retOk`):
Nested `defer` unwinds in exact LIFO order on `retOk` while all `errdefer` entries are skipped. -/
theorem lifo_nested_defer_errdefer_retOk (a b c d v : Int) :
    let prog : SurfStmt :=
      .block (
        .seq (.defer (.builtinPrint a)) (
          .seq (.errdefer (.builtinPrint b)) (
            .block (
              .seq (.defer (.builtinPrint c)) (
                .seq (.errdefer (.builtinPrint d)) (
                  .retOk v))))))
    evalCore (lowerProgram prog) = (.retOk v, [.evPrint c, .evPrint a]) ∧
    evalSurfProgram prog = (.retOk v, [.evPrint c, .evPrint a]) := by
  exact ⟨rfl, rfl⟩

/-! ## 6. Concrete Regression Theorems & Buggy-Lowering Counterexample Witness -/

/-- Regression 1: `defer @print(42); @print(1); return 0` lowers to trace
`[evPrint 1, evPrint 42]` (and NOT `[evPrint 1]`). -/
theorem regression_defer_inline_builtin_print :
    let prog : SurfStmt := .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    evalCore (lowerProgram prog) = (.retOk 0, [.evPrint 1, .evPrint 42]) ∧
    (evalCore (lowerProgram prog)).2 ≠ [.evPrint 1] := by
  decide

/-- Regression 2: `defer { @print(42); }; @print(1); return 0` lowers to the exact same
outcome and trace `[evPrint 1, evPrint 42]` as inline `defer @print(42)`. -/
theorem regression_defer_block_matches_inline_builtin_print :
    let inlineProg : SurfStmt :=
      .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    let blockProg : SurfStmt :=
      .seq (.defer (.block (.builtinPrint 42))) (.seq (.builtinPrint 1) (.retOk 0))
    evalCore (lowerProgram blockProg) = (.retOk 0, [.evPrint 1, .evPrint 42]) ∧
    evalCore (lowerProgram blockProg) = evalCore (lowerProgram inlineProg) := by
  decide

/-- Regression 3: `errdefer @print(99); return err 7` produces `[evPrint 99]`,
whereas `errdefer @print(99); return ok 0` produces `[]`. -/
theorem regression_errdefer_only_on_err :
    let errProg : SurfStmt := .seq (.errdefer (.builtinPrint 99)) (.retErr 7)
    let okProg : SurfStmt := .seq (.errdefer (.builtinPrint 99)) (.retOk 0)
    evalCore (lowerProgram errProg) = (.retErr 7, [.evPrint 99]) ∧
    evalCore (lowerProgram okProg) = (.retOk 0, []) := by
  decide

/-- Model of the historical raw-token inline lowering bug that silently drops
`@builtin` (`builtinPrint`) inside a non-block `defer`. -/
def buggyLowerDeferBody : SurfStmt → CoreStmt
  | .builtinPrint _ => .skip
  | s => lowerProgram s

/-- Counterexample Witness: a lowering pass that drops `@builtin` inside `defer`
violates semantic preservation on `defer @print(42); @print(1); return 0`. -/
theorem buggy_drop_builtin_defer_unsound_witness :
    let prog : SurfStmt := .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    let buggyCore : CoreStmt :=
      .seq (.builtinPrint 1) (.seq (buggyLowerDeferBody (.builtinPrint 42)) (.retOk 0))
    evalCore buggyCore = (.retOk 0, [.evPrint 1]) ∧
    evalCore buggyCore ≠ evalSurfProgram prog := by
  decide

end FermixFormal.VerifiedLowering
