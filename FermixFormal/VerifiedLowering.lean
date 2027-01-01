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


/-! ## 7. Innermost-Loop `defer` Unwinding on `break` and `continue` (`fermix#112`) -/

/-- Control-flow outcome of evaluating a single loop-iteration body. -/
inductive LoopOutcome where
  | normal
  | cont
  | brk
  deriving Repr, DecidableEq

/-- Closed inductive Surface IR for an innermost loop body with loop-local `defer`,
lexical `block`/`ifThenElse`, `continue`, and `break`. -/
inductive LoopSurfStmt where
  | skip
  | builtinPrint (val : Int)
  | call (fnId : Nat)
  | seq (s1 s2 : LoopSurfStmt)
  | block (body : LoopSurfStmt)
  | ifThenElse (cond : Bool) (tBranch fBranch : LoopSurfStmt)
  | defer (body : LoopSurfStmt)
  | cont
  | brk
  deriving Repr, DecidableEq

/-- Closed inductive defer-free Core IR for a lowered loop iteration body. -/
inductive LoopCoreStmt where
  | skip
  | builtinPrint (val : Int)
  | call (fnId : Nat)
  | seq (s1 s2 : LoopCoreStmt)
  | ifThenElse (cond : Bool) (tBranch fBranch : LoopCoreStmt)
  | cont
  | brk
  deriving Repr, DecidableEq

/-- Materialize a LIFO list of lowered loop-local `defer` actions into sequential Core IR. -/
def unwindLoopCore : List LoopCoreStmt → LoopCoreStmt
  | [] => .skip
  | c :: cs => .seq c (unwindLoopCore cs)

/-- Total reference lowering for an innermost loop body: unwinds `localCleanups` in LIFO order
at normal scope exit and unwinds all enclosing loop-local cleanups (`localCleanups ++ outer`)
in LIFO order immediately before every `continue` and `break`. -/
def lowerLoopStmt (outer localCleanups : List LoopCoreStmt) :
    LoopSurfStmt → LoopCoreStmt × List LoopCoreStmt
  | .skip => (.skip, localCleanups)
  | .builtinPrint v => (.builtinPrint v, localCleanups)
  | .call fnId => (.call fnId, localCleanups)
  | .seq s1 s2 =>
      let (c1, local1) := lowerLoopStmt outer localCleanups s1
      let (c2, local2) := lowerLoopStmt outer local1 s2
      (.seq c1 c2, local2)
  | .block body =>
      let (cBody, bodyCleanups) := lowerLoopStmt (localCleanups ++ outer) [] body
      (.seq cBody (unwindLoopCore bodyCleanups), localCleanups)
  | .ifThenElse cond tBranch fBranch =>
      let (cThen, tCleanups) := lowerLoopStmt (localCleanups ++ outer) [] tBranch
      let (cElse, fCleanups) := lowerLoopStmt (localCleanups ++ outer) [] fBranch
      (.ifThenElse cond
        (.seq cThen (unwindLoopCore tCleanups))
        (.seq cElse (unwindLoopCore fCleanups)),
       localCleanups)
  | .defer body =>
      let (cBody, bodyCleanups) := lowerLoopStmt [] [] body
      let loweredBody := LoopCoreStmt.seq cBody (unwindLoopCore bodyCleanups)
      (.skip, loweredBody :: localCleanups)
  | .cont =>
      (.seq (unwindLoopCore (localCleanups ++ outer)) .cont, localCleanups)
  | .brk =>
      (.seq (unwindLoopCore (localCleanups ++ outer)) .brk, localCleanups)

/-- Lower a single loop iteration body and append LIFO unwinding for normal iteration end. -/
def lowerLoopIter (s : LoopSurfStmt) : LoopCoreStmt :=
  let (cBody, localCleanups) := lowerLoopStmt [] [] s
  .seq cBody (unwindLoopCore localCleanups)

/-- Big-step observable trace evaluator for lowered `LoopCoreStmt`. -/
def evalLoopCore : LoopCoreStmt → LoopOutcome × List TraceEvent
  | .skip => (.normal, [])
  | .builtinPrint v => (.normal, [.evPrint v])
  | .call fnId => (.normal, [.evCall fnId])
  | .seq s1 s2 =>
      let (out1, tr1) := evalLoopCore s1
      match out1 with
      | .normal =>
          let (out2, tr2) := evalLoopCore s2
          (out2, tr1 ++ tr2)
      | _ => (out1, tr1)
  | .ifThenElse cond tBranch fBranch =>
      if cond then evalLoopCore tBranch else evalLoopCore fBranch
  | .cont => (.cont, [])
  | .brk => (.brk, [])

/-- Replay a LIFO list of surface loop-defer results sequentially. -/
def evalUnwindLoopSurf : List (LoopOutcome × List TraceEvent) → LoopOutcome × List TraceEvent
  | [] => (.normal, [])
  | (out1, tr1) :: rest =>
      match out1 with
      | .normal =>
          let (out2, tr2) := evalUnwindLoopSurf rest
          (out2, tr1 ++ tr2)
      | _ => (out1, tr1)

/-- Big-step surface trace evaluator for `LoopSurfStmt`, unwinding loop-local `defer` stacks
in LIFO order on normal scope exit, `continue`, and `break`. -/
def evalLoopSurf (outer localCleanups : List (LoopOutcome × List TraceEvent)) :
    LoopSurfStmt → LoopOutcome × List TraceEvent × List (LoopOutcome × List TraceEvent)
  | .skip => (.normal, [], localCleanups)
  | .builtinPrint v => (.normal, [.evPrint v], localCleanups)
  | .call fnId => (.normal, [.evCall fnId], localCleanups)
  | .seq s1 s2 =>
      let (out1, tr1, local1) := evalLoopSurf outer localCleanups s1
      match out1 with
      | .normal =>
          let (out2, tr2, local2) := evalLoopSurf outer local1 s2
          (out2, tr1 ++ tr2, local2)
      | _ => (out1, tr1, local1)
  | .block body =>
      let (outB, trB, bodyCleanups) := evalLoopSurf (localCleanups ++ outer) [] body
      match outB with
      | .normal =>
          let (outU, trU) := evalUnwindLoopSurf bodyCleanups
          (outU, trB ++ trU, localCleanups)
      | _ => (outB, trB, localCleanups)
  | .ifThenElse cond tBranch fBranch =>
      if cond then
        let (outB, trB, bodyCleanups) := evalLoopSurf (localCleanups ++ outer) [] tBranch
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindLoopSurf bodyCleanups
            (outU, trB ++ trU, localCleanups)
        | _ => (outB, trB, localCleanups)
      else
        let (outB, trB, bodyCleanups) := evalLoopSurf (localCleanups ++ outer) [] fBranch
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindLoopSurf bodyCleanups
            (outU, trB ++ trU, localCleanups)
        | _ => (outB, trB, localCleanups)
  | .defer body =>
      let (outB, trB, bodyCleanups) := evalLoopSurf [] [] body
      let deferredRes :=
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindLoopSurf bodyCleanups
            (outU, trB ++ trU)
        | _ => (outB, trB)
      (.normal, [], deferredRes :: localCleanups)
  | .cont =>
      let (outU, trU) := evalUnwindLoopSurf (localCleanups ++ outer)
      match outU with
      | .normal => (.cont, trU, localCleanups)
      | _ => (outU, trU, localCleanups)
  | .brk =>
      let (outU, trU) := evalUnwindLoopSurf (localCleanups ++ outer)
      match outU with
      | .normal => (.brk, trU, localCleanups)
      | _ => (outU, trU, localCleanups)

/-- Evaluate a single loop iteration body under surface semantics. -/
def evalLoopIterSurf (s : LoopSurfStmt) : LoopOutcome × List TraceEvent :=
  let (outB, trB, localCleanups) := evalLoopSurf [] [] s
  match outB with
  | .normal =>
      let (outU, trU) := evalUnwindLoopSurf localCleanups
      (outU, trB ++ trU)
  | _ => (outB, trB)

/-- Evaluate a bounded multi-iteration loop (sequence of lowered iteration bodies):
`.normal` and `.cont` proceed to the next iteration; `.brk` stops the loop. -/
def evalLoopCoreSeq : List LoopCoreStmt → List TraceEvent
  | [] => []
  | c :: rest =>
      let (out, tr) := evalLoopCore c
      match out with
      | .normal | .cont => tr ++ evalLoopCoreSeq rest
      | .brk => tr

/-- Evaluate a bounded multi-iteration loop under surface semantics. -/
def evalLoopSurfSeq : List LoopSurfStmt → List TraceEvent
  | [] => []
  | s :: rest =>
      let (out, tr) := evalLoopIterSurf s
      match out with
      | .normal | .cont => tr ++ evalLoopSurfSeq rest
      | .brk => tr

/-- Helper: `unwindLoopCore` evaluates identically to `evalUnwindLoopSurf` on evaluated stacks. -/
theorem evalLoopCore_unwindLoopCore (cs : List LoopCoreStmt) :
    evalLoopCore (unwindLoopCore cs) = evalUnwindLoopSurf (cs.map evalLoopCore) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [unwindLoopCore, evalLoopCore, List.map, evalUnwindLoopSurf]
      cases hC : evalLoopCore c with
      | mk out1 tr1 =>
          cases out1 with
          | normal =>
              simp only [ih]
          | cont | brk =>
              rfl

/-- Structural simulation lemma for `lowerLoopStmt` across normal exit, `continue`, and `break`. -/
theorem lowerLoopStmt_simulates (s : LoopSurfStmt) :
    ∀ (outer localCleanups : List LoopCoreStmt),
      let (c, localC) := lowerLoopStmt outer localCleanups s
      let (outS, trS, localS) :=
        evalLoopSurf (outer.map evalLoopCore) (localCleanups.map evalLoopCore) s
      evalLoopCore c = (outS, trS) ∧
      (outS = .normal → localC.map evalLoopCore = localS) := by
  induction s with
  | skip =>
      intro outer localCleanups
      exact ⟨rfl, fun _ => rfl⟩
  | builtinPrint v =>
      intro outer localCleanups
      exact ⟨rfl, fun _ => rfl⟩
  | call fnId =>
      intro outer localCleanups
      exact ⟨rfl, fun _ => rfl⟩
  | seq s1 s2 ih1 ih2 =>
      intro outer localCleanups
      simp only [lowerLoopStmt, evalLoopSurf, evalLoopCore]
      have h1 := ih1 outer localCleanups
      rcases h1 with ⟨hEval1, hLoc1⟩
      rw [hEval1]
      cases hS1 : evalLoopSurf (outer.map evalLoopCore) (localCleanups.map evalLoopCore) s1 with
      | mk out1 rest1 =>
          rcases rest1 with ⟨tr1, localS1⟩
          cases out1 with
          | normal =>
              have hLoc1' : (lowerLoopStmt outer localCleanups s1).2.map evalLoopCore = localS1 := by
                simpa [hS1] using hLoc1 (by rw [hS1])
              have h2 := ih2 outer (lowerLoopStmt outer localCleanups s1).2
              rw [hLoc1'] at h2
              rcases h2 with ⟨hEval2, hLoc2⟩
              simp only [hEval2]
              exact ⟨trivial, hLoc2⟩
          | cont | brk =>
              exact ⟨rfl, fun h => nomatch h⟩
  | block body ih =>
      intro outer localCleanups
      simp only [lowerLoopStmt, evalLoopSurf, evalLoopCore]
      have hB := ih (localCleanups ++ outer) []
      simp only [List.map_append, List.map_nil] at hB
      rcases hB with ⟨hEvalB, hLocB⟩
      rw [hEvalB]
      cases hSB : evalLoopSurf (localCleanups.map evalLoopCore ++ outer.map evalLoopCore) [] body with
      | mk outB restB =>
          rcases restB with ⟨trB, bodyCleanups⟩
          cases outB with
          | normal =>
              have hLocB' : (lowerLoopStmt (localCleanups ++ outer) [] body).2.map evalLoopCore =
                  bodyCleanups := by
                simpa [hSB] using hLocB (by rw [hSB])
              rw [evalLoopCore_unwindLoopCore, hLocB']
              exact ⟨rfl, fun _ => rfl⟩
          | cont | brk =>
              exact ⟨rfl, fun h => nomatch h⟩
  | ifThenElse cond tBranch fBranch ihT ihF =>
      intro outer localCleanups
      cases cond
      · simp only [lowerLoopStmt, evalLoopSurf, evalLoopCore, Bool.false_eq_true, ↓reduceIte]
        have hF := ihF (localCleanups ++ outer) []
        simp only [List.map_append, List.map_nil] at hF
        rcases hF with ⟨hEvalF, hLocF⟩
        rw [hEvalF]
        cases hSF : evalLoopSurf (localCleanups.map evalLoopCore ++ outer.map evalLoopCore) [] fBranch with
        | mk outF restF =>
            rcases restF with ⟨trF, bodyCleanups⟩
            cases outF with
            | normal =>
                have hLocF' : (lowerLoopStmt (localCleanups ++ outer) [] fBranch).2.map evalLoopCore =
                    bodyCleanups := by
                  simpa [hSF] using hLocF (by rw [hSF])
                rw [evalLoopCore_unwindLoopCore, hLocF']
                exact ⟨rfl, fun _ => rfl⟩
            | cont | brk =>
                exact ⟨rfl, fun h => nomatch h⟩
      · simp only [lowerLoopStmt, evalLoopSurf, evalLoopCore, ↓reduceIte]
        have hT := ihT (localCleanups ++ outer) []
        simp only [List.map_append, List.map_nil] at hT
        rcases hT with ⟨hEvalT, hLocT⟩
        rw [hEvalT]
        cases hST : evalLoopSurf (localCleanups.map evalLoopCore ++ outer.map evalLoopCore) [] tBranch with
        | mk outT restT =>
            rcases restT with ⟨trT, bodyCleanups⟩
            cases outT with
            | normal =>
                have hLocT' : (lowerLoopStmt (localCleanups ++ outer) [] tBranch).2.map evalLoopCore =
                    bodyCleanups := by
                  simpa [hST] using hLocT (by rw [hST])
                rw [evalLoopCore_unwindLoopCore, hLocT']
                exact ⟨rfl, fun _ => rfl⟩
            | cont | brk =>
                exact ⟨rfl, fun h => nomatch h⟩
  | defer body ih =>
      intro outer localCleanups
      simp only [lowerLoopStmt, evalLoopSurf, evalLoopCore, List.map]
      refine ⟨trivial, fun _ => ?_⟩
      congr 1
      have hB := ih [] []
      simp only [List.map_nil] at hB
      rcases hB with ⟨hEvalB, hLocB⟩
      rw [hEvalB]
      cases hSB : evalLoopSurf [] [] body with
      | mk outB restB =>
          rcases restB with ⟨trB, bodyCleanups⟩
          cases outB with
          | normal =>
              have hLocB' : (lowerLoopStmt [] [] body).2.map evalLoopCore = bodyCleanups := by
                simpa [hSB] using hLocB (by rw [hSB])
              rw [evalLoopCore_unwindLoopCore, hLocB']
          | cont | brk =>
              rfl
  | cont =>
      intro outer localCleanups
      simp only [lowerLoopStmt, evalLoopSurf, evalLoopCore]
      rw [evalLoopCore_unwindLoopCore, List.map_append]
      cases hU : evalUnwindLoopSurf (localCleanups.map evalLoopCore ++ outer.map evalLoopCore) with
      | mk outU trU =>
          cases outU with
          | normal => exact ⟨by simp [List.append_nil], fun h => nomatch h⟩
          | cont | brk => exact ⟨rfl, fun h => nomatch h⟩
  | brk =>
      intro outer localCleanups
      simp only [lowerLoopStmt, evalLoopSurf, evalLoopCore]
      rw [evalLoopCore_unwindLoopCore, List.map_append]
      cases hU : evalUnwindLoopSurf (localCleanups.map evalLoopCore ++ outer.map evalLoopCore) with
      | mk outU trU =>
          cases outU with
          | normal => exact ⟨by simp [List.append_nil], fun h => nomatch h⟩
          | cont | brk => exact ⟨rfl, fun h => nomatch h⟩

/-- Theorem 7 (Innermost-Loop Iteration `defer` Unwinding Soundness):
Lowering any loop iteration body `s : LoopSurfStmt` preserves exact outcome and observable
trace across normal iteration end, `continue`, and `break` (including LIFO unwinding of all
enclosing loop-local `defer` actions). -/
theorem lowerLoopIter_preserves_semantics (s : LoopSurfStmt) :
    evalLoopCore (lowerLoopIter s) = evalLoopIterSurf s := by
  simp only [lowerLoopIter, evalLoopIterSurf, evalLoopCore]
  have h := lowerLoopStmt_simulates s [] []
  simp only [List.map_nil] at h
  rcases h with ⟨hEval, hLoc⟩
  rw [hEval]
  cases hS : evalLoopSurf [] [] s with
  | mk outB restB =>
      rcases restB with ⟨trB, localCleanups⟩
      cases outB with
      | normal =>
          have hLoc' : (lowerLoopStmt [] [] s).2.map evalLoopCore = localCleanups := by
            simpa [hS] using hLoc (by rw [hS])
          rw [evalLoopCore_unwindLoopCore, hLoc']
      | cont | brk =>
          rfl

/-- Theorem 8 (Multi-Iteration Loop `defer` Trace Equivalence):
Lowering every iteration body in a bounded loop sequence preserves the exact observable trace
across normal iterations, `continue` iterations, and terminating `break` iterations. -/
theorem lowerLoop_preserves_trace (iters : List LoopSurfStmt) :
    evalLoopCoreSeq (iters.map lowerLoopIter) = evalLoopSurfSeq iters := by
  induction iters with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map, evalLoopCoreSeq, evalLoopSurfSeq, lowerLoopIter_preserves_semantics]
      cases evalLoopIterSurf s with
      | mk out tr =>
          cases out with
          | normal | cont => simp [ih]
          | brk => rfl

/-- Parametric LIFO unwinding theorem on `continue` and `break`:
In a 3-iteration loop where iteration 1 registers `defer @print(a); defer @print(b); continue`,
iteration 2 registers `defer @print(c); defer @print(d); break`, and iteration 3 is unreachable,
both lowered Core IR and Surface IR produce exact LIFO trace `[b, a, d, c]`. -/
theorem loop_defer_lifo_on_continue_and_break (a b c d : Int) :
    let iter1 : LoopSurfStmt :=
      .seq (.defer (.builtinPrint a)) (.seq (.defer (.builtinPrint b)) .cont)
    let iter2 : LoopSurfStmt :=
      .seq (.defer (.builtinPrint c)) (.seq (.defer (.builtinPrint d)) .brk)
    let iter3 : LoopSurfStmt := .builtinPrint 999
    let iters : List LoopSurfStmt := [iter1, iter2, iter3]
    evalLoopCoreSeq (iters.map lowerLoopIter) = [.evPrint b, .evPrint a, .evPrint d, .evPrint c] ∧
    evalLoopSurfSeq iters = [.evPrint b, .evPrint a, .evPrint d, .evPrint c] := by
  exact ⟨rfl, rfl⟩

/-- Model of the historical Stage-1 bug (`fermix#112`) that emits raw `continue`/`break`
without unwinding innermost-loop `defer` actions. -/
def buggyLowerLoopStmtNoExitUnwind (outer localCleanups : List LoopCoreStmt) :
    LoopSurfStmt → LoopCoreStmt × List LoopCoreStmt
  | .skip => (.skip, localCleanups)
  | .builtinPrint v => (.builtinPrint v, localCleanups)
  | .call fnId => (.call fnId, localCleanups)
  | .seq s1 s2 =>
      let (c1, local1) := buggyLowerLoopStmtNoExitUnwind outer localCleanups s1
      let (c2, local2) := buggyLowerLoopStmtNoExitUnwind outer local1 s2
      (.seq c1 c2, local2)
  | .block body =>
      let (cBody, bodyCleanups) := buggyLowerLoopStmtNoExitUnwind (localCleanups ++ outer) [] body
      (.seq cBody (unwindLoopCore bodyCleanups), localCleanups)
  | .ifThenElse cond tBranch fBranch =>
      let (cThen, tCleanups) := buggyLowerLoopStmtNoExitUnwind (localCleanups ++ outer) [] tBranch
      let (cElse, fCleanups) := buggyLowerLoopStmtNoExitUnwind (localCleanups ++ outer) [] fBranch
      (.ifThenElse cond
        (.seq cThen (unwindLoopCore tCleanups))
        (.seq cElse (unwindLoopCore fCleanups)),
       localCleanups)
  | .defer body =>
      let (cBody, bodyCleanups) := buggyLowerLoopStmtNoExitUnwind [] [] body
      let loweredBody := LoopCoreStmt.seq cBody (unwindLoopCore bodyCleanups)
      (.skip, loweredBody :: localCleanups)
  | .cont => (.cont, localCleanups)
  | .brk => (.brk, localCleanups)

/-- Buggy loop-iteration lowering that omits loop-local `defer` unwinding on `continue`/`break`. -/
def buggyLowerLoopIterNoExitUnwind (s : LoopSurfStmt) : LoopCoreStmt :=
  let (cBody, localCleanups) := buggyLowerLoopStmtNoExitUnwind [] [] s
  .seq cBody (unwindLoopCore localCleanups)

/-- Counterexample Witness (`fermix#112`): skipping innermost-loop `defer` unwinding on `continue`
or `break` drops the deferred cleanup events and breaks trace equivalence. -/
theorem buggy_skip_loop_defer_on_continue_break_unsound_witness :
    let contIter : LoopSurfStmt := .seq (.defer (.builtinPrint 10)) .cont
    let brkIter : LoopSurfStmt := .seq (.defer (.builtinPrint 20)) .brk
    evalLoopCore (buggyLowerLoopIterNoExitUnwind contIter) = (.cont, []) ∧
    evalLoopIterSurf contIter = (.cont, [.evPrint 10]) ∧
    evalLoopCore (buggyLowerLoopIterNoExitUnwind contIter) ≠ evalLoopIterSurf contIter ∧
    evalLoopCore (buggyLowerLoopIterNoExitUnwind brkIter) = (.brk, []) ∧
    evalLoopIterSurf brkIter = (.brk, [.evPrint 20]) ∧
    evalLoopCore (buggyLowerLoopIterNoExitUnwind brkIter) ≠ evalLoopIterSurf brkIter := by
  decide


/-! ## 8. Try-Unwrap (`?`) Semantics in `return expr?;` and `@assert(expr?);` (Wave 14) -/

/-- Fallible `T ! E` value: `.ok payload` carries the inner `T` value, while `.err errCode`
carries the `E` error code. -/
inductive FallibleVal (T : Type) where
  | ok (payload : T)
  | err (errCode : Int)
  deriving Repr, DecidableEq

/-- Explicit outcome of evaluating the `?` try-unwrap operator on a `FallibleVal T`,
distinguishing an unwrapped `T` payload from error propagation or a buggy leaked wrapper. -/
inductive TryUnwrapResult (T : Type) where
  | payload (val : T)
  | propagateErr (errCode : Int)
  | leakedResult (raw : FallibleVal T)
  deriving Repr, DecidableEq

/-- Reference `?` unwrap operator: extracts the inner `T` payload on `.ok` and signals
error propagation on `.err`, never leaking an un-unwrapped `FallibleVal` wrapper. -/
def evalTryUnwrap {T : Type} : FallibleVal T → TryUnwrapResult T
  | .ok v => .payload v
  | .err e => .propagateErr e

/-- Theorem (`try_unwrap_no_leaked_result_wrapper`): for every `r : FallibleVal T`,
`evalTryUnwrap` yields the inner `T` payload on `.ok`, propagates the `E` error code on `.err`,
and never leaks an un-unwrapped `FallibleVal` wrapper into `.ok`. -/
theorem try_unwrap_no_leaked_result_wrapper {T : Type} (r : FallibleVal T) :
    (∀ v, r = .ok v → evalTryUnwrap r = .payload v) ∧
    (∀ e, r = .err e → evalTryUnwrap r = .propagateErr e) ∧
    (∀ raw, evalTryUnwrap r ≠ .leakedResult raw) := by
  cases r with
  | ok v =>
      refine ⟨?_, ?_, ?_⟩
      · intro v' hv; cases hv; rfl
      · intro e he; cases he
      · intro raw h; cases h
  | err e =>
      refine ⟨?_, ?_, ?_⟩
      · intro v hv; cases hv
      · intro e' he; cases he; rfl
      · intro raw h; cases h

/-- Closed inductive Surface IR extending `defer`/`errdefer` with `return expr?;` (`retTry`)
and `@assert(expr?);` (`assertTry`) fallible unwrap statements. -/
inductive TrySurfStmt where
  | skip
  | builtinPrint (val : Int)
  | builtinAssert (cond : Bool)
  | builtinPanic (code : Int)
  | call (fnId : Nat)
  | seq (s1 s2 : TrySurfStmt)
  | block (body : TrySurfStmt)
  | ifThenElse (cond : Bool) (tBranch fBranch : TrySurfStmt)
  | retOk (val : Int)
  | retErr (errCode : Int)
  | retTry (res : FallibleVal Int)
  | assertTry (res : FallibleVal Bool)
  | defer (body : TrySurfStmt)
  | errdefer (body : TrySurfStmt)
  deriving Repr, DecidableEq

/-- Total reference lowering from `TrySurfStmt` to defer-free `CoreStmt`.
- `retTry (.ok v)` unwraps `v`, runs pending `defer` cleanups in LIFO order, and returns `.retOk v`.
- `retTry (.err e)` runs all pending `defer` and `errdefer` cleanups in LIFO order and returns `.retErr e`.
- `assertTry (.ok cond)` unwraps `cond` and evaluates `.builtinAssert cond`.
- `assertTry (.err e)` runs all pending `defer` and `errdefer` cleanups in LIFO order and returns `.retErr e`. -/
def lowerTryStmt (outer localCleanups : List (CleanupKind × CoreStmt)) :
    TrySurfStmt → CoreStmt × List (CleanupKind × CoreStmt)
  | .skip => (.skip, localCleanups)
  | .builtinPrint v => (.builtinPrint v, localCleanups)
  | .builtinAssert cond => (.builtinAssert cond, localCleanups)
  | .builtinPanic code => (.builtinPanic code, localCleanups)
  | .call fnId => (.call fnId, localCleanups)
  | .seq s1 s2 =>
      let (c1, local1) := lowerTryStmt outer localCleanups s1
      let (c2, local2) := lowerTryStmt outer local1 s2
      (.seq c1 c2, local2)
  | .block body =>
      let (cBody, bodyCleanups) := lowerTryStmt (localCleanups ++ outer) [] body
      (.seq cBody (unwindCore (filterAlways bodyCleanups)), localCleanups)
  | .ifThenElse cond tBranch fBranch =>
      let (cThen, tCleanups) := lowerTryStmt (localCleanups ++ outer) [] tBranch
      let (cElse, fCleanups) := lowerTryStmt (localCleanups ++ outer) [] fBranch
      (.ifThenElse cond
        (.seq cThen (unwindCore (filterAlways tCleanups)))
        (.seq cElse (unwindCore (filterAlways fCleanups))),
       localCleanups)
  | .retOk v =>
      (.seq (unwindCore (filterAlways (localCleanups ++ outer))) (.retOk v), localCleanups)
  | .retErr e =>
      (.seq (unwindCore (allCleanups (localCleanups ++ outer))) (.retErr e), localCleanups)
  | .retTry res =>
      match res with
      | .ok v =>
          (.seq (unwindCore (filterAlways (localCleanups ++ outer))) (.retOk v), localCleanups)
      | .err e =>
          (.seq (unwindCore (allCleanups (localCleanups ++ outer))) (.retErr e), localCleanups)
  | .assertTry res =>
      match res with
      | .ok cond => (.builtinAssert cond, localCleanups)
      | .err e =>
          (.seq (unwindCore (allCleanups (localCleanups ++ outer))) (.retErr e), localCleanups)
  | .defer body =>
      let (cBody, bodyCleanups) := lowerTryStmt [] [] body
      let loweredBody := CoreStmt.seq cBody (unwindCore (filterAlways bodyCleanups))
      (.skip, (.always, loweredBody) :: localCleanups)
  | .errdefer body =>
      let (cBody, bodyCleanups) := lowerTryStmt [] [] body
      let loweredBody := CoreStmt.seq cBody (unwindCore (filterAlways bodyCleanups))
      (.skip, (.onErr, loweredBody) :: localCleanups)

/-- Lower a top-level `TrySurfStmt` program to defer-free `CoreStmt`. -/
def lowerTryProgram (s : TrySurfStmt) : CoreStmt :=
  let (cBody, localCleanups) := lowerTryStmt [] [] s
  .seq cBody (unwindCore (filterAlways localCleanups))

/-- Big-step surface trace evaluator for `TrySurfStmt`. -/
def evalTrySurf (outer localCleanups : List (CleanupKind × (Outcome × List TraceEvent))) :
    TrySurfStmt → Outcome × List TraceEvent × List (CleanupKind × (Outcome × List TraceEvent))
  | .skip => (.normal, [], localCleanups)
  | .builtinPrint v => (.normal, [.evPrint v], localCleanups)
  | .builtinAssert cond =>
      if cond then (.normal, [.evAssert true], localCleanups)
      else (.panicked (-1), [.evAssert false, .evPanic (-1)], localCleanups)
  | .builtinPanic code => (.panicked code, [.evPanic code], localCleanups)
  | .call fnId => (.normal, [.evCall fnId], localCleanups)
  | .seq s1 s2 =>
      let (out1, tr1, local1) := evalTrySurf outer localCleanups s1
      match out1 with
      | .normal =>
          let (out2, tr2, local2) := evalTrySurf outer local1 s2
          (out2, tr1 ++ tr2, local2)
      | _ => (out1, tr1, local1)
  | .block body =>
      let (outB, trB, bodyCleanups) := evalTrySurf (localCleanups ++ outer) [] body
      match outB with
      | .normal =>
          let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
          (outU, trB ++ trU, localCleanups)
      | _ => (outB, trB, localCleanups)
  | .ifThenElse cond tBranch fBranch =>
      if cond then
        let (outB, trB, bodyCleanups) := evalTrySurf (localCleanups ++ outer) [] tBranch
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU, localCleanups)
        | _ => (outB, trB, localCleanups)
      else
        let (outB, trB, bodyCleanups) := evalTrySurf (localCleanups ++ outer) [] fBranch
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
  | .retTry res =>
      match res with
      | .ok v =>
          let (outU, trU) := evalUnwindSurf (filterAlways (localCleanups ++ outer))
          match outU with
          | .normal => (.retOk v, trU, localCleanups)
          | _ => (outU, trU, localCleanups)
      | .err e =>
          let (outU, trU) := evalUnwindSurf (allCleanups (localCleanups ++ outer))
          match outU with
          | .normal => (.retErr e, trU, localCleanups)
          | _ => (outU, trU, localCleanups)
  | .assertTry res =>
      match res with
      | .ok cond =>
          if cond then (.normal, [.evAssert true], localCleanups)
          else (.panicked (-1), [.evAssert false, .evPanic (-1)], localCleanups)
      | .err e =>
          let (outU, trU) := evalUnwindSurf (allCleanups (localCleanups ++ outer))
          match outU with
          | .normal => (.retErr e, trU, localCleanups)
          | _ => (outU, trU, localCleanups)
  | .defer body =>
      let (outB, trB, bodyCleanups) := evalTrySurf [] [] body
      let bodyRes :=
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU)
        | _ => (outB, trB)
      (.normal, [], (.always, bodyRes) :: localCleanups)
  | .errdefer body =>
      let (outB, trB, bodyCleanups) := evalTrySurf [] [] body
      let bodyRes :=
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU)
        | _ => (outB, trB)
      (.normal, [], (.onErr, bodyRes) :: localCleanups)

/-- Evaluate a top-level `TrySurfStmt` program under surface semantics. -/
def evalTrySurfProgram (s : TrySurfStmt) : Outcome × List TraceEvent :=
  let (out, tr, localCleanups) := evalTrySurf [] [] s
  match out with
  | .normal =>
      let (outU, trU) := evalUnwindSurf (filterAlways localCleanups)
      (outU, tr ++ trU)
  | _ => (out, tr)

/-- `lowerTryProgram` always produces a strictly defer-free `CoreStmt`. -/
theorem lowerTryProgram_is_defer_free (s : TrySurfStmt) :
    (lowerTryProgram s).isDeferFree = true :=
  core_stmt_is_defer_free (lowerTryProgram s)

/-- Generalized simulation invariant for `lowerTryStmt`. -/
theorem lowerTryStmt_simulates (s : TrySurfStmt) :
    ∀ {outerC localC : List (CleanupKind × CoreStmt)}
      {outerS localS : List (CleanupKind × (Outcome × List TraceEvent))},
      CleanupStackRel outerC outerS →
      CleanupStackRel localC localS →
      let (c, localC') := lowerTryStmt outerC localC s
      let (out, tr, localS') := evalTrySurf outerS localS s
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
      cases cond <;> simp [lowerTryStmt, evalTrySurf, evalCore, hLocal]
  | builtinPanic code =>
      intro outerC localC outerS localS _ hLocal
      simp [lowerTryStmt, evalTrySurf, evalCore]
  | call fnId =>
      intro outerC localC outerS localS _ hLocal
      exact ⟨rfl, fun _ => hLocal⟩
  | seq s1 s2 ih1 ih2 =>
      intro outerC localC outerS localS hOuter hLocal
      have h1 := ih1 hOuter hLocal
      simp only [lowerTryStmt, evalTrySurf] at h1 ⊢
      rcases h1 with ⟨hev1, hnorm1⟩
      cases hOut1 : (evalTrySurf outerS localS s1).1 with
      | normal =>
          have hLocal1 := hnorm1 hOut1
          have h2 := ih2 hOuter hLocal1
          rcases h2 with ⟨hev2, hnorm2⟩
          simp only [evalCore, hev1, hOut1, hev2]
          exact ⟨trivial, hnorm2⟩
      | retOk _ | retErr _ | panicked _ =>
          simp only [evalCore, hev1, hOut1]
          exact ⟨trivial, fun h => nomatch h⟩
  | block body ih =>
      intro outerC localC outerS localS hOuter hLocal
      have hOuter' := cleanupStackRel_append hLocal hOuter
      have hB := ih hOuter' (by trivial : CleanupStackRel [] [])
      simp only [lowerTryStmt, evalTrySurf] at hB ⊢
      rcases hB with ⟨hevB, hnormB⟩
      cases hOutB : (evalTrySurf (localS ++ outerS) [] body).1 with
      | normal =>
          have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
          simp only [evalCore, hevB, hOutB, hUnw]
          exact ⟨trivial, fun _ => hLocal⟩
      | retOk _ | retErr _ | panicked _ =>
          simp only [evalCore, hevB, hOutB]
          exact ⟨trivial, fun h => nomatch h⟩
  | ifThenElse cond tBranch fBranch iht ihf =>
      intro outerC localC outerS localS hOuter hLocal
      have hOuter' := cleanupStackRel_append hLocal hOuter
      cases cond with
      | true =>
          have hB := iht hOuter' (by trivial : CleanupStackRel [] [])
          simp only [lowerTryStmt, evalTrySurf] at hB ⊢
          rcases hB with ⟨hevB, hnormB⟩
          cases hOutB : (evalTrySurf (localS ++ outerS) [] tBranch).1 with
          | normal =>
              have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
              simp only [evalCore, hevB, hOutB, hUnw]
              exact ⟨rfl, fun _ => hLocal⟩
          | retOk _ | retErr _ | panicked _ =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
      | false =>
          have hB := ihf hOuter' (by trivial : CleanupStackRel [] [])
          simp only [lowerTryStmt, evalTrySurf] at hB ⊢
          rcases hB with ⟨hevB, hnormB⟩
          cases hOutB : (evalTrySurf (localS ++ outerS) [] fBranch).1 with
          | normal =>
              have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
              simp only [evalCore, hevB, hOutB, hUnw]
              exact ⟨rfl, fun _ => hLocal⟩
          | retOk _ | retErr _ | panicked _ =>
              simp only [evalCore, hevB, hOutB]
              exact ⟨rfl, fun h => nomatch h⟩
  | retOk v =>
      intro outerC localC outerS localS hOuter hLocal
      have hUnw := evalCore_unwind_filterAlways (cleanupStackRel_append hLocal hOuter)
      simp only [lowerTryStmt, evalTrySurf, evalCore, hUnw]
      cases hOutU : (evalUnwindSurf (filterAlways (localS ++ outerS))).1 with
      | normal =>
          simp only [List.append_nil]
          exact ⟨trivial, fun h => nomatch h⟩
      | retOk _ | retErr _ | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
  | retErr e =>
      intro outerC localC outerS localS hOuter hLocal
      have hUnw := evalCore_unwind_allCleanups (cleanupStackRel_append hLocal hOuter)
      simp only [lowerTryStmt, evalTrySurf, evalCore, hUnw]
      cases hOutU : (evalUnwindSurf (allCleanups (localS ++ outerS))).1 with
      | normal =>
          simp only [List.append_nil]
          exact ⟨trivial, fun h => nomatch h⟩
      | retOk _ | retErr _ | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
  | retTry res =>
      intro outerC localC outerS localS hOuter hLocal
      cases res with
      | ok v =>
          have hUnw := evalCore_unwind_filterAlways (cleanupStackRel_append hLocal hOuter)
          simp only [lowerTryStmt, evalTrySurf, evalCore, hUnw]
          cases hOutU : (evalUnwindSurf (filterAlways (localS ++ outerS))).1 with
          | normal =>
              simp only [List.append_nil]
              exact ⟨trivial, fun h => nomatch h⟩
          | retOk _ | retErr _ | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
      | err e =>
          have hUnw := evalCore_unwind_allCleanups (cleanupStackRel_append hLocal hOuter)
          simp only [lowerTryStmt, evalTrySurf, evalCore, hUnw]
          cases hOutU : (evalUnwindSurf (allCleanups (localS ++ outerS))).1 with
          | normal =>
              simp only [List.append_nil]
              exact ⟨trivial, fun h => nomatch h⟩
          | retOk _ | retErr _ | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
  | assertTry res =>
      intro outerC localC outerS localS hOuter hLocal
      cases res with
      | ok cond =>
          cases cond <;> simp [lowerTryStmt, evalTrySurf, evalCore, hLocal]
      | err e =>
          have hUnw := evalCore_unwind_allCleanups (cleanupStackRel_append hLocal hOuter)
          simp only [lowerTryStmt, evalTrySurf, evalCore, hUnw]
          cases hOutU : (evalUnwindSurf (allCleanups (localS ++ outerS))).1 with
          | normal =>
              simp only [List.append_nil]
              exact ⟨trivial, fun h => nomatch h⟩
          | retOk _ | retErr _ | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
  | defer body ih =>
      intro outerC localC outerS localS _ hLocal
      have hB := ih (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
      rcases hB with ⟨hevB, hnormB⟩
      simp only [lowerTryStmt, evalTrySurf, evalCore]
      refine ⟨trivial, fun _ => ?_⟩
      refine ⟨rfl, ?_, hLocal⟩
      cases hOutB : (evalTrySurf [] [] body).1 with
      | normal =>
          have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
          simp only [evalCore, hevB, hOutB, hUnw]
      | retOk _ | retErr _ | panicked _ =>
          simp only [evalCore, hevB, hOutB]
  | errdefer body ih =>
      intro outerC localC outerS localS _ hLocal
      have hB := ih (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
      rcases hB with ⟨hevB, hnormB⟩
      simp only [lowerTryStmt, evalTrySurf, evalCore]
      refine ⟨trivial, fun _ => ?_⟩
      refine ⟨rfl, ?_, hLocal⟩
      cases hOutB : (evalTrySurf [] [] body).1 with
      | normal =>
          have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
          simp only [evalCore, hevB, hOutB, hUnw]
      | retOk _ | retErr _ | panicked _ =>
          simp only [evalCore, hevB, hOutB]

/-- Theorem (`lowerTryProgram_preserves_semantics`):
Lowering any `TrySurfStmt` (including `return expr?;` and `@assert(expr?);` with `defer`/`errdefer`)
produces defer-free `CoreStmt` with identical outcome and observable trace. -/
theorem lowerTryProgram_preserves_semantics (s : TrySurfStmt) :
    evalCore (lowerTryProgram s) = evalTrySurfProgram s := by
  have h := lowerTryStmt_simulates s (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
  rcases h with ⟨hev, hnorm⟩
  simp only [lowerTryProgram, evalTrySurfProgram]
  cases hOut : (evalTrySurf [] [] s).1 with
  | normal =>
      have hUnw := evalCore_unwind_filterAlways (hnorm hOut)
      simp only [evalCore, hev, hOut, hUnw]
  | retOk _ | retErr _ | panicked _ =>
      simp only [evalCore, hev, hOut]

/-- Parametric soundness for `return expr?;`:
- On `.ok v`, unwraps the inner `T` payload `v`, runs pending `defer`, and skips `errdefer`.
- On `.err errCode`, fires pending LIFO `errdefer` then `defer` and returns `.retErr errCode`. -/
theorem try_return_unwrap_semantics (v errCode d e : Int) :
    let okProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e)) (.retTry (.ok v)))
    let errProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e)) (.retTry (.err errCode)))
    evalCore (lowerTryProgram okProg) = (.retOk v, [.evPrint d]) ∧
    evalTrySurfProgram okProg = (.retOk v, [.evPrint d]) ∧
    evalCore (lowerTryProgram errProg) = (.retErr errCode, [.evPrint e, .evPrint d]) ∧
    evalTrySurfProgram errProg = (.retErr errCode, [.evPrint e, .evPrint d]) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Parametric soundness for `@assert(expr?);`:
- On `.ok true`, records `evAssert true`, completes normally, and runs `defer` on return.
- On `.ok false`, records `evAssert false` and panics without running `errdefer`.
- On `.err errCode`, fires pending LIFO `errdefer` then `defer` and returns `.retErr errCode`. -/
theorem try_assert_unwrap_semantics (errCode d e retVal : Int) :
    let okTrueProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e))
        (.seq (.assertTry (.ok true)) (.retOk retVal)))
    let okFalseProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e))
        (.seq (.assertTry (.ok false)) (.retOk retVal)))
    let errProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e))
        (.seq (.assertTry (.err errCode)) (.retOk retVal)))
    evalCore (lowerTryProgram okTrueProg) = (.retOk retVal, [.evAssert true, .evPrint d]) ∧
    evalCore (lowerTryProgram okFalseProg) = (.panicked (-1), [.evAssert false, .evPanic (-1)]) ∧
    evalCore (lowerTryProgram errProg) = (.retErr errCode, [.evPrint e, .evPrint d]) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Model of the historical Wave 14 compiler bug where `return expr?;` omits `?` unwrapping
and leaks the raw `FallibleVal` wrapper directly into `.ok`. -/
def buggyEvalTryUnwrapLeak {T : Type} (r : FallibleVal T) : TryUnwrapResult T :=
  .leakedResult r

/-- Counterexample Witness: omitting `?` unwrap leaks an un-unwrapped `FallibleVal` wrapper
and disagrees with `evalTryUnwrap` on both `.ok 42` and `.err 7`. -/
theorem buggy_try_unwrap_leak_unsound_witness :
    buggyEvalTryUnwrapLeak (.ok (42 : Int)) = .leakedResult (.ok 42) ∧
    evalTryUnwrap (.ok (42 : Int)) = .payload 42 ∧
    buggyEvalTryUnwrapLeak (.ok (42 : Int)) ≠ evalTryUnwrap (.ok (42 : Int)) ∧
    buggyEvalTryUnwrapLeak (.err (7 : Int) : FallibleVal Int) = .leakedResult (.err 7) ∧
    evalTryUnwrap (.err (7 : Int) : FallibleVal Int) = .propagateErr 7 ∧
    buggyEvalTryUnwrapLeak (.err (7 : Int) : FallibleVal Int) ≠
      evalTryUnwrap (.err (7 : Int) : FallibleVal Int) := by
  decide

/-! ## 9. `match`-Arm Block-Scoped `defer` LIFO Desugaring (Wave 14) -/

mutual
  /-- Closed inductive Surface IR with multi-arm `match` statements whose arm bodies are
  full block-scoped statements supporting `defer`, `errdefer`, and early `return`. -/
  inductive MatchSurfStmt where
    | skip
    | builtinPrint (val : Int)
    | builtinAssert (cond : Bool)
    | builtinPanic (code : Int)
    | call (fnId : Nat)
    | seq (s1 s2 : MatchSurfStmt)
    | block (body : MatchSurfStmt)
    | matchStmt (scrut : Nat) (arms : MatchArms)
    | retOk (val : Int)
    | retErr (errCode : Int)
    | defer (body : MatchSurfStmt)
    | errdefer (body : MatchSurfStmt)
    deriving Repr, DecidableEq

  /-- Exhaustive chain of tagged `match` arms `(tag => body)` terminated by a wildcard
  `_ => defaultArm` fallback arm. -/
  inductive MatchArms where
    | fallback (defaultArm : MatchSurfStmt)
    | cons (tag : Nat) (body : MatchSurfStmt) (rest : MatchArms)
    deriving Repr, DecidableEq
end

mutual
  /-- Total reference lowering from `MatchSurfStmt` to strictly defer-free `CoreStmt`.
  Each `match` arm executes in its own lexical block scope: arm-local `defer` cleanups
  unwind in LIFO order on normal arm exit, while early `retOk`/`retErr` inside an arm
  unwinds arm-local cleanups followed by enclosing outer cleanups in exact LIFO order. -/
  def lowerMatchStmt (outer localCleanups : List (CleanupKind × CoreStmt)) :
      MatchSurfStmt → CoreStmt × List (CleanupKind × CoreStmt)
    | .skip => (.skip, localCleanups)
    | .builtinPrint v => (.builtinPrint v, localCleanups)
    | .builtinAssert cond => (.builtinAssert cond, localCleanups)
    | .builtinPanic code => (.builtinPanic code, localCleanups)
    | .call fnId => (.call fnId, localCleanups)
    | .seq s1 s2 =>
        let (c1, local1) := lowerMatchStmt outer localCleanups s1
        let (c2, local2) := lowerMatchStmt outer local1 s2
        (.seq c1 c2, local2)
    | .block body =>
        let (cBody, bodyCleanups) := lowerMatchStmt (localCleanups ++ outer) [] body
        (.seq cBody (unwindCore (filterAlways bodyCleanups)), localCleanups)
    | .matchStmt scrut arms =>
        (lowerMatchArms scrut (localCleanups ++ outer) arms, localCleanups)
    | .retOk v =>
        (.seq (unwindCore (filterAlways (localCleanups ++ outer))) (.retOk v), localCleanups)
    | .retErr e =>
        (.seq (unwindCore (allCleanups (localCleanups ++ outer))) (.retErr e), localCleanups)
    | .defer body =>
        let (cBody, bodyCleanups) := lowerMatchStmt [] [] body
        let loweredBody := CoreStmt.seq cBody (unwindCore (filterAlways bodyCleanups))
        (.skip, (.always, loweredBody) :: localCleanups)
    | .errdefer body =>
        let (cBody, bodyCleanups) := lowerMatchStmt [] [] body
        let loweredBody := CoreStmt.seq cBody (unwindCore (filterAlways bodyCleanups))
        (.skip, (.onErr, loweredBody) :: localCleanups)

  /-- Lower a `MatchArms` chain into nested `CoreStmt.ifThenElse` branches with
  block-scoped arm `defer` unwinding. -/
  def lowerMatchArms (scrut : Nat) (enclosing : List (CleanupKind × CoreStmt)) :
      MatchArms → CoreStmt
    | .fallback defaultArm =>
        let (cDef, defCleanups) := lowerMatchStmt enclosing [] defaultArm
        .seq cDef (unwindCore (filterAlways defCleanups))
    | .cons tag body rest =>
        let (cArm, armCleanups) := lowerMatchStmt enclosing [] body
        .ifThenElse (scrut == tag)
          (.seq cArm (unwindCore (filterAlways armCleanups)))
          (lowerMatchArms scrut enclosing rest)
end

/-- Lower a top-level `MatchSurfStmt` program into strictly defer-free `CoreStmt`. -/
def lowerMatchProgram (s : MatchSurfStmt) : CoreStmt :=
  let (cBody, localCleanups) := lowerMatchStmt [] [] s
  .seq cBody (unwindCore (filterAlways localCleanups))

mutual
  /-- Big-step surface trace evaluator for `MatchSurfStmt`. -/
  def evalMatchSurf (outer localCleanups : List (CleanupKind × (Outcome × List TraceEvent))) :
      MatchSurfStmt → Outcome × List TraceEvent × List (CleanupKind × (Outcome × List TraceEvent))
    | .skip => (.normal, [], localCleanups)
    | .builtinPrint v => (.normal, [.evPrint v], localCleanups)
    | .builtinAssert cond =>
        if cond then (.normal, [.evAssert true], localCleanups)
        else (.panicked (-1), [.evAssert false, .evPanic (-1)], localCleanups)
    | .builtinPanic code => (.panicked code, [.evPanic code], localCleanups)
    | .call fnId => (.normal, [.evCall fnId], localCleanups)
    | .seq s1 s2 =>
        let (out1, tr1, local1) := evalMatchSurf outer localCleanups s1
        match out1 with
        | .normal =>
            let (out2, tr2, local2) := evalMatchSurf outer local1 s2
            (out2, tr1 ++ tr2, local2)
        | _ => (out1, tr1, local1)
    | .block body =>
        let (outB, trB, bodyCleanups) := evalMatchSurf (localCleanups ++ outer) [] body
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
            (outU, trB ++ trU, localCleanups)
        | _ => (outB, trB, localCleanups)
    | .matchStmt scrut arms =>
        let (outM, trM) := evalMatchArmsSurf scrut (localCleanups ++ outer) arms
        (outM, trM, localCleanups)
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
        let (outB, trB, bodyCleanups) := evalMatchSurf [] [] body
        let bodyRes :=
          match outB with
          | .normal =>
              let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
              (outU, trB ++ trU)
          | _ => (outB, trB)
        (.normal, [], (.always, bodyRes) :: localCleanups)
    | .errdefer body =>
        let (outB, trB, bodyCleanups) := evalMatchSurf [] [] body
        let bodyRes :=
          match outB with
          | .normal =>
              let (outU, trU) := evalUnwindSurf (filterAlways bodyCleanups)
              (outU, trB ++ trU)
          | _ => (outB, trB)
        (.normal, [], (.onErr, bodyRes) :: localCleanups)

  /-- Evaluate the selected `match` arm block in surface semantics, unwinding arm-local
  `defer` cleanups in LIFO order on normal arm completion. -/
  def evalMatchArmsSurf (scrut : Nat)
      (enclosing : List (CleanupKind × (Outcome × List TraceEvent))) :
      MatchArms → Outcome × List TraceEvent
    | .fallback defaultArm =>
        let (outB, trB, defCleanups) := evalMatchSurf enclosing [] defaultArm
        match outB with
        | .normal =>
            let (outU, trU) := evalUnwindSurf (filterAlways defCleanups)
            (outU, trB ++ trU)
        | _ => (outB, trB)
    | .cons tag body rest =>
        if scrut == tag then
          let (outB, trB, armCleanups) := evalMatchSurf enclosing [] body
          match outB with
          | .normal =>
              let (outU, trU) := evalUnwindSurf (filterAlways armCleanups)
              (outU, trB ++ trU)
          | _ => (outB, trB)
        else
          evalMatchArmsSurf scrut enclosing rest
end

/-- Evaluate a top-level `MatchSurfStmt` program under surface semantics. -/
def evalMatchSurfProgram (s : MatchSurfStmt) : Outcome × List TraceEvent :=
  let (out, tr, localCleanups) := evalMatchSurf [] [] s
  match out with
  | .normal =>
      let (outU, trU) := evalUnwindSurf (filterAlways localCleanups)
      (outU, tr ++ trU)
  | _ => (out, tr)

/-- Theorem (`lowerMatchProgram_is_defer_free`):
Lowering any `MatchSurfStmt` (including `defer`/`errdefer` inside `match` arm blocks)
always produces strictly `defer`-free `CoreStmt`. -/
theorem lowerMatchProgram_is_defer_free (s : MatchSurfStmt) :
    (lowerMatchProgram s).isDeferFree = true :=
  core_stmt_is_defer_free (lowerMatchProgram s)

mutual
  /-- Mutual simulation invariant for `lowerMatchStmt` and `lowerMatchArms`. -/
  theorem lowerMatchStmt_simulates (s : MatchSurfStmt) :
      ∀ {outerC localC : List (CleanupKind × CoreStmt)}
        {outerS localS : List (CleanupKind × (Outcome × List TraceEvent))},
        CleanupStackRel outerC outerS →
        CleanupStackRel localC localS →
        let (c, localC') := lowerMatchStmt outerC localC s
        let (out, tr, localS') := evalMatchSurf outerS localS s
        evalCore c = (out, tr) ∧
        (out = .normal → CleanupStackRel localC' localS') := by
    cases s with
    | skip =>
        intro outerC localC outerS localS _ hLocal
        exact ⟨rfl, fun _ => hLocal⟩
    | builtinPrint v =>
        intro outerC localC outerS localS _ hLocal
        exact ⟨rfl, fun _ => hLocal⟩
    | builtinAssert cond =>
        intro outerC localC outerS localS _ hLocal
        cases cond <;> simp [lowerMatchStmt, evalMatchSurf, evalCore, hLocal]
    | builtinPanic code =>
        intro outerC localC outerS localS _ hLocal
        simp [lowerMatchStmt, evalMatchSurf, evalCore]
    | call fnId =>
        intro outerC localC outerS localS _ hLocal
        exact ⟨rfl, fun _ => hLocal⟩
    | seq s1 s2 =>
        intro outerC localC outerS localS hOuter hLocal
        have h1 := lowerMatchStmt_simulates s1 hOuter hLocal
        simp only [lowerMatchStmt, evalMatchSurf] at h1 ⊢
        rcases h1 with ⟨hev1, hnorm1⟩
        cases hOut1 : (evalMatchSurf outerS localS s1).1 with
        | normal =>
            have hLocal1 := hnorm1 hOut1
            have h2 := lowerMatchStmt_simulates s2 hOuter hLocal1
            rcases h2 with ⟨hev2, hnorm2⟩
            simp only [evalCore, hev1, hOut1, hev2]
            exact ⟨trivial, hnorm2⟩
        | retOk _ | retErr _ | panicked _ =>
            simp only [evalCore, hev1, hOut1]
            exact ⟨trivial, fun h => nomatch h⟩
    | block body =>
        intro outerC localC outerS localS hOuter hLocal
        have hOuter' := cleanupStackRel_append hLocal hOuter
        have hB := lowerMatchStmt_simulates body hOuter' (by trivial : CleanupStackRel [] [])
        simp only [lowerMatchStmt, evalMatchSurf] at hB ⊢
        rcases hB with ⟨hevB, hnormB⟩
        cases hOutB : (evalMatchSurf (localS ++ outerS) [] body).1 with
        | normal =>
            have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
            simp only [evalCore, hevB, hOutB, hUnw]
            exact ⟨trivial, fun _ => hLocal⟩
        | retOk _ | retErr _ | panicked _ =>
            simp only [evalCore, hevB, hOutB]
            exact ⟨trivial, fun h => nomatch h⟩
    | matchStmt scrut arms =>
        intro outerC localC outerS localS hOuter hLocal
        have hEncl := cleanupStackRel_append hLocal hOuter
        have hM := lowerMatchArms_simulates scrut arms hEncl
        simp only [lowerMatchStmt, evalMatchSurf]
        exact ⟨hM, fun _ => hLocal⟩
    | retOk v =>
        intro outerC localC outerS localS hOuter hLocal
        have hUnw := evalCore_unwind_filterAlways (cleanupStackRel_append hLocal hOuter)
        simp only [lowerMatchStmt, evalMatchSurf, evalCore, hUnw]
        cases hOutU : (evalUnwindSurf (filterAlways (localS ++ outerS))).1 with
        | normal =>
            simp only [List.append_nil]
            exact ⟨trivial, fun h => nomatch h⟩
        | retOk _ | retErr _ | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
    | retErr e =>
        intro outerC localC outerS localS hOuter hLocal
        have hUnw := evalCore_unwind_allCleanups (cleanupStackRel_append hLocal hOuter)
        simp only [lowerMatchStmt, evalMatchSurf, evalCore, hUnw]
        cases hOutU : (evalUnwindSurf (allCleanups (localS ++ outerS))).1 with
        | normal =>
            simp only [List.append_nil]
            exact ⟨trivial, fun h => nomatch h⟩
        | retOk _ | retErr _ | panicked _ => exact ⟨rfl, fun h => nomatch h⟩
    | defer body =>
        intro outerC localC outerS localS _ hLocal
        have hB := lowerMatchStmt_simulates body
          (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
        rcases hB with ⟨hevB, hnormB⟩
        simp only [lowerMatchStmt, evalMatchSurf, evalCore]
        refine ⟨trivial, fun _ => ?_⟩
        refine ⟨rfl, ?_, hLocal⟩
        cases hOutB : (evalMatchSurf [] [] body).1 with
        | normal =>
            have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
            simp only [evalCore, hevB, hOutB, hUnw]
        | retOk _ | retErr _ | panicked _ =>
            simp only [evalCore, hevB, hOutB]
    | errdefer body =>
        intro outerC localC outerS localS _ hLocal
        have hB := lowerMatchStmt_simulates body
          (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
        rcases hB with ⟨hevB, hnormB⟩
        simp only [lowerMatchStmt, evalMatchSurf, evalCore]
        refine ⟨trivial, fun _ => ?_⟩
        refine ⟨rfl, ?_, hLocal⟩
        cases hOutB : (evalMatchSurf [] [] body).1 with
        | normal =>
            have hUnw := evalCore_unwind_filterAlways (hnormB hOutB)
            simp only [evalCore, hevB, hOutB, hUnw]
        | retOk _ | retErr _ | panicked _ =>
            simp only [evalCore, hevB, hOutB]

  /-- Simulation lemma for `lowerMatchArms`. -/
  theorem lowerMatchArms_simulates (scrut : Nat) (arms : MatchArms) :
      ∀ {enclC : List (CleanupKind × CoreStmt)}
        {enclS : List (CleanupKind × (Outcome × List TraceEvent))},
        CleanupStackRel enclC enclS →
        evalCore (lowerMatchArms scrut enclC arms) =
          evalMatchArmsSurf scrut enclS arms := by
    cases arms with
    | fallback defaultArm =>
        intro enclC enclS hEncl
        have hD := lowerMatchStmt_simulates defaultArm hEncl (by trivial : CleanupStackRel [] [])
        rcases hD with ⟨hevD, hnormD⟩
        simp only [lowerMatchArms, evalMatchArmsSurf]
        cases hOutD : (evalMatchSurf enclS [] defaultArm).1 with
        | normal =>
            have hUnw := evalCore_unwind_filterAlways (hnormD hOutD)
            simp only [evalCore, hevD, hOutD, hUnw]
        | retOk _ | retErr _ | panicked _ =>
            simp only [evalCore, hevD, hOutD]
    | cons tag body rest =>
        intro enclC enclS hEncl
        simp only [lowerMatchArms, evalMatchArmsSurf, evalCore]
        cases hEq : (scrut == tag) with
        | true =>
            simp only [↓reduceIte]
            have hA := lowerMatchStmt_simulates body hEncl (by trivial : CleanupStackRel [] [])
            rcases hA with ⟨hevA, hnormA⟩
            cases hOutA : (evalMatchSurf enclS [] body).1 with
            | normal =>
                have hUnw := evalCore_unwind_filterAlways (hnormA hOutA)
                simp only [hevA, hOutA, hUnw]
            | retOk _ | retErr _ | panicked _ =>
                simp only [hevA, hOutA]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact lowerMatchArms_simulates scrut rest hEncl
end

/-- Theorem (`lowerMatchProgram_preserves_semantics`):
For every `s : MatchSurfStmt`, lowering `defer`/`errdefer` inside `match` arm blocks produces
strictly defer-free `CoreStmt` whose observable outcome and trace match `evalMatchSurfProgram s`
(including normal arm exit and early `return` from inside a `match` arm). -/
theorem lowerMatchProgram_preserves_semantics (s : MatchSurfStmt) :
    evalCore (lowerMatchProgram s) = evalMatchSurfProgram s := by
  have h := lowerMatchStmt_simulates s
    (by trivial : CleanupStackRel [] []) (by trivial : CleanupStackRel [] [])
  rcases h with ⟨hev, hnorm⟩
  simp only [lowerMatchProgram, evalMatchSurfProgram]
  cases hOut : (evalMatchSurf [] [] s).1 with
  | normal =>
      have hUnw := evalCore_unwind_filterAlways (hnorm hOut)
      simp only [evalCore, hev, hOut, hUnw]
  | retOk _ | retErr _ | panicked _ =>
      simp only [evalCore, hev, hOut]

/-- Parametric theorem (`match_arm_defer_lifo_normal_exit`):
When a `match` arm registers two arm-local `defer`s and exits normally, both arm-local `defer`s
run in LIFO order before statements after the `match`, while outer `defer` runs last at function exit. -/
theorem match_arm_defer_lifo_normal_exit (outerD armD1 armD2 afterMatch retVal : Int) :
    let armBody : MatchSurfStmt :=
      .seq (.defer (.builtinPrint armD1)) (.defer (.builtinPrint armD2))
    let prog : MatchSurfStmt :=
      .seq (.defer (.builtinPrint outerD)) (
        .seq (.matchStmt 1 (.cons 1 armBody (.fallback .skip))) (
          .seq (.builtinPrint afterMatch) (.retOk retVal)))
    (lowerMatchProgram prog).isDeferFree = true ∧
    evalCore (lowerMatchProgram prog) =
      (.retOk retVal, [.evPrint armD2, .evPrint armD1, .evPrint afterMatch, .evPrint outerD]) ∧
    evalMatchSurfProgram prog =
      (.retOk retVal, [.evPrint armD2, .evPrint armD1, .evPrint afterMatch, .evPrint outerD]) := by
  exact ⟨lowerMatchProgram_is_defer_free _, rfl, rfl⟩

/-- Parametric theorem (`match_arm_defer_lifo_early_return`):
Early `retOk` from inside a `match` arm unwinds arm-local `defer` then outer `defer` (skipping
`errdefer` and post-`match` code); early `retErr` unwinds arm-local `errdefer` + `defer` then
outer `errdefer` + `defer` in exact LIFO order. -/
theorem match_arm_defer_lifo_early_return (outerD outerE armD armE retVal errCode : Int) :
    let okArm : MatchSurfStmt :=
      .seq (.defer (.builtinPrint armD)) (.seq (.errdefer (.builtinPrint armE)) (.retOk retVal))
    let errArm : MatchSurfStmt :=
      .seq (.defer (.builtinPrint armD)) (.seq (.errdefer (.builtinPrint armE)) (.retErr errCode))
    let okProg : MatchSurfStmt :=
      .seq (.defer (.builtinPrint outerD)) (.seq (.errdefer (.builtinPrint outerE)) (
        .seq (.matchStmt 1 (.cons 1 okArm (.fallback .skip))) (.builtinPrint 999)))
    let errProg : MatchSurfStmt :=
      .seq (.defer (.builtinPrint outerD)) (.seq (.errdefer (.builtinPrint outerE)) (
        .seq (.matchStmt 1 (.cons 1 errArm (.fallback .skip))) (.builtinPrint 999)))
    evalCore (lowerMatchProgram okProg) = (.retOk retVal, [.evPrint armD, .evPrint outerD]) ∧
    evalMatchSurfProgram okProg = (.retOk retVal, [.evPrint armD, .evPrint outerD]) ∧
    evalCore (lowerMatchProgram errProg) =
      (.retErr errCode, [.evPrint armE, .evPrint armD, .evPrint outerE, .evPrint outerD]) ∧
    evalMatchSurfProgram errProg =
      (.retErr errCode, [.evPrint armE, .evPrint armD, .evPrint outerE, .evPrint outerD]) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Counterexample Witness: a buggy lowering that omits `defer` desugaring inside a `match` arm
block drops the arm-local deferred cleanup and violates semantic preservation. -/
theorem buggy_skip_match_arm_defer_unsound_witness :
    let prog : MatchSurfStmt :=
      .seq (.matchStmt 1 (.cons 1 (.seq (.defer (.builtinPrint 77)) (.retOk 0)) (.fallback .skip)))
        (.retOk 1)
    let buggyCore : CoreStmt :=
      .seq (.ifThenElse true (.retOk 0) .skip) (.retOk 1)
    evalCore buggyCore = (.retOk 0, []) ∧
    evalMatchSurfProgram prog = (.retOk 0, [.evPrint 77]) ∧
    evalCore buggyCore ≠ evalMatchSurfProgram prog := by
  decide

/-! ## HIR CFG Read-Only Views & Sealed-Block Terminator Soundness (Phase 2 `#1227`)

Models the three arena tables of `HirCfgArena` (`stmts`, `bbSeals`, `edges`), bounds-checked
fail-closed read-only views (`HirStmtView`, `HirBbSealView`, `HirEdgeView`), canonical
Stage-1 `CFG_TERM_*` / `CFG_EDGE_*` / `HIR_STMT_*` tag classifications (`1..7`), and
sealed-block well-formedness (`SealedBlocksWellFormed`), aligned 1:1 with
`fermix/bootstrap/stage1/src/hir_cfg.fmx`.

Guarantees (zero `sorry`, standard axioms only):
1. Exact 1:1 tag classification (`CFG_TERM_*` 1..7, `CFG_EDGE_*` 1..7, `HIR_STMT_*` 1..7).
2. Bounds-checked projection soundness (`valid = true ↔ idx < len`) and fail-closed
   `-1`/`0` sentinels on out-of-bounds indices for all three view projections.
3. Cross-table non-interference across `appendHirStmt`, `appendHirBbSeal`, and `appendHirEdge`.
4. Monotonic append stability: appending to any table preserves all previously valid
   projections on that table verbatim.
5. Sealed-block well-formedness (`0 ≤ a ≤ b ≤ stmts.length` and valid `CFG_TERM_*` tag)
   preservation under `appendHirStmt` and `appendHirEdge`.
6. Kernel-checked `decide` witnesses covering tag classification, valid projections,
   OOB fail-closed sentinels, cross-table non-interference, and well-formedness preservation.
-/

/-- Canonical HIR statement kind classification matching `HIR_STMT_*` (`1..7`). -/
inductive HirStmtKind where
  | invalid
  | decl     -- HIR_STMT_DECL = 1
  | assign   -- HIR_STMT_ASSIGN = 2
  | expr     -- HIR_STMT_EXPR = 3
  | bufFill  -- HIR_STMT_BUF_FILL = 4
  | bufWrite -- HIR_STMT_BUF_WRITE = 5
  | cond     -- HIR_STMT_COND = 6
  | ret      -- HIR_STMT_RETURN = 7
  deriving Repr, DecidableEq

/-- Classifies a raw `HIR_STMT_*` tag (`i64`) into `HirStmtKind`. -/
def classifyHirStmtTag : Int → HirStmtKind
  | 1 => .decl
  | 2 => .assign
  | 3 => .expr
  | 4 => .bufFill
  | 5 => .bufWrite
  | 6 => .cond
  | 7 => .ret
  | _ => .invalid

/-- Canonical CFG terminator classification matching `CFG_TERM_*` (`1..7`). -/
inductive HirTermKind where
  | nonTerm
  | jump        -- CFG_TERM_JUMP = 1
  | branch      -- CFG_TERM_BRANCH = 2
  | switch      -- CFG_TERM_SWITCH = 3
  | ret         -- CFG_TERM_RETURN = 4
  | brk         -- CFG_TERM_BREAK = 5
  | cont        -- CFG_TERM_CONTINUE = 6
  | unreachable -- CFG_TERM_UNREACHABLE = 7
  deriving Repr, DecidableEq

/-- Returns `true` iff the classification represents a valid `CFG_TERM_*` terminator (`1..7`). -/
def HirTermKind.isTerminator : HirTermKind → Bool
  | .nonTerm => false
  | .jump => true
  | .branch => true
  | .switch => true
  | .ret => true
  | .brk => true
  | .cont => true
  | .unreachable => true

/-- Classifies a raw `CFG_TERM_*` tag (`i64`) into `HirTermKind`. -/
def classifyCfgTermTag : Int → HirTermKind
  | 1 => .jump
  | 2 => .branch
  | 3 => .switch
  | 4 => .ret
  | 5 => .brk
  | 6 => .cont
  | 7 => .unreachable
  | _ => .nonTerm

/-- `classifyCfgTermTag t` is a valid terminator iff `1 ≤ t ≤ 7`. -/
theorem classifyCfgTermTag_isTerminator_iff (t : Int) :
    (classifyCfgTermTag t).isTerminator = true ↔ 1 ≤ t ∧ t ≤ 7 := by
  cases t with
  | ofNat n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 =>
      simp only [classifyCfgTermTag, HirTermKind.isTerminator]
      constructor
      · intro hf; exact Bool.noConfusion hf
      · intro ⟨_, hle⟩
        have hle' : n + 8 ≤ 7 := Int.ofNat_le.mp hle
        omega
  | negSucc n =>
    simp only [classifyCfgTermTag, HirTermKind.isTerminator]
    constructor
    · intro hf; exact Bool.noConfusion hf
    · intro ⟨hge, _⟩; omega

/-- Canonical CFG edge classification matching `CFG_EDGE_*` (`1..7`). -/
inductive CfgEdgeKind where
  | invalid
  | fallthrough -- CFG_EDGE_FALLTHROUGH = 1
  | trueEdge    -- CFG_EDGE_TRUE = 2
  | falseEdge   -- CFG_EDGE_FALSE = 3
  | switchArm   -- CFG_EDGE_SWITCH_ARM = 4
  | back        -- CFG_EDGE_BACK = 5
  | brk         -- CFG_EDGE_BREAK = 6
  | cont        -- CFG_EDGE_CONTINUE = 7
  deriving Repr, DecidableEq

/-- Returns `true` iff the classification represents a valid `CFG_EDGE_*` edge kind (`1..7`). -/
def CfgEdgeKind.isValid : CfgEdgeKind → Bool
  | .invalid => false
  | .fallthrough => true
  | .trueEdge => true
  | .falseEdge => true
  | .switchArm => true
  | .back => true
  | .brk => true
  | .cont => true

/-- Classifies a raw `CFG_EDGE_*` tag (`i64`) into `CfgEdgeKind`. -/
def classifyCfgEdgeTag : Int → CfgEdgeKind
  | 1 => .fallthrough
  | 2 => .trueEdge
  | 3 => .falseEdge
  | 4 => .switchArm
  | 5 => .back
  | 6 => .brk
  | 7 => .cont
  | _ => .invalid

/-- `classifyCfgEdgeTag t` is valid iff `1 ≤ t ≤ 7`. -/
theorem classifyCfgEdgeTag_isValid_iff (t : Int) :
    (classifyCfgEdgeTag t).isValid = true ↔ 1 ≤ t ∧ t ≤ 7 := by
  cases t with
  | ofNat n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 =>
      simp only [classifyCfgEdgeTag, CfgEdgeKind.isValid]
      constructor
      · intro hf; exact Bool.noConfusion hf
      · intro ⟨_, hle⟩
        have hle' : n + 8 ≤ 7 := Int.ofNat_le.mp hle
        omega
  | negSucc n =>
    simp only [classifyCfgEdgeTag, CfgEdgeKind.isValid]
    constructor
    · intro hf; exact Bool.noConfusion hf
    · intro ⟨hge, _⟩; omega

/-- Entry in the HIR statement table (`stmts`), aligned 1:1 with `HirStmtView`. -/
structure HirStmtEntry where
  kind : Int  -- HIR_STMT_* (1..7)
  a : Int
  b : Int
  c : Int
  extra : Int
  deriving Repr, DecidableEq

/-- Entry in the HIR sealed basic-block table (`bbSeals`), aligned 1:1 with `HirBbSealView`. -/
structure HirBbSealEntry where
  tag : Int -- bb_id
  a : Int   -- stmt_start
  b : Int   -- stmt_end
  c : Int   -- term_kind (CFG_TERM_* 1..7)
  deriving Repr, DecidableEq

/-- Entry in the HIR CFG edge table (`edges`), aligned 1:1 with `HirEdgeView`. -/
structure HirEdgeEntry where
  tag : Int -- edge_kind (CFG_EDGE_* 1..7)
  a : Int   -- from_bb
  b : Int   -- to_bb
  c : Int   -- aux
  deriving Repr, DecidableEq

/-- Three-table arena backing HIR CFG read-only view snapshots. -/
structure HirCfgArena where
  stmts : List HirStmtEntry
  bbSeals : List HirBbSealEntry
  edges : List HirEdgeEntry
  deriving Repr, DecidableEq

/-- Bounds-checked read-only view matching Stage-1 `HirStmtView` 1:1.
Fail-closed sentinels on OOB: `valid = false, kind = -1, a = -1, b = -1, c = -1, extra = -1`. -/
structure HirStmtView where
  valid : Bool
  kind : Int  -- OOB -1
  a : Int     -- OOB -1
  b : Int     -- OOB -1
  c : Int     -- OOB -1
  extra : Int -- OOB -1
  deriving Repr, DecidableEq

/-- Bounds-checked read-only view matching Stage-1 `HirBbSealView` 1:1.
Fail-closed sentinels on OOB: `valid = false, tag = -1, a = -1, b = -1, c = -1`. -/
structure HirBbSealView where
  valid : Bool
  tag : Int -- bb_id, OOB -1
  a : Int   -- stmt_start, OOB -1
  b : Int   -- stmt_end, OOB -1
  c : Int   -- term_kind (CFG_TERM_* 1..7), OOB -1
  deriving Repr, DecidableEq

/-- Bounds-checked read-only view matching Stage-1 `HirEdgeView` 1:1.
Fail-closed sentinels on OOB: `valid = false, tag = -1, a = -1, b = -1, c = 0`. -/
structure HirEdgeView where
  valid : Bool
  tag : Int -- edge_kind (CFG_EDGE_* 1..7), OOB -1
  a : Int   -- from_bb, OOB -1
  b : Int   -- to_bb, OOB -1
  c : Int   -- aux, OOB 0
  deriving Repr, DecidableEq

/-- Bounds-checked fail-closed projection for `HirStmtView`. -/
def projectHirStmtView (arena : HirCfgArena) (idx : Nat) : HirStmtView :=
  match arena.stmts[idx]? with
  | some e =>
      { valid := true
        kind := e.kind
        a := e.a
        b := e.b
        c := e.c
        extra := e.extra }
  | none =>
      { valid := false
        kind := -1
        a := -1
        b := -1
        c := -1
        extra := -1 }

/-- Bounds-checked fail-closed projection for `HirBbSealView`. -/
def projectHirBbSealView (arena : HirCfgArena) (idx : Nat) : HirBbSealView :=
  match arena.bbSeals[idx]? with
  | some e =>
      { valid := true
        tag := e.tag
        a := e.a
        b := e.b
        c := e.c }
  | none =>
      { valid := false
        tag := -1
        a := -1
        b := -1
        c := -1 }

/-- Bounds-checked fail-closed projection for `HirEdgeView`. -/
def projectHirEdgeView (arena : HirCfgArena) (idx : Nat) : HirEdgeView :=
  match arena.edges[idx]? with
  | some e =>
      { valid := true
        tag := e.tag
        a := e.a
        b := e.b
        c := e.c }
  | none =>
      { valid := false
        tag := -1
        a := -1
        b := -1
        c := 0 }

/-- Append a statement entry to `arena.stmts`. -/
def appendHirStmt (arena : HirCfgArena) (entry : HirStmtEntry) : HirCfgArena :=
  { arena with stmts := arena.stmts ++ [entry] }

/-- Append a sealed basic-block entry to `arena.bbSeals`. -/
def appendHirBbSeal (arena : HirCfgArena) (entry : HirBbSealEntry) : HirCfgArena :=
  { arena with bbSeals := arena.bbSeals ++ [entry] }

/-- Append a CFG edge entry to `arena.edges`. -/
def appendHirEdge (arena : HirCfgArena) (entry : HirEdgeEntry) : HirCfgArena :=
  { arena with edges := arena.edges ++ [entry] }

/-- 1a. Bounds-checked projection soundness for `HirStmtView`. -/
theorem projectHirStmtView_valid_iff (arena : HirCfgArena) (idx : Nat) :
    (projectHirStmtView arena idx).valid = true ↔ idx < arena.stmts.length := by
  unfold projectHirStmtView
  cases h : arena.stmts[idx]? with
  | some e =>
      have hlt : idx < arena.stmts.length := (List.getElem?_eq_some_iff.mp h).1
      exact ⟨fun _ => hlt, fun _ => rfl⟩
  | none =>
      have hge : ¬ idx < arena.stmts.length :=
        Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp h)
      exact ⟨fun hv => Bool.noConfusion hv, fun hlt => False.elim (hge hlt)⟩

/-- 1b. Fail-closed OOB sentinel theorem for `HirStmtView`. -/
theorem projectHirStmtView_oob_sentinel (arena : HirCfgArena) (idx : Nat)
    (hOob : ¬ idx < arena.stmts.length) :
    projectHirStmtView arena idx =
      { valid := false, kind := -1, a := -1, b := -1, c := -1, extra := -1 } := by
  unfold projectHirStmtView
  have hNone : arena.stmts[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hOob)
  simp [hNone]

/-- 1c. Bounds-checked projection soundness for `HirBbSealView`. -/
theorem projectHirBbSealView_valid_iff (arena : HirCfgArena) (idx : Nat) :
    (projectHirBbSealView arena idx).valid = true ↔ idx < arena.bbSeals.length := by
  unfold projectHirBbSealView
  cases h : arena.bbSeals[idx]? with
  | some e =>
      have hlt : idx < arena.bbSeals.length := (List.getElem?_eq_some_iff.mp h).1
      exact ⟨fun _ => hlt, fun _ => rfl⟩
  | none =>
      have hge : ¬ idx < arena.bbSeals.length :=
        Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp h)
      exact ⟨fun hv => Bool.noConfusion hv, fun hlt => False.elim (hge hlt)⟩

/-- 1d. Fail-closed OOB sentinel theorem for `HirBbSealView`. -/
theorem projectHirBbSealView_oob_sentinel (arena : HirCfgArena) (idx : Nat)
    (hOob : ¬ idx < arena.bbSeals.length) :
    projectHirBbSealView arena idx =
      { valid := false, tag := -1, a := -1, b := -1, c := -1 } := by
  unfold projectHirBbSealView
  have hNone : arena.bbSeals[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hOob)
  simp [hNone]

/-- 1e. Bounds-checked projection soundness for `HirEdgeView`. -/
theorem projectHirEdgeView_valid_iff (arena : HirCfgArena) (idx : Nat) :
    (projectHirEdgeView arena idx).valid = true ↔ idx < arena.edges.length := by
  unfold projectHirEdgeView
  cases h : arena.edges[idx]? with
  | some e =>
      have hlt : idx < arena.edges.length := (List.getElem?_eq_some_iff.mp h).1
      exact ⟨fun _ => hlt, fun _ => rfl⟩
  | none =>
      have hge : ¬ idx < arena.edges.length :=
        Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp h)
      exact ⟨fun hv => Bool.noConfusion hv, fun hlt => False.elim (hge hlt)⟩

/-- 1f. Fail-closed OOB sentinel theorem for `HirEdgeView`. -/
theorem projectHirEdgeView_oob_sentinel (arena : HirCfgArena) (idx : Nat)
    (hOob : ¬ idx < arena.edges.length) :
    projectHirEdgeView arena idx =
      { valid := false, tag := -1, a := -1, b := -1, c := 0 } := by
  unfold projectHirEdgeView
  have hNone : arena.edges[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hOob)
  simp [hNone]

/-- 2a. Cross-table non-interference: appending to `edges` never changes `projectHirStmtView`. -/
theorem projectHirStmtView_appendEdge_invariant (arena : HirCfgArena) (e : HirEdgeEntry) (idx : Nat) :
    projectHirStmtView (appendHirEdge arena e) idx = projectHirStmtView arena idx := rfl

/-- 2b. Cross-table non-interference: appending to `bbSeals` never changes `projectHirStmtView`. -/
theorem projectHirStmtView_appendBbSeal_invariant (arena : HirCfgArena) (b : HirBbSealEntry) (idx : Nat) :
    projectHirStmtView (appendHirBbSeal arena b) idx = projectHirStmtView arena idx := rfl

/-- 2c. Cross-table non-interference: appending to `stmts` never changes `projectHirEdgeView`. -/
theorem projectHirEdgeView_appendStmt_invariant (arena : HirCfgArena) (s : HirStmtEntry) (idx : Nat) :
    projectHirEdgeView (appendHirStmt arena s) idx = projectHirEdgeView arena idx := rfl

/-- 2d. Cross-table non-interference: appending to `stmts` never changes `projectHirBbSealView`. -/
theorem projectHirBbSealView_appendStmt_invariant (arena : HirCfgArena) (s : HirStmtEntry) (idx : Nat) :
    projectHirBbSealView (appendHirStmt arena s) idx = projectHirBbSealView arena idx := rfl

/-- 3a. Monotonic append stability for `HirStmtView`. -/
theorem projectHirStmtView_appendStmt_stable (arena : HirCfgArena) (s : HirStmtEntry) (idx : Nat)
    (hValid : (projectHirStmtView arena idx).valid = true) :
    projectHirStmtView (appendHirStmt arena s) idx = projectHirStmtView arena idx := by
  have hlt : idx < arena.stmts.length := (projectHirStmtView_valid_iff arena idx).mp hValid
  unfold projectHirStmtView appendHirStmt
  simp [List.getElem?_append_left hlt]

/-- 3b. Monotonic append stability for `HirBbSealView`. -/
theorem projectHirBbSealView_appendBbSeal_stable (arena : HirCfgArena) (b : HirBbSealEntry) (idx : Nat)
    (hValid : (projectHirBbSealView arena idx).valid = true) :
    projectHirBbSealView (appendHirBbSeal arena b) idx = projectHirBbSealView arena idx := by
  have hlt : idx < arena.bbSeals.length := (projectHirBbSealView_valid_iff arena idx).mp hValid
  unfold projectHirBbSealView appendHirBbSeal
  simp [List.getElem?_append_left hlt]

/-- 3c. Monotonic append stability for `HirEdgeView`. -/
theorem projectHirEdgeView_appendEdge_stable (arena : HirCfgArena) (e : HirEdgeEntry) (idx : Nat)
    (hValid : (projectHirEdgeView arena idx).valid = true) :
    projectHirEdgeView (appendHirEdge arena e) idx = projectHirEdgeView arena idx := by
  have hlt : idx < arena.edges.length := (projectHirEdgeView_valid_iff arena idx).mp hValid
  unfold projectHirEdgeView appendHirEdge
  simp [List.getElem?_append_left hlt]

/-- Sealed-block well-formedness: every sealed basic block entry has a valid projection,
in-bounds statement span `0 ≤ a ≤ b ≤ stmts.length`, and a valid `CFG_TERM_*` (`1..7`)
terminator classification `classifyCfgTermTag c`. -/
def SealedBlocksWellFormed (arena : HirCfgArena) : Prop :=
  ∀ i : Nat, i < arena.bbSeals.length →
    let sv := projectHirBbSealView arena i
    sv.valid = true ∧
    0 ≤ sv.a ∧
    sv.a ≤ sv.b ∧
    sv.b ≤ Int.ofNat arena.stmts.length ∧
    (classifyCfgTermTag sv.c).isTerminator = true

/-- Decidable Boolean checker matching `SealedBlocksWellFormed` for a single seal entry. -/
def checkSealedBlockEntry (arena : HirCfgArena) (se : HirBbSealEntry) : Bool :=
  (0 ≤ se.a) &&
  (se.a ≤ se.b) &&
  (se.b ≤ Int.ofNat arena.stmts.length) &&
  (classifyCfgTermTag se.c).isTerminator

/-- Decidable Boolean checker over all sealed basic blocks in `arena`. -/
def sealedBlocksWellFormedBool (arena : HirCfgArena) : Bool :=
  arena.bbSeals.all (checkSealedBlockEntry arena)

/-- 4a. Appending a new statement preserves `SealedBlocksWellFormed`. -/
theorem sealedBlocksWellFormed_appendStmt (arena : HirCfgArena) (s : HirStmtEntry)
    (hWF : SealedBlocksWellFormed arena) :
    SealedBlocksWellFormed (appendHirStmt arena s) := by
  intro i hi
  have hi' : i < arena.bbSeals.length := hi
  have hPrev := hWF i hi'
  rcases hPrev with ⟨hSvValid, hNonNeg, hSpan, hEndLe, hIsTerm⟩
  have hSvEq : projectHirBbSealView (appendHirStmt arena s) i = projectHirBbSealView arena i :=
    projectHirBbSealView_appendStmt_invariant arena s i
  have hEndLe' : (projectHirBbSealView arena i).b ≤ Int.ofNat (appendHirStmt arena s).stmts.length := by
    simp only [appendHirStmt, List.length_append, List.length_singleton]
    exact Int.le_trans hEndLe (Int.ofNat_le.mpr (Nat.le_succ _))
  simp only [hSvEq]
  exact ⟨hSvValid, hNonNeg, hSpan, hEndLe', hIsTerm⟩

/-- 4b. Appending a new edge preserves `SealedBlocksWellFormed`. -/
theorem sealedBlocksWellFormed_appendEdge (arena : HirCfgArena) (e : HirEdgeEntry)
    (hWF : SealedBlocksWellFormed arena) :
    SealedBlocksWellFormed (appendHirEdge arena e) := by
  intro i hi
  exact hWF i hi

/-- Sample HIR CFG arena used by kernel-checked `decide` witnesses. -/
def sampleHirCfgArena : HirCfgArena :=
  { stmts :=
      [ { kind := 1, a := 0, b := 10, c := 0, extra := 0 } -- HIR_STMT_DECL
      , { kind := 6, a := 10, b := 1, c := 2, extra := 0 } -- HIR_STMT_COND
      , { kind := 7, a := 10, b := 0, c := 0, extra := 0 } ] -- HIR_STMT_RETURN
    bbSeals :=
      [ { tag := 0, a := 0, b := 2, c := 2 } -- bb_id=0, [0..2), CFG_TERM_BRANCH
      , { tag := 1, a := 2, b := 3, c := 4 } ] -- bb_id=1, [2..3), CFG_TERM_RETURN
    edges :=
      [ { tag := 2, a := 0, b := 1, c := 0 } ] } -- CFG_EDGE_TRUE

/-- 5a. Kernel-checked witness: 1:1 `HIR_STMT_*`, `CFG_TERM_*`, and `CFG_EDGE_*` classifications. -/
theorem hirCfg_tag_classification_witness :
    classifyHirStmtTag 1 = .decl ∧
    classifyHirStmtTag 7 = .ret ∧
    classifyHirStmtTag 0 = .invalid ∧
    classifyCfgTermTag 1 = .jump ∧
    classifyCfgTermTag 2 = .branch ∧
    classifyCfgTermTag 3 = .switch ∧
    classifyCfgTermTag 4 = .ret ∧
    classifyCfgTermTag 5 = .brk ∧
    classifyCfgTermTag 6 = .cont ∧
    classifyCfgTermTag 7 = .unreachable ∧
    classifyCfgTermTag 0 = .nonTerm ∧
    classifyCfgTermTag 8 = .nonTerm ∧
    classifyCfgEdgeTag 1 = .fallthrough ∧
    classifyCfgEdgeTag 2 = .trueEdge ∧
    classifyCfgEdgeTag 3 = .falseEdge ∧
    classifyCfgEdgeTag 4 = .switchArm ∧
    classifyCfgEdgeTag 5 = .back ∧
    classifyCfgEdgeTag 6 = .brk ∧
    classifyCfgEdgeTag 7 = .cont ∧
    classifyCfgEdgeTag 0 = .invalid := by
  decide

/-- 5b. Kernel-checked witness: valid projections across all three HIR CFG views. -/
theorem hirCfg_valid_projections_witness :
    projectHirStmtView sampleHirCfgArena 1 =
      { valid := true, kind := 6, a := 10, b := 1, c := 2, extra := 0 } ∧
    projectHirBbSealView sampleHirCfgArena 0 =
      { valid := true, tag := 0, a := 0, b := 2, c := 2 } ∧
    projectHirEdgeView sampleHirCfgArena 0 =
      { valid := true, tag := 2, a := 0, b := 1, c := 0 } := by
  decide

/-- 5c. Kernel-checked witness: fail-closed `-1`/`0` sentinels on OOB indices. -/
theorem hirCfg_oob_sentinels_witness :
    projectHirStmtView sampleHirCfgArena 9 =
      { valid := false, kind := -1, a := -1, b := -1, c := -1, extra := -1 } ∧
    projectHirBbSealView sampleHirCfgArena 9 =
      { valid := false, tag := -1, a := -1, b := -1, c := -1 } ∧
    projectHirEdgeView sampleHirCfgArena 9 =
      { valid := false, tag := -1, a := -1, b := -1, c := 0 } := by
  decide

/-- 5d. Kernel-checked witness: cross-table non-interference and sealed-block
well-formedness preservation after appending a statement and an edge. -/
theorem hirCfg_noninterference_and_wf_witness :
    let sNew : HirStmtEntry := { kind := 2, a := 1, b := 2, c := 0, extra := 0 }
    let eNew : HirEdgeEntry := { tag := 3, a := 0, b := 2, c := 0 }
    let a1 := appendHirStmt sampleHirCfgArena sNew
    let a2 := appendHirEdge a1 eNew
    sealedBlocksWellFormedBool sampleHirCfgArena = true ∧
    sealedBlocksWellFormedBool a1 = true ∧
    sealedBlocksWellFormedBool a2 = true ∧
    projectHirBbSealView a1 0 = projectHirBbSealView sampleHirCfgArena 0 ∧
    projectHirEdgeView a1 0 = projectHirEdgeView sampleHirCfgArena 0 ∧
    projectHirStmtView a2 1 = projectHirStmtView sampleHirCfgArena 1 := by
  decide

/-! ## Read-Only HIR Symbol View (`HirSymView`)

1:1 Lean 4 model and bounds-checked projection theorems matching Stage-1 `hir_cfg.fmx`
and `scripts/ir_contract_snapshot.json` field-for-field and sentinel-for-sentinel.
Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

/-- Entry in the HIR symbol table (`syms`), aligned 1:1 with `HirSymView`. -/
structure HirSymEntry where
  name_tok : Int
  ty_kind : Int
  ty_tok : Int
  flags : Int
  scope_depth : Int
  buf_len : Int
  buf_slot : Int
  decl_tok : Int
  deriving Repr, DecidableEq

/-- Bounds-checked read-only view matching Stage-1 `HirSymView` 1:1.
Fail-closed sentinels on OOB: `valid = false`, `flags = 0`, all other integer fields `-1`. -/
structure HirSymView where
  valid : Bool
  name_tok : Int
  ty_kind : Int
  ty_tok : Int
  flags : Int
  scope_depth : Int
  buf_len : Int
  buf_slot : Int
  decl_tok : Int
  deriving Repr, DecidableEq

/-- Fail-closed sentinel `HirSymView` returned for out-of-bounds symbol handles. -/
def hirSymViewOob : HirSymView :=
  { valid := false
    name_tok := -1
    ty_kind := -1
    ty_tok := -1
    flags := 0
    scope_depth := -1
    buf_len := -1
    buf_slot := -1
    decl_tok := -1 }

/-- Bounds-checked fail-closed projection for `HirSymView`. -/
def projectHirSymView (syms : List HirSymEntry) (idx : Nat) : HirSymView :=
  match syms[idx]? with
  | some e =>
      { valid := true
        name_tok := e.name_tok
        ty_kind := e.ty_kind
        ty_tok := e.ty_tok
        flags := e.flags
        scope_depth := e.scope_depth
        buf_len := e.buf_len
        buf_slot := e.buf_slot
        decl_tok := e.decl_tok }
  | none =>
      { valid := false
        name_tok := -1
        ty_kind := -1
        ty_tok := -1
        flags := 0
        scope_depth := -1
        buf_len := -1
        buf_slot := -1
        decl_tok := -1 }

/-- Bounds-checked projection soundness for `HirSymView`. -/
theorem hirSymView_valid_iff (syms : List HirSymEntry) (idx : Nat) :
    (projectHirSymView syms idx).valid = true ↔ idx < syms.length := by
  unfold projectHirSymView
  cases h : syms[idx]? with
  | some e =>
      have hlt : idx < syms.length := (List.getElem?_eq_some_iff.mp h).1
      exact ⟨fun _ => hlt, fun _ => rfl⟩
  | none =>
      have hge : ¬ idx < syms.length :=
        Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp h)
      exact ⟨fun hv => Bool.noConfusion hv, fun hlt => False.elim (hge hlt)⟩

/-- In-bounds `projectHirSymView` matches every field of `syms[idx]`. -/
theorem hirSymView_in_bounds_valid (syms : List HirSymEntry) (idx : Nat)
    (h : idx < syms.length) :
    let v := projectHirSymView syms idx
    let e := syms[idx]
    v.valid = true ∧
    v.name_tok = e.name_tok ∧
    v.ty_kind = e.ty_kind ∧
    v.ty_tok = e.ty_tok ∧
    v.flags = e.flags ∧
    v.scope_depth = e.scope_depth ∧
    v.buf_len = e.buf_len ∧
    v.buf_slot = e.buf_slot ∧
    v.decl_tok = e.decl_tok := by
  unfold projectHirSymView
  simp [List.getElem?_eq_getElem h]

/-- Fail-closed OOB sentinel theorem for `HirSymView`. -/
theorem hirSymView_oob_fail_closed (syms : List HirSymEntry) (idx : Nat)
    (hOob : ¬ idx < syms.length) :
    projectHirSymView syms idx = hirSymViewOob := by
  unfold projectHirSymView hirSymViewOob
  have hNone : syms[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hOob)
  simp [hNone]

/-- Witness: in-bounds and OOB `HirSymView` projections match Stage-1 contract 1:1. -/
theorem witness_hir_sym_view :
    let syms : List HirSymEntry :=
      [{ name_tok := 10
         ty_kind := 2
         ty_tok := 11
         flags := 1
         scope_depth := 0
         buf_len := -1
         buf_slot := -1
         decl_tok := 9 }]
    projectHirSymView syms 0 =
      { valid := true
        name_tok := 10
        ty_kind := 2
        ty_tok := 11
        flags := 1
        scope_depth := 0
        buf_len := -1
        buf_slot := -1
        decl_tok := 9 } ∧
    projectHirSymView syms 1 = hirSymViewOob := by
  decide

end FermixFormal.VerifiedLowering
