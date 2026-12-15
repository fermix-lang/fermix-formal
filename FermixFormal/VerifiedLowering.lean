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

end FermixFormal.VerifiedLowering
