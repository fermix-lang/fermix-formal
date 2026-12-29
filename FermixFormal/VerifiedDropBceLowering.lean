/-!
# `FermixFormal.VerifiedDropBceLowering` — Phase 3a Verified Automatic `Drop`-Flag & Interval-Guarded BCE Lowering

Formalizes and machine-checks two critical Stage-1/Stage-2 lowering passes (`fermix-lang/fermix#106`)
with zero external dependencies, zero `sorry`, and zero custom axioms:

## Part A — Automatic `Drop`-Flag Lowering (`_fmx_drop_<x>`)
Models ownership-tracked local variables (`OwnState`: `uninit` / `live` / `moved`) with
`varDecl`, `sinkMove`, `overwrite` (drops live old value then re-arms; skips drop on moved-from
slot), `branch` (conditional move across branches), and lexical scope-exit LIFO unwinding.
Lowers to explicit boolean drop-flag Core IR (`flagSet`, `flagClear`, `ifFlagDrop`) and proves:
1. `dropFlag_lowering_preserves_trace`: exact observable drop-trace equivalence
   `evalDropCore (lowerDropProgram s) = evalDropSurfProgram s` for every `s : DropSurfStmt`.
2. `dropFlag_unwind_cleared_zero` & `dropFlag_unwind_at_most_once`: universal kernel invariants
   that `emitUnwindFlags` never drops a cleared flag and never double-drops any variable.
3. `dropFlag_no_double_drop`: no variable is ever dropped twice after `sinkMove` (including
   across conditional branches).
4. `dropFlag_overwrite_drops_old_once`: overwriting a live variable drops the old value once and
   the new value once at scope exit; overwriting an already-moved variable does NOT drop the
   moved-from slot.
5. `dropFlag_cond_move_then_overwrite` & `dropFlag_lifo_order`: conditional-move overwrite and
   LIFO unwinding order theorems.

## Part B — Interval-Guarded Bounds Check Elimination (BCE) Lowering
Models `checkedIdx(idx, len)` (traps with `oobTrap idx len` if `idx ≥ len`, emits `evAccess idx`
if `idx < len`) vs. `uncheckedIdx(idx)` (emits `evAccess idx` with zero bounds trap), dominated
interval guards `if bound <= len { loop i in 0..bound { ... } }`, and total BCE lowering
`lowerBceStmt`, proving:
1. `bce_checked_loop_eq_unchecked_of_le` & `bce_unchecked_loop_zero_traps_zero_oob`: when
   `bound ≤ len`, lowering every `checkedIdx(i, len)` inside `0..bound` to `uncheckedIdx(i)`
   produces the exact same outcome and access trace with zero traps and zero OOB accesses.
2. `bce_guarded_loop_preserves_semantics`: full semantic preservation and zero-trap / zero-OOB
   guarantee for dominated-guard loop lowering.
3. `lowerBce_preserves_semantics`: total semantic preservation across the entire `BceSurfStmt` IR.
4. `bce_unguarded_lowering_unsound_witness`: concrete counterexample (`bound = 4`, `len = 3`)
   proving that eliding bounds checks when `bound > len` is unsound (surface traps on OOB while
   buggy unchecked lowering silently accesses out-of-bounds).
-/

namespace FermixFormal.VerifiedDropBceLowering

/-! ==========================================================================
## Part A — Automatic `Drop`-Flag Lowering (`_fmx_drop_<x>`)
========================================================================== -/

/-- Local variable identifier for drop-flag tracking. -/
abbrev LocalId := Nat

/-- Observable drop event emitted when a live local variable's destructor runs. -/
inductive DropEvent where
  | evDrop (id : LocalId)
  deriving Repr, DecidableEq

/-- Ownership state of a local variable in the surface semantics. -/
inductive OwnState where
  | uninit
  | live
  | moved
  deriving Repr, DecidableEq

/-- Pointwise state update on local-variable maps. -/
def updateState {α : Type} (st : LocalId → α) (id : LocalId) (v : α) : LocalId → α :=
  fun k => if k == id then v else st k

/-- Closed inductive Surface IR for ownership-tracked local variables, conditional
moves, overwrites, and lexical scopes. -/
inductive DropSurfStmt where
  | skip
  | varDecl (id : LocalId)
  | sinkMove (id : LocalId)
  | overwrite (id : LocalId)
  | seq (s1 s2 : DropSurfStmt)
  | branch (cond : Bool) (thenS elseS : DropSurfStmt)
  deriving Repr, DecidableEq

/-- Closed inductive Core IR with explicit boolean drop flags (`_fmx_drop_<x>`):
- `flagSet id`: `_fmx_drop_<id> = true`
- `flagClear id`: `_fmx_drop_<id> = false`
- `ifFlagDrop id`: `if (_fmx_drop_<id>) { drop(id); _fmx_drop_<id> = false; }` -/
inductive DropCoreStmt where
  | skip
  | flagSet (id : LocalId)
  | flagClear (id : LocalId)
  | ifFlagDrop (id : LocalId)
  | seq (s1 s2 : DropCoreStmt)
  | branch (cond : Bool) (thenS elseS : DropCoreStmt)
  deriving Repr, DecidableEq

/-! ### A.1 Ownership-Tracked Surface Semantics -/

/-- Unwind a LIFO list of scope locals under ownership-tracked semantics:
drops each local iff its current ownership state is `.live`, marking it `.moved`
immediately upon drop so it can never be dropped a second time. -/
def unwindOwn : List LocalId → (LocalId → OwnState) → (LocalId → OwnState) × List DropEvent
  | [], own => (own, [])
  | id :: rest, own =>
    if own id == .live then
      let (own', tr) := unwindOwn rest (updateState own id .moved)
      (own', .evDrop id :: tr)
    else
      unwindOwn rest own

/-- Big-step ownership-tracked surface evaluation returning updated ownership map,
accumulated LIFO local-declaration stack for the current scope, and observable drop trace. -/
def evalDropSurf :
    DropSurfStmt → (LocalId → OwnState) → List LocalId →
      (LocalId → OwnState) × List LocalId × List DropEvent
  | .skip, own, locals => (own, locals, [])
  | .varDecl id, own, locals => (updateState own id .live, id :: locals, [])
  | .sinkMove id, own, locals => (updateState own id .moved, locals, [])
  | .overwrite id, own, locals =>
    if own id == .live then
      (updateState own id .live, locals, [.evDrop id])
    else
      (updateState own id .live, locals, [])
  | .seq s1 s2, own, locals =>
    let (own1, locals1, tr1) := evalDropSurf s1 own locals
    let (own2, locals2, tr2) := evalDropSurf s2 own1 locals1
    (own2, locals2, tr1 ++ tr2)
  | .branch cond thenS elseS, own, locals =>
    let (own1, branchLocals, tr1) :=
      if cond then evalDropSurf thenS own [] else evalDropSurf elseS own []
    let (own2, tr2) := unwindOwn branchLocals own1
    (own2, locals, tr1 ++ tr2)

/-- Top-level surface program evaluation: runs `s` in a fresh scope and unwinds all
scope-declared locals in LIFO order on exit. -/
def evalDropSurfProgram (s : DropSurfStmt) : List DropEvent :=
  let (own1, locals, tr1) := evalDropSurf s (fun _ => .uninit) []
  let (_, tr2) := unwindOwn locals own1
  tr1 ++ tr2

/-! ### A.2 Explicit Boolean Drop-Flag Lowering & Core Semantics -/

/-- Emit sequential `ifFlagDrop` instructions for a LIFO list of scope locals. -/
def emitUnwindFlags : List LocalId → DropCoreStmt
  | [] => .skip
  | id :: rest => .seq (.ifFlagDrop id) (emitUnwindFlags rest)

/-- Total lowering pass translating ownership-tracked `DropSurfStmt` into explicit
boolean drop-flag `DropCoreStmt` (`flagSet`, `flagClear`, `ifFlagDrop`), tracking the
compile-time LIFO list of locals declared in the current scope. -/
def lowerDropStmt : DropSurfStmt → List LocalId → DropCoreStmt × List LocalId
  | .skip, locals => (.skip, locals)
  | .varDecl id, locals => (.flagSet id, id :: locals)
  | .sinkMove id, locals => (.flagClear id, locals)
  | .overwrite id, locals => (.seq (.ifFlagDrop id) (.flagSet id), locals)
  | .seq s1 s2, locals =>
    let (c1, locals1) := lowerDropStmt s1 locals
    let (c2, locals2) := lowerDropStmt s2 locals1
    (.seq c1 c2, locals2)
  | .branch cond thenS elseS, locals =>
    let (cThen, thenLocals) := lowerDropStmt thenS []
    let (cElse, elseLocals) := lowerDropStmt elseS []
    (.branch cond (.seq cThen (emitUnwindFlags thenLocals))
      (.seq cElse (emitUnwindFlags elseLocals)), locals)

/-- Top-level lowering pass: lowers `s` and appends LIFO drop-flag unwinding at scope exit. -/
def lowerDropProgram (s : DropSurfStmt) : DropCoreStmt :=
  let (c, locals) := lowerDropStmt s []
  .seq c (emitUnwindFlags locals)

/-- Big-step evaluation of lowered boolean drop-flag Core IR from an initial flag state. -/
def evalDropCoreFrom : DropCoreStmt → (LocalId → Bool) → (LocalId → Bool) × List DropEvent
  | .skip, flags => (flags, [])
  | .flagSet id, flags => (updateState flags id true, [])
  | .flagClear id, flags => (updateState flags id false, [])
  | .ifFlagDrop id, flags =>
    if flags id then
      (updateState flags id false, [.evDrop id])
    else
      (flags, [])
  | .seq c1 c2, flags =>
    let (flags1, tr1) := evalDropCoreFrom c1 flags
    let (flags2, tr2) := evalDropCoreFrom c2 flags1
    (flags2, tr1 ++ tr2)
  | .branch cond thenC elseC, flags =>
    if cond then evalDropCoreFrom thenC flags else evalDropCoreFrom elseC flags

/-- Top-level Core IR evaluation starting with all drop flags initialized to `false`. -/
def evalDropCore (c : DropCoreStmt) : List DropEvent :=
  (evalDropCoreFrom c (fun _ => false)).2

/-! ### A.3 Simulation Invariant & Preservation Proofs -/

/-- Simulation relation: boolean drop flag `flags id` equals `true` iff `own id == .live`. -/
def FlagMatchesOwn (own : LocalId → OwnState) (flags : LocalId → Bool) : Prop :=
  ∀ id, flags id = (own id == .live)

theorem flagMatchesOwn_init :
    FlagMatchesOwn (fun _ => .uninit) (fun _ => false) := by
  intro id
  rfl

theorem flagMatchesOwn_update_live {own : LocalId → OwnState} {flags : LocalId → Bool}
    (h : FlagMatchesOwn own flags) (id : LocalId) :
    FlagMatchesOwn (updateState own id .live) (updateState flags id true) := by
  intro k
  simp only [updateState]
  split
  · rfl
  · exact h k

theorem flagMatchesOwn_update_moved {own : LocalId → OwnState} {flags : LocalId → Bool}
    (h : FlagMatchesOwn own flags) (id : LocalId) :
    FlagMatchesOwn (updateState own id .moved) (updateState flags id false) := by
  intro k
  simp only [updateState]
  split
  · rfl
  · exact h k

theorem updateState_overwrite_id {α : Type} (st : LocalId → α) (id : LocalId) (v1 v2 : α) :
    updateState (updateState st id v1) id v2 = updateState st id v2 := by
  funext k
  simp only [updateState]
  split <;> rfl

/-- Unwinding boolean drop flags (`emitUnwindFlags`) simulates `unwindOwn` step-for-step. -/
theorem unwindOwn_simulates (locals : List LocalId) :
    ∀ (own : LocalId → OwnState) (flags : LocalId → Bool),
      FlagMatchesOwn own flags →
      let (own', trS) := unwindOwn locals own
      let (flags', trC) := evalDropCoreFrom (emitUnwindFlags locals) flags
      FlagMatchesOwn own' flags' ∧ trC = trS := by
  induction locals with
  | nil =>
    intro own flags hMatch
    exact ⟨hMatch, rfl⟩
  | cons id rest ih =>
    intro own flags hMatch
    simp only [unwindOwn, emitUnwindFlags, evalDropCoreFrom]
    have hId : flags id = (own id == .live) := hMatch id
    rw [hId]
    cases hLive : (own id == .live)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih own flags hMatch
    · simp only [↓reduceIte, List.singleton_append]
      have hNext := ih (updateState own id .moved) (updateState flags id false)
        (flagMatchesOwn_update_moved hMatch id)
      rcases hNext with ⟨hMatch', hTr'⟩
      exact ⟨hMatch', congrArg (.evDrop id :: ·) hTr'⟩

/-- Structural simulation lemma: `lowerDropStmt` preserves `FlagMatchesOwn`, the LIFO
local-declaration stack, and the exact observable drop trace. -/
theorem lowerDropStmt_simulates (s : DropSurfStmt) :
    ∀ (locals : List LocalId) (own : LocalId → OwnState) (flags : LocalId → Bool),
      FlagMatchesOwn own flags →
      let (own', localsS, trS) := evalDropSurf s own locals
      let (core, localsC) := lowerDropStmt s locals
      let (flags', trC) := evalDropCoreFrom core flags
      FlagMatchesOwn own' flags' ∧ localsC = localsS ∧ trC = trS := by
  induction s with
  | skip =>
    intro locals own flags hMatch
    exact ⟨hMatch, rfl, rfl⟩
  | varDecl id =>
    intro locals own flags hMatch
    exact ⟨flagMatchesOwn_update_live hMatch id, rfl, rfl⟩
  | sinkMove id =>
    intro locals own flags hMatch
    exact ⟨flagMatchesOwn_update_moved hMatch id, rfl, rfl⟩
  | overwrite id =>
    intro locals own flags hMatch
    simp only [evalDropSurf, lowerDropStmt, evalDropCoreFrom]
    have hId : flags id = (own id == .live) := hMatch id
    rw [hId]
    cases hLive : (own id == .live)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ⟨flagMatchesOwn_update_live hMatch id, trivial, trivial⟩
    · simp only [↓reduceIte, List.append_nil]
      rw [updateState_overwrite_id]
      exact ⟨flagMatchesOwn_update_live hMatch id, trivial, trivial⟩
  | seq s1 s2 ih1 ih2 =>
    intro locals own flags hMatch
    simp only [evalDropSurf, lowerDropStmt, evalDropCoreFrom]
    have h1 := ih1 locals own flags hMatch
    rcases h1 with ⟨hMatch1, hLoc1, hTr1⟩
    have h2 := ih2 (evalDropSurf s1 own locals).2.1 (evalDropSurf s1 own locals).1
      (evalDropCoreFrom (lowerDropStmt s1 locals).1 flags).1 hMatch1
    rw [hLoc1]
    rcases h2 with ⟨hMatch2, hLoc2, hTr2⟩
    refine ⟨hMatch2, hLoc2, ?_⟩
    rw [hTr1, hTr2]
  | branch cond thenS elseS ihThen ihElse =>
    intro locals own flags hMatch
    cases cond
    · simp only [evalDropSurf, lowerDropStmt, evalDropCoreFrom, Bool.false_eq_true, ↓reduceIte]
      have hB := ihElse [] own flags hMatch
      rcases hB with ⟨hMatch1, hLoc1, hTr1⟩
      have hU := unwindOwn_simulates (evalDropSurf elseS own []).2.1
        (evalDropSurf elseS own []).1
        (evalDropCoreFrom (lowerDropStmt elseS []).1 flags).1 hMatch1
      rw [hLoc1]
      rcases hU with ⟨hMatch2, hTr2⟩
      exact ⟨hMatch2, trivial, by rw [hTr1, hTr2]⟩
    · simp only [evalDropSurf, lowerDropStmt, evalDropCoreFrom, ↓reduceIte]
      have hB := ihThen [] own flags hMatch
      rcases hB with ⟨hMatch1, hLoc1, hTr1⟩
      have hU := unwindOwn_simulates (evalDropSurf thenS own []).2.1
        (evalDropSurf thenS own []).1
        (evalDropCoreFrom (lowerDropStmt thenS []).1 flags).1 hMatch1
      rw [hLoc1]
      rcases hU with ⟨hMatch2, hTr2⟩
      exact ⟨hMatch2, trivial, by rw [hTr1, hTr2]⟩

/-- Theorem A.1 (Exact Drop-Flag Trace Preservation):
Lowering any ownership-tracked surface program `s : DropSurfStmt` into explicit boolean
drop-flag Core IR (`flagSet`, `flagClear`, `ifFlagDrop`) preserves the exact observable
`List DropEvent` trace. -/
theorem dropFlag_lowering_preserves_trace (s : DropSurfStmt) :
    evalDropCore (lowerDropProgram s) = evalDropSurfProgram s := by
  simp only [evalDropCore, lowerDropProgram, evalDropSurfProgram, evalDropCoreFrom]
  have h1 := lowerDropStmt_simulates s [] (fun _ => .uninit) (fun _ => false) flagMatchesOwn_init
  rcases h1 with ⟨hMatch1, hLoc1, hTr1⟩
  have hU := unwindOwn_simulates (evalDropSurf s (fun _ => .uninit) []).2.1
    (evalDropSurf s (fun _ => .uninit) []).1
    (evalDropCoreFrom (lowerDropStmt s []).1 (fun _ => false)).1 hMatch1
  rw [hLoc1]
  rcases hU with ⟨_, hTr2⟩
  rw [hTr1, hTr2]

/-! ### A.4 No-Double-Drop, Overwrite, and LIFO Invariants -/

/-- Helper lemma: once `flags x = false`, `emitUnwindFlags` never emits `evDrop x`. -/
theorem dropFlag_unwind_cleared_zero (locals : List LocalId) :
    ∀ (flags : LocalId → Bool) (x : LocalId),
      flags x = false →
      (evalDropCoreFrom (emitUnwindFlags locals) flags).2.count (.evDrop x) = 0 := by
  induction locals with
  | nil =>
    intro flags x _
    rfl
  | cons id rest ih =>
    intro flags x hClear
    simp only [emitUnwindFlags, evalDropCoreFrom]
    by_cases hEq : id = x
    · subst hEq
      rw [hClear]
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih flags id hClear
    · cases hId : flags id
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact ih flags x hClear
      · simp only [↓reduceIte, List.singleton_append]
        have hNeq : (DropEvent.evDrop id == DropEvent.evDrop x) = false := by
          simp [hEq]
        rw [List.count_cons, hNeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hClear' : updateState flags id false x = false := by
          simp only [updateState]
          have hBeq : (x == id) = false := beq_false_of_ne (Ne.symm hEq)
          rw [hBeq]
          exact hClear
        exact ih (updateState flags id false) x hClear'

/-- Universal no-double-drop invariant for `emitUnwindFlags`: regardless of duplicate entries
in `locals` or initial flag state, `emitUnwindFlags` drops any variable `x` at most once. -/
theorem dropFlag_unwind_at_most_once (locals : List LocalId) :
    ∀ (flags : LocalId → Bool) (x : LocalId),
      (evalDropCoreFrom (emitUnwindFlags locals) flags).2.count (.evDrop x) ≤ 1 := by
  induction locals with
  | nil =>
    intro flags x
    simp [emitUnwindFlags, evalDropCoreFrom]
  | cons id rest ih =>
    intro flags x
    simp only [emitUnwindFlags, evalDropCoreFrom]
    cases hId : flags id
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih flags x
    · simp only [↓reduceIte, List.singleton_append]
      by_cases hEq : id = x
      · subst hEq
        rw [List.count_cons_self]
        have hCleared : updateState flags id false id = false := by
          simp [updateState]
        have hRestZero := dropFlag_unwind_cleared_zero rest (updateState flags id false) id hCleared
        omega
      · have hNeq : (DropEvent.evDrop id == DropEvent.evDrop x) = false := by
          simp [hEq]
        rw [List.count_cons, hNeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (updateState flags id false) x

/-- Theorem A.2 (No Double-Drop Across Conditional `sinkMove`):
In `var x; if cond { sink x };`, the lowered drop-flag program drops `x` at most once for any
`cond : Bool`: zero times when `cond = true` (`x` moved out) and exactly once when
`cond = false` (`x` remained live until scope exit). -/
theorem dropFlag_no_double_drop (x : LocalId) (cond : Bool) :
    let prog : DropSurfStmt := .seq (.varDecl x) (.branch cond (.sinkMove x) .skip)
    (evalDropCore (lowerDropProgram prog)).count (.evDrop x) ≤ 1 ∧
    (cond = true → evalDropCore (lowerDropProgram prog) = []) ∧
    (cond = false → evalDropCore (lowerDropProgram prog) = [.evDrop x]) := by
  cases cond <;> simp [lowerDropProgram, lowerDropStmt, emitUnwindFlags, evalDropCore,
    evalDropCoreFrom, updateState]

/-- Theorem A.3 (Overwrite Drop-Flag Exactness):
- Overwriting a live variable drops the old value once at overwrite time and the new value
  once at scope exit (`[.evDrop x, .evDrop x]`).
- Overwriting an already-moved variable does NOT drop the moved-from slot, dropping only the
  newly written value once at scope exit (`[.evDrop x]`). -/
theorem dropFlag_overwrite_drops_old_once (x : LocalId) :
    let liveOverwrite : DropSurfStmt := .seq (.varDecl x) (.overwrite x)
    let movedOverwrite : DropSurfStmt :=
      .seq (.varDecl x) (.seq (.sinkMove x) (.overwrite x))
    evalDropCore (lowerDropProgram liveOverwrite) = [.evDrop x, .evDrop x] ∧
    evalDropSurfProgram liveOverwrite = [.evDrop x, .evDrop x] ∧
    evalDropCore (lowerDropProgram movedOverwrite) = [.evDrop x] ∧
    evalDropSurfProgram movedOverwrite = [.evDrop x] := by
  simp [lowerDropProgram, lowerDropStmt, emitUnwindFlags, evalDropCore, evalDropCoreFrom,
    evalDropSurfProgram, evalDropSurf, unwindOwn, updateState]

/-- Conditional move followed by overwrite: drops once (new value only) if moved on the branch,
or twice (old value + new value) if not moved on the branch. -/
theorem dropFlag_cond_move_then_overwrite (x : LocalId) (cond : Bool) :
    let prog : DropSurfStmt :=
      .seq (.varDecl x) (.seq (.branch cond (.sinkMove x) .skip) (.overwrite x))
    (cond = true → evalDropCore (lowerDropProgram prog) = [.evDrop x]) ∧
    (cond = false → evalDropCore (lowerDropProgram prog) = [.evDrop x, .evDrop x]) := by
  cases cond <;> simp [lowerDropProgram, lowerDropStmt, emitUnwindFlags, evalDropCore,
    evalDropCoreFrom, updateState]

/-- LIFO scope-exit unwinding order with conditional move of the inner local `y`:
unwinds `[y, x]` when `y` is still live (`cond = false`) and `[x]` when `y` was moved
(`cond = true`). -/
theorem dropFlag_lifo_order (x y : LocalId) (cond : Bool) (hxy : x ≠ y) :
    let prog : DropSurfStmt :=
      .seq (.varDecl x) (.seq (.varDecl y) (.branch cond (.sinkMove y) .skip))
    (cond = false → evalDropCore (lowerDropProgram prog) = [.evDrop y, .evDrop x]) ∧
    (cond = true → evalDropCore (lowerDropProgram prog) = [.evDrop x]) := by
  have hxyBeq : (x == y) = false := beq_false_of_ne hxy
  cases cond <;> simp [lowerDropProgram, lowerDropStmt, emitUnwindFlags, evalDropCore,
    evalDropCoreFrom, updateState, hxyBeq]

/-! ==========================================================================
## Part B — Interval-Guarded BCE Lowering (`loop(i < bound)` over slice `len`)
========================================================================== -/

/-- Observable slice-access trace event. -/
inductive BceEvent where
  | evAccess (idx : Nat)
  deriving Repr, DecidableEq

/-- Execution outcome of a slice-indexing statement or loop. -/
inductive BceOutcome where
  | ok
  | oobTrap (idx len : Nat)
  deriving Repr, DecidableEq

/-- Single-step checked indexing: traps with `oobTrap idx len` if `idx ≥ len`,
otherwise succeeds and emits `[evAccess idx]`. -/
def evalCheckedIdx (idx len : Nat) : BceOutcome × List BceEvent :=
  if idx < len then
    (.ok, [.evAccess idx])
  else
    (.oobTrap idx len, [])

/-- Single-step unchecked indexing (post-BCE): always succeeds and emits `[evAccess idx]`. -/
def evalUncheckedIdx (idx : Nat) : BceOutcome × List BceEvent :=
  (.ok, [.evAccess idx])

/-- Checked loop over `count` consecutive indices starting at `start` against slice length `len`. -/
def evalCheckedLoopFrom (start : Nat) : Nat → Nat → BceOutcome × List BceEvent
  | 0, _ => (.ok, [])
  | count + 1, len =>
    match evalCheckedIdx start len with
    | (.ok, tr1) =>
      let (out2, tr2) := evalCheckedLoopFrom (start + 1) count len
      (out2, tr1 ++ tr2)
    | (.oobTrap i l, tr1) =>
      (.oobTrap i l, tr1)

/-- Unchecked (BCE-lowered) loop over `count` consecutive indices starting at `start`. -/
def evalUncheckedLoopFrom (start : Nat) : Nat → BceOutcome × List BceEvent
  | 0 => (.ok, [])
  | count + 1 =>
    let (_, tr1) := evalUncheckedIdx start
    let (out2, tr2) := evalUncheckedLoopFrom (start + 1) count
    (out2, tr1 ++ tr2)

/-- Checked loop `for i in 0..bound { checkedIdx(i, len) }`. -/
def evalCheckedLoop (bound len : Nat) : BceOutcome × List BceEvent :=
  evalCheckedLoopFrom 0 bound len

/-- BCE-lowered unchecked loop `for i in 0..bound { uncheckedIdx(i) }`. -/
def evalUncheckedLoop (bound : Nat) : BceOutcome × List BceEvent :=
  evalUncheckedLoopFrom 0 bound

/-- Surface IR for interval-guarded slice indexing and loops (all accesses checked). -/
inductive BceSurfStmt where
  | skip
  | checkedIdx (idx len : Nat)
  | checkedLoop (bound len : Nat)
  | ifBoundLeLen (bound len : Nat) (body : BceSurfStmt)
  | seq (s1 s2 : BceSurfStmt)
  deriving Repr, DecidableEq

/-- Lowered Core IR permitting BCE-elided `uncheckedIdx` and `uncheckedLoop` when justified
by a dominating `bound ≤ len` interval guard. -/
inductive BceCoreStmt where
  | skip
  | checkedIdx (idx len : Nat)
  | uncheckedIdx (idx : Nat)
  | checkedLoop (bound len : Nat)
  | uncheckedLoop (bound : Nat)
  | ifBoundLeLen (bound len : Nat) (body : BceCoreStmt)
  | seq (s1 s2 : BceCoreStmt)
  deriving Repr, DecidableEq

/-- Big-step operational semantics of `BceSurfStmt`. -/
def evalBceSurf : BceSurfStmt → BceOutcome × List BceEvent
  | .skip => (.ok, [])
  | .checkedIdx idx len => evalCheckedIdx idx len
  | .checkedLoop bound len => evalCheckedLoop bound len
  | .ifBoundLeLen bound len body =>
    if bound ≤ len then evalBceSurf body else (.ok, [])
  | .seq s1 s2 =>
    match evalBceSurf s1 with
    | (.ok, tr1) =>
      let (out2, tr2) := evalBceSurf s2
      (out2, tr1 ++ tr2)
    | (.oobTrap i l, tr1) => (.oobTrap i l, tr1)

/-- Big-step operational semantics of `BceCoreStmt`. -/
def evalBceCore : BceCoreStmt → BceOutcome × List BceEvent
  | .skip => (.ok, [])
  | .checkedIdx idx len => evalCheckedIdx idx len
  | .uncheckedIdx idx => evalUncheckedIdx idx
  | .checkedLoop bound len => evalCheckedLoop bound len
  | .uncheckedLoop bound => evalUncheckedLoop bound
  | .ifBoundLeLen bound len body =>
    if bound ≤ len then evalBceCore body else (.ok, [])
  | .seq s1 s2 =>
    match evalBceCore s1 with
    | (.ok, tr1) =>
      let (out2, tr2) := evalBceCore s2
      (out2, tr1 ++ tr2)
    | (.oobTrap i l, tr1) => (.oobTrap i l, tr1)

/-- Interval-guarded BCE lowering pass: elides bounds checks inside a dominated
`if bound ≤ len` guard whenever the loop bound or index is statically bounded by `bound`
for the same slice length `len`. -/
def lowerBceStmt : BceSurfStmt → BceCoreStmt
  | .skip => .skip
  | .checkedIdx idx len => .checkedIdx idx len
  | .checkedLoop bound len => .checkedLoop bound len
  | .ifBoundLeLen bound len (.checkedLoop bound' len') =>
    if bound' ≤ bound && len' == len then
      .ifBoundLeLen bound len (.uncheckedLoop bound')
    else
      .ifBoundLeLen bound len (.checkedLoop bound' len')
  | .ifBoundLeLen bound len (.checkedIdx idx len') =>
    if idx < bound && len' == len then
      .ifBoundLeLen bound len (.uncheckedIdx idx)
    else
      .ifBoundLeLen bound len (.checkedIdx idx len')
  | .ifBoundLeLen bound len body =>
    .ifBoundLeLen bound len (lowerBceStmt body)
  | .seq s1 s2 => .seq (lowerBceStmt s1) (lowerBceStmt s2)

/-! ### B.1 Interval-Guarded BCE Soundness & Unsoundness Witness -/

/-- Helper lemma: `evalCheckedLoopFrom start count len` equals `evalUncheckedLoopFrom start count`
whenever `start + count ≤ len`. -/
theorem evalCheckedLoopFrom_eq_unchecked (count : Nat) :
    ∀ (start len : Nat), start + count ≤ len →
      evalCheckedLoopFrom start count len = evalUncheckedLoopFrom start count := by
  induction count with
  | zero =>
    intro start len _
    rfl
  | succ k ih =>
    intro start len hLe
    have hLt : start < len := by omega
    have hNext : (start + 1) + k ≤ len := by omega
    simp only [evalCheckedLoopFrom, evalUncheckedLoopFrom, evalCheckedIdx, evalUncheckedIdx,
      hLt, ↓reduceIte]
    rw [ih (start + 1) len hNext]

/-- Helper lemma: `evalUncheckedLoopFrom` never traps (outcome is always `.ok`). -/
theorem evalUncheckedLoopFrom_outcome (count : Nat) :
    ∀ (start : Nat), (evalUncheckedLoopFrom start count).1 = .ok := by
  induction count with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro start
    simp only [evalUncheckedLoopFrom, evalUncheckedIdx]
    exact ih (start + 1)

/-- Helper lemma: every `evAccess i` emitted by `evalUncheckedLoopFrom start count` satisfies
`i < len` whenever `start + count ≤ len`. -/
theorem evalUncheckedLoopFrom_in_bounds (count : Nat) :
    ∀ (start len : Nat), start + count ≤ len →
      ∀ ev ∈ (evalUncheckedLoopFrom start count).2, ∃ i, ev = .evAccess i ∧ i < len := by
  induction count with
  | zero =>
    intro start len _ ev hMem
    simp [evalUncheckedLoopFrom] at hMem
  | succ k ih =>
    intro start len hLe ev hMem
    simp only [evalUncheckedLoopFrom, evalUncheckedIdx, List.singleton_append, List.mem_cons] at hMem
    rcases hMem with rfl | hTail
    · exact ⟨start, rfl, by omega⟩
    · exact ih (start + 1) len (by omega) ev hTail

/-- When `bound ≤ len`, lowering `evalCheckedLoop bound len` to `evalUncheckedLoop bound`
produces the exact same `(BceOutcome, List BceEvent)`. -/
theorem bce_checked_loop_eq_unchecked_of_le (bound len : Nat) (h : bound ≤ len) :
    evalCheckedLoop bound len = evalUncheckedLoop bound :=
  evalCheckedLoopFrom_eq_unchecked bound 0 len (by omega)

/-- When `bound ≤ len`, `evalUncheckedLoop bound` has zero traps (`.ok`) and every emitted
access event is strictly in-bounds (`i < len`). -/
theorem bce_unchecked_loop_zero_traps_zero_oob (bound len : Nat) (h : bound ≤ len) :
    (evalUncheckedLoop bound).1 = .ok ∧
    ∀ ev ∈ (evalUncheckedLoop bound).2, ∃ i, ev = .evAccess i ∧ i < len :=
  ⟨evalUncheckedLoopFrom_outcome bound 0, evalUncheckedLoopFrom_in_bounds bound 0 len (by omega)⟩

/-- Theorem B.1 (Interval-Guarded BCE Loop Preservation):
For the dominated interval-guarded loop `if bound <= len { loop i in 0..bound { checkedIdx(i, len) } }`,
lowering to `if bound <= len { loop i in 0..bound { uncheckedIdx(i) } }` produces the exact same
outcome and access trace for all `bound, len : Nat`, and when `bound ≤ len` executes with zero
bounds traps and zero out-of-bounds accesses. -/
theorem bce_guarded_loop_preserves_semantics (bound len : Nat) :
    let surf : BceSurfStmt := .ifBoundLeLen bound len (.checkedLoop bound len)
    let core : BceCoreStmt := lowerBceStmt surf
    core = .ifBoundLeLen bound len (.uncheckedLoop bound) ∧
    evalBceCore core = evalBceSurf surf ∧
    (bound ≤ len →
      evalBceCore core = evalUncheckedLoop bound ∧
      (evalBceCore core).1 = .ok ∧
      ∀ ev ∈ (evalBceCore core).2, ∃ i, ev = .evAccess i ∧ i < len) := by
  have hCore :
      lowerBceStmt (.ifBoundLeLen bound len (.checkedLoop bound len)) =
        .ifBoundLeLen bound len (.uncheckedLoop bound) := by
    simp [lowerBceStmt]
  refine ⟨hCore, ?_, ?_⟩
  · rw [hCore]
    simp only [evalBceCore, evalBceSurf]
    split
    · rename_i hLe
      exact (bce_checked_loop_eq_unchecked_of_le bound len hLe).symm
    · rfl
  · intro hLe
    rw [hCore]
    have hEval : evalBceCore (.ifBoundLeLen bound len (.uncheckedLoop bound)) =
        evalUncheckedLoop bound := by
      simp [evalBceCore, hLe]
    rw [hEval]
    exact ⟨rfl, bce_unchecked_loop_zero_traps_zero_oob bound len hLe⟩

/-- Theorem B.2 (Total BCE Lowering Semantic Preservation):
For every `s : BceSurfStmt`, `evalBceCore (lowerBceStmt s) = evalBceSurf s`. -/
theorem lowerBce_preserves_semantics (s : BceSurfStmt) :
    evalBceCore (lowerBceStmt s) = evalBceSurf s := by
  induction s with
  | skip => rfl
  | checkedIdx idx len => rfl
  | checkedLoop bound len => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [lowerBceStmt, evalBceCore, evalBceSurf, ih1]
    cases evalBceSurf s1 with
    | mk out1 tr1 =>
      cases out1
      · simp [ih2]
      · rfl
  | ifBoundLeLen bound len body ih =>
    cases body with
    | checkedLoop bound' len' =>
      simp only [lowerBceStmt]
      by_cases hCond : bound' ≤ bound ∧ len' = len
      · rcases hCond with ⟨hB, rfl⟩
        have hCondBool : (decide (bound' ≤ bound) && (len' == len')) = true := by
          simp [hB]
        simp only [hCondBool, ↓reduceIte, evalBceCore, evalBceSurf]
        split
        · rename_i hLe
          exact (bce_checked_loop_eq_unchecked_of_le bound' len' (Nat.le_trans hB hLe)).symm
        · rfl
      · have hCondBool : (decide (bound' ≤ bound) && (len' == len)) = false := by
          cases h1 : decide (bound' ≤ bound) <;> cases h2 : (len' == len) <;> simp_all
        simp only [hCondBool, Bool.false_eq_true, ↓reduceIte, evalBceCore, evalBceSurf]
    | checkedIdx idx len' =>
      simp only [lowerBceStmt]
      by_cases hCond : idx < bound ∧ len' = len
      · rcases hCond with ⟨hLt, rfl⟩
        have hCondBool : (decide (idx < bound) && (len' == len')) = true := by
          simp [hLt]
        simp only [hCondBool, ↓reduceIte, evalBceCore, evalBceSurf]
        split
        · rename_i hLe
          have hIdxLt : idx < len' := Nat.lt_of_lt_of_le hLt hLe
          simp [evalCheckedIdx, evalUncheckedIdx, hIdxLt]
        · rfl
      · have hCondBool : (decide (idx < bound) && (len' == len)) = false := by
          cases h1 : decide (idx < bound) <;> cases h2 : (len' == len) <;> simp_all
        simp only [hCondBool, Bool.false_eq_true, ↓reduceIte, evalBceCore, evalBceSurf]
    | skip =>
      simp [lowerBceStmt, evalBceCore, evalBceSurf]
    | ifBoundLeLen b2 l2 body2 =>
      simp only [lowerBceStmt, evalBceCore, evalBceSurf]
      split
      · exact ih
      · rfl
    | seq b1 b2 =>
      simp only [lowerBceStmt, evalBceCore, evalBceSurf]
      split
      · exact ih
      · rfl

/-- Theorem B.3 (Counterexample Witness — Unguarded BCE Lowering Is Unsound):
When `bound = 4 > len = 3`, eliding the bounds check without a dominating `bound ≤ len` guard
diverges from surface semantics: the surface checked loop traps with `oobTrap 3 3` after
accessing `[0, 1, 2]`, while buggy unchecked lowering returns `.ok` and silently accesses
out-of-bounds index `3`. -/
theorem bce_unguarded_lowering_unsound_witness :
    evalCheckedLoop 4 3 = (.oobTrap 3 3, [.evAccess 0, .evAccess 1, .evAccess 2]) ∧
    evalUncheckedLoop 4 = (.ok, [.evAccess 0, .evAccess 1, .evAccess 2, .evAccess 3]) ∧
    evalCheckedLoop 4 3 ≠ evalUncheckedLoop 4 := by
  decide


/-! ==========================================================================
## Part C — Struct Field-Overwrite Drop-Before-Write (`fermix#112`)
========================================================================== -/

/-- Closed inductive Surface IR for struct initialization, `Drop`-owning field moves
(`sink s.f`), `Drop`-owning field overwrites (`s.f = new_val`), conditional branches,
and struct scope-exit destruction. -/
inductive FieldDropSurfStmt where
  | skip
  | initStruct (fields : List LocalId)
  | moveField (fieldId : LocalId)
  | overwriteField (fieldId : LocalId)
  | seq (s1 s2 : FieldDropSurfStmt)
  | branch (cond : Bool) (thenS elseS : FieldDropSurfStmt)
  deriving Repr, DecidableEq

/-- Mark every `Drop`-owning field of a struct as `.live` and push it onto the scope's
LIFO field-destruction stack. -/
def initFieldsOwn :
    List LocalId → (LocalId → OwnState) → List LocalId → (LocalId → OwnState) × List LocalId
  | [], own, locals => (own, locals)
  | f :: rest, own, locals =>
      initFieldsOwn rest (updateState own f .live) (f :: locals)

/-- Emit `flagSet` for every `Drop`-owning field of a struct and push it onto the
compile-time LIFO field-destruction stack. -/
def emitInitFieldsFlags : List LocalId → List LocalId → DropCoreStmt × List LocalId
  | [], locals => (.skip, locals)
  | f :: rest, locals =>
      let (cRest, locals') := emitInitFieldsFlags rest (f :: locals)
      (.seq (.flagSet f) cRest, locals')

/-- Ownership-tracked surface evaluation for struct field operations.
`overwriteField f` drops the old field value iff `own f == .live` before installing the
new `.live` value. -/
def evalFieldDropSurf :
    FieldDropSurfStmt → (LocalId → OwnState) → List LocalId →
      (LocalId → OwnState) × List LocalId × List DropEvent
  | .skip, own, locals => (own, locals, [])
  | .initStruct fields, own, locals =>
      let (own', locals') := initFieldsOwn fields own locals
      (own', locals', [])
  | .moveField f, own, locals =>
      (updateState own f .moved, locals, [])
  | .overwriteField f, own, locals =>
      if own f == .live then
        (updateState own f .live, locals, [.evDrop f])
      else
        (updateState own f .live, locals, [])
  | .seq s1 s2, own, locals =>
      let (own1, locals1, tr1) := evalFieldDropSurf s1 own locals
      let (own2, locals2, tr2) := evalFieldDropSurf s2 own1 locals1
      (own2, locals2, tr1 ++ tr2)
  | .branch cond thenS elseS, own, locals =>
      let (own1, branchLocals, tr1) :=
        if cond then evalFieldDropSurf thenS own [] else evalFieldDropSurf elseS own []
      let (own2, tr2) := unwindOwn branchLocals own1
      (own2, locals, tr1 ++ tr2)

/-- Top-level surface evaluation for a struct field program with LIFO scope-exit unwinding. -/
def evalFieldDropSurfProgram (s : FieldDropSurfStmt) : List DropEvent :=
  let (own1, locals, tr1) := evalFieldDropSurf s (fun _ => .uninit) []
  let (_, tr2) := unwindOwn locals own1
  tr1 ++ tr2

/-- Verified drop-before-write lowering for struct field operations into `DropCoreStmt`:
`overwriteField f` emits `ifFlagDrop f` BEFORE `flagSet f`, guaranteeing zero leak on live
overwrite and zero double-drop on post-move overwrite. -/
def lowerFieldDropStmt : FieldDropSurfStmt → List LocalId → DropCoreStmt × List LocalId
  | .skip, locals => (.skip, locals)
  | .initStruct fields, locals => emitInitFieldsFlags fields locals
  | .moveField f, locals => (.flagClear f, locals)
  | .overwriteField f, locals => (.seq (.ifFlagDrop f) (.flagSet f), locals)
  | .seq s1 s2, locals =>
      let (c1, locals1) := lowerFieldDropStmt s1 locals
      let (c2, locals2) := lowerFieldDropStmt s2 locals1
      (.seq c1 c2, locals2)
  | .branch cond thenS elseS, locals =>
      let (cThen, thenLocals) := lowerFieldDropStmt thenS []
      let (cElse, elseLocals) := lowerFieldDropStmt elseS []
      (.branch cond (.seq cThen (emitUnwindFlags thenLocals))
        (.seq cElse (emitUnwindFlags elseLocals)), locals)

/-- Top-level verified lowering for struct field programs. -/
def lowerFieldDropProgram (s : FieldDropSurfStmt) : DropCoreStmt :=
  let (c, locals) := lowerFieldDropStmt s []
  .seq c (emitUnwindFlags locals)

/-- Helper: `emitInitFieldsFlags` simulates `initFieldsOwn` with zero drop events. -/
theorem emitInitFieldsFlags_simulates (fields : List LocalId) :
    ∀ (locals : List LocalId) (own : LocalId → OwnState) (flags : LocalId → Bool),
      FlagMatchesOwn own flags →
      let (own', localsS) := initFieldsOwn fields own locals
      let (core, localsC) := emitInitFieldsFlags fields locals
      let (flags', trC) := evalDropCoreFrom core flags
      FlagMatchesOwn own' flags' ∧ localsC = localsS ∧ trC = [] := by
  induction fields with
  | nil =>
      intro locals own flags hMatch
      exact ⟨hMatch, rfl, rfl⟩
  | cons f rest ih =>
      intro locals own flags hMatch
      simp only [initFieldsOwn, emitInitFieldsFlags, evalDropCoreFrom, List.nil_append]
      exact ih (f :: locals) (updateState own f .live) (updateState flags f true)
        (flagMatchesOwn_update_live hMatch f)

/-- Structural simulation lemma: `lowerFieldDropStmt` preserves `FlagMatchesOwn`, the LIFO
field-destruction stack, and the exact observable drop trace. -/
theorem lowerFieldDropStmt_simulates (s : FieldDropSurfStmt) :
    ∀ (locals : List LocalId) (own : LocalId → OwnState) (flags : LocalId → Bool),
      FlagMatchesOwn own flags →
      let (own', localsS, trS) := evalFieldDropSurf s own locals
      let (core, localsC) := lowerFieldDropStmt s locals
      let (flags', trC) := evalDropCoreFrom core flags
      FlagMatchesOwn own' flags' ∧ localsC = localsS ∧ trC = trS := by
  induction s with
  | skip =>
      intro locals own flags hMatch
      exact ⟨hMatch, rfl, rfl⟩
  | initStruct fields =>
      intro locals own flags hMatch
      simpa [evalFieldDropSurf, lowerFieldDropStmt] using
        emitInitFieldsFlags_simulates fields locals own flags hMatch
  | moveField f =>
      intro locals own flags hMatch
      exact ⟨flagMatchesOwn_update_moved hMatch f, rfl, rfl⟩
  | overwriteField f =>
      intro locals own flags hMatch
      simp only [evalFieldDropSurf, lowerFieldDropStmt, evalDropCoreFrom]
      have hId : flags f = (own f == .live) := hMatch f
      rw [hId]
      cases hLive : (own f == .live)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ⟨flagMatchesOwn_update_live hMatch f, trivial, trivial⟩
      · simp only [↓reduceIte, List.append_nil]
        rw [updateState_overwrite_id]
        exact ⟨flagMatchesOwn_update_live hMatch f, trivial, trivial⟩
  | seq s1 s2 ih1 ih2 =>
      intro locals own flags hMatch
      simp only [evalFieldDropSurf, lowerFieldDropStmt, evalDropCoreFrom]
      have h1 := ih1 locals own flags hMatch
      rcases h1 with ⟨hMatch1, hLoc1, hTr1⟩
      have h2 := ih2 (evalFieldDropSurf s1 own locals).2.1 (evalFieldDropSurf s1 own locals).1
        (evalDropCoreFrom (lowerFieldDropStmt s1 locals).1 flags).1 hMatch1
      rw [hLoc1]
      rcases h2 with ⟨hMatch2, hLoc2, hTr2⟩
      exact ⟨hMatch2, hLoc2, by rw [hTr1, hTr2]⟩
  | branch cond thenS elseS ihThen ihElse =>
      intro locals own flags hMatch
      cases cond
      · simp only [evalFieldDropSurf, lowerFieldDropStmt, evalDropCoreFrom, Bool.false_eq_true, ↓reduceIte]
        have hB := ihElse [] own flags hMatch
        rcases hB with ⟨hMatch1, hLoc1, hTr1⟩
        have hU := unwindOwn_simulates (evalFieldDropSurf elseS own []).2.1
          (evalFieldDropSurf elseS own []).1
          (evalDropCoreFrom (lowerFieldDropStmt elseS []).1 flags).1 hMatch1
        rw [hLoc1]
        rcases hU with ⟨hMatch2, hTr2⟩
        exact ⟨hMatch2, trivial, by rw [hTr1, hTr2]⟩
      · simp only [evalFieldDropSurf, lowerFieldDropStmt, evalDropCoreFrom, ↓reduceIte]
        have hB := ihThen [] own flags hMatch
        rcases hB with ⟨hMatch1, hLoc1, hTr1⟩
        have hU := unwindOwn_simulates (evalFieldDropSurf thenS own []).2.1
          (evalFieldDropSurf thenS own []).1
          (evalDropCoreFrom (lowerFieldDropStmt thenS []).1 flags).1 hMatch1
        rw [hLoc1]
        rcases hU with ⟨hMatch2, hTr2⟩
        exact ⟨hMatch2, trivial, by rw [hTr1, hTr2]⟩

/-- Theorem C.1 (Struct Field-Overwrite Drop-Before-Write Trace Preservation):
Lowering any struct field program `s : FieldDropSurfStmt` into `DropCoreStmt` via
`lowerFieldDropProgram` preserves the exact observable drop trace. -/
theorem fieldDrop_lowering_preserves_trace (s : FieldDropSurfStmt) :
    evalDropCore (lowerFieldDropProgram s) = evalFieldDropSurfProgram s := by
  simp only [evalDropCore, lowerFieldDropProgram, evalFieldDropSurfProgram, evalDropCoreFrom]
  have hInit : FlagMatchesOwn (fun _ => OwnState.uninit) (fun _ => false) := by
    intro id
    rfl
  have h1 := lowerFieldDropStmt_simulates s [] (fun _ => .uninit) (fun _ => false) hInit
  rcases h1 with ⟨hMatch1, hLoc1, hTr1⟩
  have h2 := unwindOwn_simulates (evalFieldDropSurf s (fun _ => .uninit) []).2.1
    (evalFieldDropSurf s (fun _ => .uninit) []).1
    (evalDropCoreFrom (lowerFieldDropStmt s []).1 (fun _ => false)).1 hMatch1
  rw [hLoc1]
  rcases h2 with ⟨_, hTr2⟩
  rw [hTr1, hTr2]

/-- Theorem C.2 (Struct Field Overwrite Zero-Leak & Zero-Double-Drop):
Overwriting a live `Drop`-owning field `f1` of a two-field struct `[f1, f2]` (`f1 ≠ f2`)
emits `ifFlagDrop f1` before `flagSet f1`, dropping the old `f1` value at overwrite time
and then dropping `f2` and the new `f1` in LIFO order at scope exit (zero leak, zero double-drop).
If `f1` was moved out prior to overwrite, the moved-from slot is NOT dropped (zero double-drop). -/
theorem struct_field_overwrite_drop_before_write_sound (f1 f2 : LocalId) (hne : f1 ≠ f2) :
    let liveOverwrite : FieldDropSurfStmt :=
      .seq (.initStruct [f1, f2]) (.overwriteField f1)
    let movedOverwrite : FieldDropSurfStmt :=
      .seq (.initStruct [f1, f2]) (.seq (.moveField f1) (.overwriteField f1))
    evalDropCore (lowerFieldDropProgram liveOverwrite) = [.evDrop f1, .evDrop f2, .evDrop f1] ∧
    evalFieldDropSurfProgram liveOverwrite = [.evDrop f1, .evDrop f2, .evDrop f1] ∧
    evalDropCore (lowerFieldDropProgram movedOverwrite) = [.evDrop f2, .evDrop f1] ∧
    evalFieldDropSurfProgram movedOverwrite = [.evDrop f2, .evDrop f1] := by
  have hneBeq12 : (f1 == f2) = false := beq_false_of_ne hne
  have hneBeq21 : (f2 == f1) = false := beq_false_of_ne (Ne.symm hne)
  simp [lowerFieldDropProgram, lowerFieldDropStmt, emitInitFieldsFlags, emitUnwindFlags,
    evalDropCore, evalDropCoreFrom, evalFieldDropSurfProgram, evalFieldDropSurf,
    initFieldsOwn, unwindOwn, updateState, hneBeq12, hneBeq21]

/-- Model of the historical Stage-1 bug (`fermix#112`) that directly overwrites a `Drop`-owning
struct field (`flagSet f`) without emitting `ifFlagDrop f` first. -/
def buggyLowerFieldDropStmtDirectOverwrite : FieldDropSurfStmt → List LocalId → DropCoreStmt × List LocalId
  | .skip, locals => (.skip, locals)
  | .initStruct fields, locals => emitInitFieldsFlags fields locals
  | .moveField f, locals => (.flagClear f, locals)
  | .overwriteField f, locals => (.flagSet f, locals)
  | .seq s1 s2, locals =>
      let (c1, locals1) := buggyLowerFieldDropStmtDirectOverwrite s1 locals
      let (c2, locals2) := buggyLowerFieldDropStmtDirectOverwrite s2 locals1
      (.seq c1 c2, locals2)
  | .branch cond thenS elseS, locals =>
      let (cThen, thenLocals) := buggyLowerFieldDropStmtDirectOverwrite thenS []
      let (cElse, elseLocals) := buggyLowerFieldDropStmtDirectOverwrite elseS []
      (.branch cond (.seq cThen (emitUnwindFlags thenLocals))
        (.seq cElse (emitUnwindFlags elseLocals)), locals)

/-- Buggy top-level struct field lowering that omits drop-before-write. -/
def buggyLowerFieldDropProgramDirectOverwrite (s : FieldDropSurfStmt) : DropCoreStmt :=
  let (c, locals) := buggyLowerFieldDropStmtDirectOverwrite s []
  .seq c (emitUnwindFlags locals)

/-- Theorem C.3 (Counterexample Witness — Direct Struct Field Overwrite Leaks Old Value):
Directly overwriting live field `0` of struct `[0, 1]` without `ifFlagDrop 0` drops field `0`
only once at scope exit instead of twice, leaking the overwritten value and violating trace
equivalence. -/
theorem buggy_direct_field_overwrite_leaks_old_value_witness :
    let prog : FieldDropSurfStmt := .seq (.initStruct [0, 1]) (.overwriteField 0)
    evalDropCore (buggyLowerFieldDropProgramDirectOverwrite prog) = [.evDrop 1, .evDrop 0] ∧
    evalFieldDropSurfProgram prog = [.evDrop 0, .evDrop 1, .evDrop 0] ∧
    (evalDropCore (buggyLowerFieldDropProgramDirectOverwrite prog)).count (.evDrop 0) = 1 ∧
    (evalFieldDropSurfProgram prog).count (.evDrop 0) = 2 ∧
    evalDropCore (buggyLowerFieldDropProgramDirectOverwrite prog) ≠ evalFieldDropSurfProgram prog := by
  decide

/-! ## Section D: `errdefer` + Local Drops on `fail` & Async Cancellation (Batch-2 `P0-6`) -/

/-- Exit path of a lexical resource scope (`CORE_DROP_ERRDEFER`). -/
inductive ScopeExitKind where
  | normal
  | failExit
  | cancelExit
  deriving Repr, DecidableEq

/-- Resource lifecycle operation recorded on the lexical scope stack. -/
inductive ErrDeferOp where
  | acquire (id : LocalId)
  | regErrDefer (id : LocalId)
  | dropLocal (id : LocalId)
  deriving Repr, DecidableEq

/-- Observable cleanup event emitted during scope unwinding. -/
inductive CleanupEvent where
  | evDrop (id : LocalId)
  | evErrDefer (id : LocalId)
  deriving Repr, DecidableEq

/-- Resource id referenced by a `CleanupEvent`. -/
def CleanupEvent.id : CleanupEvent → LocalId
  | .evDrop id => id
  | .evErrDefer id => id

/-- Entry stored on the runtime LIFO unwind stack. -/
inductive StackEntry where
  | res (id : LocalId)
  | errHandler (id : LocalId)
  deriving Repr, DecidableEq

def StackEntry.id : StackEntry → LocalId
  | .res id => id
  | .errHandler id => id

/-- Remove the first occurrence of resource `id` when explicitly dropped before exit. -/
def removeLiveRes (id : LocalId) : List StackEntry → List StackEntry
  | [] => []
  | .res r :: rest => if r == id then rest else .res r :: removeLiveRes id rest
  | e :: rest => e :: removeLiveRes id rest

/-- Collect the LIFO stack of still-live resources and registered `errdefer` handlers. -/
def buildUnwindStack : List ErrDeferOp → List StackEntry → List StackEntry
  | [], stk => stk
  | .acquire id :: rest, stk => buildUnwindStack rest (.res id :: stk)
  | .regErrDefer id :: rest, stk => buildUnwindStack rest (.errHandler id :: stk)
  | .dropLocal id :: rest, stk => buildUnwindStack rest (removeLiveRes id stk)

/-- Unwind a LIFO stack according to `ScopeExitKind`. -/
def unwindErrDeferStack (exit : ScopeExitKind) : List StackEntry → List CleanupEvent
  | [] => []
  | .res id :: rest => .evDrop id :: unwindErrDeferStack exit rest
  | .errHandler id :: rest =>
      match exit with
      | .normal => unwindErrDeferStack exit rest
      | .failExit | .cancelExit => .evErrDefer id :: unwindErrDeferStack exit rest

/-- All live resource ids acquired and not yet dropped on the unwind stack. -/
def liveResourceIds (stk : List StackEntry) : List LocalId :=
  stk.filterMap fun
    | .res id => some id
    | .errHandler _ => none

/-- All ids present on the unwind stack in LIFO order. -/
def expectedLifoIds (exit : ScopeExitKind) (stk : List StackEntry) : List LocalId :=
  stk.filterMap fun
    | .res id => some id
    | .errHandler id =>
        match exit with
        | .normal => none
        | .failExit | .cancelExit => some id

/-- Zero leaks: every live resource id appears in the cleanup trace. -/
def ZeroLeaks (stk : List StackEntry) (trace : List CleanupEvent) : Prop :=
  ∀ id ∈ liveResourceIds stk, id ∈ trace.map CleanupEvent.id

/-- Zero double-drops: no resource/handler id is released more than once. -/
def ZeroDoubleDrops (trace : List CleanupEvent) : Prop :=
  (trace.map CleanupEvent.id).Nodup

private theorem unwind_map_eq_expected_on_err :
    ∀ (exit : ScopeExitKind) (stk : List StackEntry),
      (exit = .failExit ∨ exit = .cancelExit) →
      (unwindErrDeferStack exit stk).map CleanupEvent.id = expectedLifoIds exit stk
  | _, [], _ => rfl
  | exit, .res id :: rest, hex => by
      have ih := unwind_map_eq_expected_on_err exit rest hex
      simp [unwindErrDeferStack, expectedLifoIds, CleanupEvent.id] at ih ⊢
      exact ih
  | exit, .errHandler id :: rest, hex => by
      have ih := unwind_map_eq_expected_on_err exit rest hex
      rcases hex with rfl | rfl <;>
        (simp only [unwindErrDeferStack, expectedLifoIds, List.map_cons, List.filterMap_cons, CleanupEvent.id]; exact congrArg (id :: ·) ih)

private theorem expected_eq_map_id_on_err :
    ∀ (exit : ScopeExitKind) (stk : List StackEntry),
      (exit = .failExit ∨ exit = .cancelExit) →
      expectedLifoIds exit stk = stk.map StackEntry.id
  | _, [], _ => rfl
  | exit, .res id :: rest, hex => by
      have ih := expected_eq_map_id_on_err exit rest hex
      simp only [expectedLifoIds, List.filterMap_cons, List.map_cons, StackEntry.id]
      exact congrArg (id :: ·) ih
  | exit, .errHandler id :: rest, hex => by
      have ih := expected_eq_map_id_on_err exit rest hex
      rcases hex with rfl | rfl <;>
        (simp only [expectedLifoIds, List.filterMap_cons, List.map_cons, StackEntry.id]; exact congrArg (id :: ·) ih)

private theorem liveResourceIds_subset_map_id :
    ∀ (stk : List StackEntry) {id : LocalId},
      id ∈ liveResourceIds stk → id ∈ stk.map StackEntry.id
  | [], _, h => by simp [liveResourceIds] at h
  | .res r :: rest, id, h => by
      simp only [liveResourceIds, List.filterMap_cons, List.mem_cons] at h
      simp only [List.map_cons, StackEntry.id, List.mem_cons]
      rcases h with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (liveResourceIds_subset_map_id rest hrest)
  | .errHandler _ :: rest, id, h => by
      simp only [liveResourceIds, List.filterMap_cons] at h
      simp only [List.map_cons, List.mem_cons]
      exact Or.inr (liveResourceIds_subset_map_id rest h)

/-- **Batch-2 `P0-6`**: Formalizes `errdefer` + local ownership drops on `fail` early-exit and
async cancellation paths: strict LIFO order, zero leaks, zero double-drops. -/
theorem stmt_fcore_v2_errdefer_lifo_cancel_e2e_sound
    (ops : List ErrDeferOp) (exit : ScopeExitKind) :
    let stk := buildUnwindStack ops []
    let trace := unwindErrDeferStack exit stk
    (stk.map StackEntry.id).Nodup →
    (exit = .failExit ∨ exit = .cancelExit) →
    trace.map CleanupEvent.id = expectedLifoIds exit stk ∧
    ZeroLeaks stk trace ∧
    ZeroDoubleDrops trace := by
  intro stk trace hnodup hex
  have h1 := unwind_map_eq_expected_on_err exit stk hex
  have h2 := expected_eq_map_id_on_err exit stk hex
  have heq : trace.map CleanupEvent.id = stk.map StackEntry.id := h1.trans h2
  refine ⟨h1, ?_, ?_⟩
  · intro id hmem
    rw [heq]
    exact liveResourceIds_subset_map_id stk hmem
  · unfold ZeroDoubleDrops
    rw [heq]
    exact hnodup

/-- **Batch-2 `P0-6` positive witness**: multi-resource block with `errdefer` exiting via
both `failExit` and `cancelExit` in strict LIFO order. -/
theorem stmt_fcore_v2_errdefer_lifo_cancel_e2e_pos_witness :
    let ops : List ErrDeferOp := [.acquire 0, .regErrDefer 1, .acquire 2]
    let stk := buildUnwindStack ops []
    (stk.map StackEntry.id).Nodup ∧
    (unwindErrDeferStack .failExit stk = [.evDrop 2, .evErrDefer 1, .evDrop 0]) ∧
    (unwindErrDeferStack .cancelExit stk = [.evDrop 2, .evErrDefer 1, .evDrop 0]) ∧
    ZeroLeaks stk (unwindErrDeferStack .failExit stk) ∧
    ZeroDoubleDrops (unwindErrDeferStack .failExit stk) := by
  refine ⟨by decide, rfl, rfl, ?_, by unfold ZeroDoubleDrops; decide⟩
  intro id hmem
  simp [buildUnwindStack, liveResourceIds, unwindErrDeferStack, CleanupEvent.id] at hmem ⊢
  rcases hmem with rfl | rfl <;> simp

/-- **Batch-2 `P0-6` negative witness**: omitting a release leaks, duplicating violates `ZeroDoubleDrops`. -/
theorem stmt_fcore_v2_errdefer_lifo_cancel_e2e_neg_witness :
    let ops : List ErrDeferOp := [.acquire 0, .regErrDefer 1, .acquire 2]
    let stk := buildUnwindStack ops []
    let leakedTrace : List CleanupEvent := [.evDrop 2, .evErrDefer 1]
    let doubleDropTrace : List CleanupEvent := [.evDrop 2, .evErrDefer 1, .evDrop 0, .evDrop 0]
    ¬ ZeroLeaks stk leakedTrace ∧ ¬ ZeroDoubleDrops doubleDropTrace := by
  refine ⟨?_, by unfold ZeroDoubleDrops; decide⟩
  intro hzl
  have h0 := hzl 0 (by simp [buildUnwindStack, liveResourceIds])
  simp [CleanupEvent.id] at h0

end FermixFormal.VerifiedDropBceLowering
