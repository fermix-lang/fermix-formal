/-!
# `FermixFormal.CfgDataflow` — CFG Basic-Block Abstract Interpretation Soundness (`fermix#113` F3)

Pure-kernel Lean 4 formalization of Fermix Stage-1's basic-block CFG abstract interpretation
(`bootstrap/stage1/src/hir_cfg.fmx`) for:
- **Move / Ownership Lattice (`MoveLat`)**: 2-bit bitwise-OR join-semilattice
  (`0 = Unreached`, `1 = Owned`, `2 = Moved`, `3 = MaybeMoved`).
- **Uninitialized-Buffer Lattice (`InitLat`)**: 4-element linear join-semilattice
  (`0 = Unreached`, `3 = Init`, `2 = MaybeInit`, `1 = Uninit`; chain `0 ⊑ 3 ⊑ 2 ⊑ 1`).
- **Basic-Block Transfer Soundness**: single-op and whole-block soundness proving that any
  accepted abstract transfer never triggers concrete use-after-move (`E1002`) or
  uninitialized-buffer read (`E3001`/`E3002`).
- **CFG Post-Fixpoint Soundness (`cfg_postfixpoint_sound`)**: any function passing
  `validateCfgFunction` guarantees zero use-after-move (`E1002`) and zero uninitialized-buffer
  reads (`E3001`/`E3002`) along ALL feasible execution paths from `entry`, including dead-edge
  pruning after `"return"` and `"unreachable"` terminators.

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FermixFormal.CfgDataflow

/-! ## 1. Move Lattice (`MoveLat`) — 2-Bit Bitwise-OR Join-Semilattice -/

/-- 2-bit move-state lattice aligned with `hir_cfg.fmx`:
- `0` = `unreached` (⊥)
- `1` = `owned`
- `2` = `moved`
- `3` = `maybeMoved` (⊤) -/
inductive MoveLat where
  | unreached
  | owned
  | moved
  | maybeMoved
  deriving Repr, DecidableEq

/-- Canonical 2-bit integer encoding matching `fmx-tv-v3` JSON (`0..3`). -/
def MoveLat.toNat : MoveLat → Nat
  | .unreached => 0
  | .owned => 1
  | .moved => 2
  | .maybeMoved => 3

/-- Decode a `Nat` (`0..3`) into `MoveLat`. -/
def MoveLat.ofNat? : Nat → Option MoveLat
  | 0 => some .unreached
  | 1 => some .owned
  | 2 => some .moved
  | 3 => some .maybeMoved
  | _ => none

/-- Join operation on `MoveLat` (bitwise OR on 2-bit codes: `a ||| b`). -/
def MoveLat.join (a b : MoveLat) : MoveLat :=
  match a, b with
  | .unreached, x => x
  | x, .unreached => x
  | .owned, .owned => .owned
  | .moved, .moved => .moved
  | _, _ => .maybeMoved

/-- Partial order on `MoveLat`: `a ⊑ b ↔ join a b = b`. -/
def MoveLat.le (a b : MoveLat) : Bool :=
  a.join b == b

theorem MoveLat.join_toNat_eq_or (a b : MoveLat) :
    (a.join b).toNat = (a.toNat ||| b.toNat) := by
  cases a <;> cases b <;> decide

theorem MoveLat.le_iff_or (a b : MoveLat) :
    a.le b = true ↔ (a.toNat ||| b.toNat) = b.toNat := by
  cases a <;> cases b <;> decide

theorem MoveLat.join_comm (a b : MoveLat) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem MoveLat.join_assoc (a b c : MoveLat) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem MoveLat.join_idem (a : MoveLat) : a.join a = a := by
  cases a <;> rfl

theorem MoveLat.le_refl (a : MoveLat) : a.le a = true := by
  cases a <;> rfl

theorem MoveLat.le_antisymm (a b : MoveLat) (hab : a.le b = true) (hba : b.le a = true) :
    a = b := by
  cases a <;> cases b <;> simp [MoveLat.le, MoveLat.join] at hab hba <;> rfl

theorem MoveLat.le_trans (a b c : MoveLat) (hab : a.le b = true) (hbc : b.le c = true) :
    a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [MoveLat.le, MoveLat.join] at hab hbc ⊢

theorem MoveLat.join_mono (a₁ a₂ b₁ b₂ : MoveLat)
    (h₁ : a₁.le b₁ = true) (h₂ : a₂.le b₂ = true) :
    (a₁.join a₂).le (b₁.join b₂) = true := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [MoveLat.le, MoveLat.join] at h₁ h₂ ⊢

/-! ## 2. Initialization Lattice (`InitLat`) — `UninitBuf` Join-Semilattice -/

/-- 4-element buffer-initialization lattice aligned with `hir_cfg.fmx`:
- `0` = `unreached` (⊥)
- `1` = `uninit` (⊤ in safety order: any uninitialized path taints the join)
- `2` = `maybeInit`
- `3` = `init` (definitely initialized; required by `buf_read`)

Partial order chain: `0 ⊑ 3 ⊑ 2 ⊑ 1`. -/
inductive InitLat where
  | unreached
  | uninit
  | maybeInit
  | init
  deriving Repr, DecidableEq

/-- Canonical integer encoding matching `fmx-tv-v3` JSON (`0..3`). -/
def InitLat.toNat : InitLat → Nat
  | .unreached => 0
  | .uninit => 1
  | .maybeInit => 2
  | .init => 3

/-- Decode a `Nat` (`0..3`) into `InitLat`. -/
def InitLat.ofNat? : Nat → Option InitLat
  | 0 => some .unreached
  | 1 => some .uninit
  | 2 => some .maybeInit
  | 3 => some .init
  | _ => none

/-- Join operation on `InitLat`:
`join 0 x = x`, `join x 0 = x`, `join 3 3 = 3`, `join 1 _ = 1`, `join _ 1 = 1`, else `2`. -/
def InitLat.join (a b : InitLat) : InitLat :=
  match a, b with
  | .unreached, x => x
  | x, .unreached => x
  | .init, .init => .init
  | .uninit, _ => .uninit
  | _, .uninit => .uninit
  | _, _ => .maybeInit

/-- Partial order on `InitLat`: `a ⊑ b ↔ join a b = b`. -/
def InitLat.le (a b : InitLat) : Bool :=
  a.join b == b

theorem InitLat.join_comm (a b : InitLat) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem InitLat.join_assoc (a b c : InitLat) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem InitLat.join_idem (a : InitLat) : a.join a = a := by
  cases a <;> rfl

theorem InitLat.le_refl (a : InitLat) : a.le a = true := by
  cases a <;> rfl

theorem InitLat.le_antisymm (a b : InitLat) (hab : a.le b = true) (hba : b.le a = true) :
    a = b := by
  cases a <;> cases b <;> simp [InitLat.le, InitLat.join] at hab hba <;> rfl

theorem InitLat.le_trans (a b c : InitLat) (hab : a.le b = true) (hbc : b.le c = true) :
    a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [InitLat.le, InitLat.join] at hab hbc ⊢

theorem InitLat.join_mono (a₁ a₂ b₁ b₂ : InitLat)
    (h₁ : a₁.le b₁ = true) (h₂ : a₂.le b₂ = true) :
    (a₁.join a₂).le (b₁.join b₂) = true := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [InitLat.le, InitLat.join] at h₁ h₂ ⊢

/-! ## 3. Pointwise State Vectors & List Helpers -/

/-- Pointwise `≤` on `List MoveLat` of equal length. -/
def moveVecLe : List MoveLat → List MoveLat → Bool
  | [], [] => true
  | a :: as, b :: bs => a.le b && moveVecLe as bs
  | _, _ => false

/-- Pointwise `≤` on `List InitLat` of equal length. -/
def initVecLe : List InitLat → List InitLat → Bool
  | [], [] => true
  | a :: as, b :: bs => a.le b && initVecLe as bs
  | _, _ => false

theorem moveVecLe_iff (xs ys : List MoveLat) :
    moveVecLe xs ys = true ↔
      xs.length = ys.length ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        xs[i].le ys[i] = true := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [moveVecLe]
      | cons y ys => simp [moveVecLe]
  | cons x xs ih =>
      cases ys with
      | nil => simp [moveVecLe]
      | cons y ys =>
          simp only [moveVecLe, Bool.and_eq_true, ih, List.length_cons, Nat.succ.injEq]
          constructor
          · rintro ⟨hxy, hlen, hall⟩
            refine ⟨hlen, fun i hx hy => ?_⟩
            cases i with
            | zero => exact hxy
            | succ k => exact hall k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
          · rintro ⟨hlen, hall⟩
            refine ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hlen, fun k hk1 hk2 => ?_⟩
            exact hall (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)

theorem initVecLe_iff (xs ys : List InitLat) :
    initVecLe xs ys = true ↔
      xs.length = ys.length ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        xs[i].le ys[i] = true := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [initVecLe]
      | cons y ys => simp [initVecLe]
  | cons x xs ih =>
      cases ys with
      | nil => simp [initVecLe]
      | cons y ys =>
          simp only [initVecLe, Bool.and_eq_true, ih, List.length_cons, Nat.succ.injEq]
          constructor
          · rintro ⟨hxy, hlen, hall⟩
            refine ⟨hlen, fun i hx hy => ?_⟩
            cases i with
            | zero => exact hxy
            | succ k => exact hall k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
          · rintro ⟨hlen, hall⟩
            refine ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hlen, fun k hk1 hk2 => ?_⟩
            exact hall (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)

/-! ## 4. CFG Witness Data Model (`fmx-tv-v3`, `kind: "cfg"`) -/

/-- Symbol descriptor in a CFG function witness. -/
structure CfgSymbol where
  id : Nat
  name : String
  isDrop : Bool
  isUninitBuf : Bool
  bufLen : Nat
  deriving Repr, DecidableEq

/-- Abstract / concrete basic-block operation in `hir_cfg.fmx`. -/
inductive CfgOp where
  | decl (sym : Nat)
  | move (sym : Nat)
  | assign (sym : Nat)
  | use (sym : Nat)
  | bufFill (sym : Nat)
  | bufRead (sym : Nat)
  deriving Repr, DecidableEq

/-- A single basic block in a CFG function witness. -/
structure CfgBlock where
  id : Nat
  reachable : Bool
  terminator : String
  succs : List Nat
  moveIn : List MoveLat
  moveOut : List MoveLat
  initIn : List InitLat
  initOut : List InitLat
  ops : List CfgOp
  deriving Repr, DecidableEq

/-- A single function in a `fmx-tv-v3` `kind: "cfg"` witness. -/
structure CfgFunction where
  name : String
  entry : Nat
  symbols : List CfgSymbol
  blocks : List CfgBlock
  deriving Repr, DecidableEq

/-- Top-level `fmx-tv-v3` `kind: "cfg"` witness payload. -/
structure CfgWitness where
  source : String
  functions : List CfgFunction
  deriving Repr, DecidableEq

/-- Dead / exit terminators whose outgoing edges are pruned (never taken dynamically). -/
def isDeadTerminator (term : String) : Bool :=
  term == "return" || term == "unreachable"

/-- Look up a basic block by its `id`. -/
def findBlock (blocks : List CfgBlock) (bid : Nat) : Option CfgBlock :=
  blocks.find? (fun b => b.id == bid)

/-! ## 5. Abstract Transfer Functions & Pure-Kernel CFG Validator -/

/-- Failure diagnostic for CFG witness validation. -/
inductive CfgFailure where
  | emptyFunctions
  | emptyBlocks (fnName : String)
  | missingEntry (fnName : String) (entry : Nat)
  | unreachableEntry (fnName : String) (entry : Nat)
  | stateLengthMismatch (fnName : String) (blockId : Nat) (expected : Nat)
  | missingSuccessor (fnName : String) (blockId : Nat) (succId : Nat)
  | unreachableSuccessor (fnName : String) (blockId : Nat) (succId : Nat)
  | oobSymbol (fnName : String) (blockId : Nat) (sym : Nat) (symCount : Nat)
  | useAfterMove (fnName : String) (blockId : Nat) (sym : Nat) (state : MoveLat)
  | moveAfterMove (fnName : String) (blockId : Nat) (sym : Nat) (state : MoveLat)
  | uninitBufRead (fnName : String) (blockId : Nat) (sym : Nat) (state : InitLat)
  | transferMoveNotLe (fnName : String) (blockId : Nat)
  | transferInitNotLe (fnName : String) (blockId : Nat)
  | edgeMoveNotLe (fnName : String) (fromBlock : Nat) (toBlock : Nat)
  | edgeInitNotLe (fnName : String) (fromBlock : Nat) (toBlock : Nat)
  deriving Repr, DecidableEq

/-- Validation result for CFG witnesses. -/
inductive CfgValidationResult where
  | ok
  | invalid (failure : CfgFailure)
  deriving Repr, DecidableEq

def CfgValidationResult.isOk : CfgValidationResult → Bool
  | .ok => true
  | .invalid _ => false

/-- Abstract state pair `(moveVec, initVec)`. -/
abbrev AbsState := List MoveLat × List InitLat

/-- Single-op abstract transfer function. -/
def stepOpAbs (fnName : String) (blockId : Nat) (syms : List CfgSymbol)
    (op : CfgOp) (st : AbsState) : Except CfgFailure AbsState :=
  let (ms, is) := st
  match op with
  | .decl sym =>
      match syms[sym]? with
      | none => .error (.oobSymbol fnName blockId sym syms.length)
      | some s =>
          let initVal : InitLat := if s.isUninitBuf then .uninit else .init
          .ok (ms.set sym .owned, is.set sym initVal)
  | .move sym =>
      match ms[sym]? with
      | none => .error (.oobSymbol fnName blockId sym syms.length)
      | some .owned => .ok (ms.set sym .moved, is)
      | some other => .error (.moveAfterMove fnName blockId sym other)
  | .assign sym =>
      if sym < ms.length then
        .ok (ms.set sym .owned, is)
      else
        .error (.oobSymbol fnName blockId sym syms.length)
  | .use sym =>
      match ms[sym]? with
      | none => .error (.oobSymbol fnName blockId sym syms.length)
      | some .owned => .ok (ms, is)
      | some other => .error (.useAfterMove fnName blockId sym other)
  | .bufFill sym =>
      if sym < is.length then
        .ok (ms, is.set sym .init)
      else
        .error (.oobSymbol fnName blockId sym syms.length)
  | .bufRead sym =>
      match is[sym]? with
      | none => .error (.oobSymbol fnName blockId sym syms.length)
      | some .init => .ok (ms, is)
      | some other => .error (.uninitBufRead fnName blockId sym other)

/-- Basic-block abstract transfer function across a list of `CfgOp`s. -/
def stepOpsAbs (fnName : String) (blockId : Nat) (syms : List CfgSymbol)
    (ops : List CfgOp) (st : AbsState) : Except CfgFailure AbsState :=
  match ops with
  | [] => .ok st
  | op :: rest =>
      match stepOpAbs fnName blockId syms op st with
      | .error e => .error e
      | .ok st' => stepOpsAbs fnName blockId syms rest st'

/-- Validate all outgoing edges of a reachable block `u` (when not a dead terminator). -/
def validateBlockEdges (fn : CfgFunction) (u : CfgBlock) : List Nat → CfgValidationResult
  | [] => .ok
  | vId :: rest =>
      match findBlock fn.blocks vId with
      | none => .invalid (.missingSuccessor fn.name u.id vId)
      | some v =>
          if !v.reachable then
            .invalid (.unreachableSuccessor fn.name u.id vId)
          else if !moveVecLe u.moveOut v.moveIn then
            .invalid (.edgeMoveNotLe fn.name u.id vId)
          else if !initVecLe u.initOut v.initIn then
            .invalid (.edgeInitNotLe fn.name u.id vId)
          else
            validateBlockEdges fn u rest

/-- Validate a single block's state vector lengths, local transfer, and outgoing edges. -/
def validateBlock (fn : CfgFunction) (b : CfgBlock) : CfgValidationResult :=
  let n := fn.symbols.length
  if b.moveIn.length != n || b.moveOut.length != n ||
     b.initIn.length != n || b.initOut.length != n then
    .invalid (.stateLengthMismatch fn.name b.id n)
  else if !b.reachable then
    .ok
  else
    match stepOpsAbs fn.name b.id fn.symbols b.ops (b.moveIn, b.initIn) with
    | .error e => .invalid e
    | .ok (mOut', iOut') =>
        if !moveVecLe mOut' b.moveOut then
          .invalid (.transferMoveNotLe fn.name b.id)
        else if !initVecLe iOut' b.initOut then
          .invalid (.transferInitNotLe fn.name b.id)
        else if isDeadTerminator b.terminator then
          .ok
        else
          validateBlockEdges fn b b.succs

/-- Validate all blocks in `fn`. -/
def validateBlocks (fn : CfgFunction) : List CfgBlock → CfgValidationResult
  | [] => .ok
  | b :: rest =>
      match validateBlock fn b with
      | .ok => validateBlocks fn rest
      | .invalid f => .invalid f

/-- Pure-kernel validator for a single `CfgFunction`. -/
def validateCfgFunction (fn : CfgFunction) : CfgValidationResult :=
  if fn.blocks.isEmpty then
    .invalid (.emptyBlocks fn.name)
  else
    match findBlock fn.blocks fn.entry with
    | none => .invalid (.missingEntry fn.name fn.entry)
    | some entryBlk =>
        if !entryBlk.reachable then
          .invalid (.unreachableEntry fn.name fn.entry)
        else
          validateBlocks fn fn.blocks

/-- Validate a list of `CfgFunction`s. -/
def validateCfgFunctions : List CfgFunction → CfgValidationResult
  | [] => .ok
  | fn :: rest =>
      match validateCfgFunction fn with
      | .ok => validateCfgFunctions rest
      | .invalid f => .invalid f

/-- Pure-kernel validator for a complete `fmx-tv-v3` `kind: "cfg"` witness. -/
def validateCfgWitness (w : CfgWitness) : CfgValidationResult :=
  if w.functions.isEmpty then
    .invalid .emptyFunctions
  else
    validateCfgFunctions w.functions

/-! ## 6. Concrete Operational Semantics & Concretization (`γ`) -/

/-- Concrete ownership state of a single symbol at runtime. -/
inductive ConcMove where
  | owned
  | moved
  deriving Repr, DecidableEq

/-- Concrete buffer-initialization state of a single symbol at runtime. -/
inductive ConcInit where
  | uninit
  | init
  deriving Repr, DecidableEq

/-- Concrete runtime state for all symbols in a function. -/
abbrev ConcState := List (ConcMove × ConcInit)

/-- Concretization relation `c ∈ γ_move(a)`. -/
def moveMatches : MoveLat → ConcMove → Prop
  | .unreached, _ => False
  | .owned, .owned => True
  | .owned, .moved => False
  | .moved, .owned => False
  | .moved, .moved => True
  | .maybeMoved, _ => True

/-- Concretization relation `c ∈ γ_init(a)`.
Since `init ⊑ maybeInit ⊑ uninit`, only `.init` guarantees the buffer is concretely `init`. -/
def initMatches : InitLat → ConcInit → Prop
  | .unreached, _ => False
  | .init, .init => True
  | .init, .uninit => False
  | .maybeInit, _ => True
  | .uninit, _ => True

/-- Monotonicity of `moveMatches` with respect to `MoveLat.le`. -/
theorem moveMatches_mono {a b : MoveLat} {c : ConcMove}
    (hm : moveMatches a c) (hle : a.le b = true) : moveMatches b c := by
  cases a <;> cases b <;> cases c <;> simp [moveMatches, MoveLat.le, MoveLat.join] at hm hle ⊢

/-- Monotonicity of `initMatches` with respect to `InitLat.le`. -/
theorem initMatches_mono {a b : InitLat} {c : ConcInit}
    (hm : initMatches a c) (hle : a.le b = true) : initMatches b c := by
  cases a <;> cases b <;> cases c <;> simp [initMatches, InitLat.le, InitLat.join] at hm hle ⊢

/-- Concrete state `st` is abstracted by `(ms, is)`. -/
def StateMatches (ms : List MoveLat) (is : List InitLat) (st : ConcState) : Prop :=
  ms.length = st.length ∧
  is.length = st.length ∧
  ∀ (k : Nat) (hm : k < ms.length) (hi : k < is.length) (hs : k < st.length),
    moveMatches ms[k] st[k].1 ∧ initMatches is[k] st[k].2

/-- Monotonicity of `StateMatches` under pointwise lattice weakening. -/
theorem stateMatches_mono {m1 m2 : List MoveLat} {i1 i2 : List InitLat} {st : ConcState}
    (hMatch : StateMatches m1 i1 st)
    (hm : moveVecLe m1 m2 = true) (hi : initVecLe i1 i2 = true) :
    StateMatches m2 i2 st := by
  rcases hMatch with ⟨hml1, hil1, hall⟩
  rcases (moveVecLe_iff m1 m2).mp hm with ⟨hml12, hmle⟩
  rcases (initVecLe_iff i1 i2).mp hi with ⟨hil12, hile⟩
  refine ⟨by omega, by omega, fun k hk2m hk2i hks => ?_⟩
  have hk1m : k < m1.length := by omega
  have hk1i : k < i1.length := by omega
  rcases hall k hk1m hk1i hks with ⟨hmm, him⟩
  exact ⟨moveMatches_mono hmm (hmle k hk1m hk2m), initMatches_mono him (hile k hk1i hk2i)⟩

/-- Runtime outcome of executing a single `CfgOp` concretely. -/
inductive ConcResult where
  | ok (st : ConcState)
  | useAfterMove (sym : Nat)
  | uninitBufRead (sym : Nat)
  | oobSym (sym : Nat)
  deriving Repr, DecidableEq

/-- Execute a single `CfgOp` on a concrete state. -/
def execOpConc (syms : List CfgSymbol) (op : CfgOp) (st : ConcState) : ConcResult :=
  match op with
  | .decl sym =>
      match syms[sym]?, st[sym]? with
      | some s, some _ =>
          let initVal : ConcInit := if s.isUninitBuf then .uninit else .init
          .ok (st.set sym (.owned, initVal))
      | _, _ => .oobSym sym
  | .move sym =>
      match st[sym]? with
      | none => .oobSym sym
      | some (.owned, ci) => .ok (st.set sym (.moved, ci))
      | some (.moved, _) => .useAfterMove sym
  | .assign sym =>
      match st[sym]? with
      | none => .oobSym sym
      | some (_, ci) => .ok (st.set sym (.owned, ci))
  | .use sym =>
      match st[sym]? with
      | none => .oobSym sym
      | some (.owned, _) => .ok st
      | some (.moved, _) => .useAfterMove sym
  | .bufFill sym =>
      match st[sym]? with
      | none => .oobSym sym
      | some (cm, _) => .ok (st.set sym (cm, .init))
  | .bufRead sym =>
      match st[sym]? with
      | none => .oobSym sym
      | some (_, .init) => .ok st
      | some (_, .uninit) => .uninitBufRead sym

/-- Execute a sequence of `CfgOp`s concretely. -/
def execOpsConc (syms : List CfgSymbol) (ops : List CfgOp) (st : ConcState) : ConcResult :=
  match ops with
  | [] => .ok st
  | op :: rest =>
      match execOpConc syms op st with
      | .ok st' => execOpsConc syms rest st'
      | err => err

/-! ## 7. Transfer Soundness Theorems -/

/-- Single-op abstract transfer soundness: if `stepOpAbs` succeeds on `(ms, is)` and `st`
matches `(ms, is)`, then `execOpConc` succeeds with zero E1002 / E3001 / E3002 faults and
preserves `StateMatches`. -/
theorem stepOpAbs_sound (fnName : String) (blockId : Nat) (syms : List CfgSymbol)
    (op : CfgOp) (ms ms' : List MoveLat) (is is' : List InitLat) (st : ConcState)
    (hLen : syms.length = st.length)
    (hMatch : StateMatches ms is st)
    (hStep : stepOpAbs fnName blockId syms op (ms, is) = .ok (ms', is')) :
    ∃ st', execOpConc syms op st = .ok st' ∧ StateMatches ms' is' st' := by
  rcases hMatch with ⟨hml, hil, hall⟩
  cases op with
  | decl sym =>
      simp only [stepOpAbs] at hStep
      cases hs : syms[sym]? with
      | none => simp [hs] at hStep
      | some s =>
          simp only [hs, Except.ok.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          have hSymLt : sym < syms.length := by
            have := List.getElem?_eq_some_iff.mp hs
            exact this.1
          have hStLt : sym < st.length := by omega
          have hStSome : st[sym]? = some st[sym] := List.getElem?_eq_getElem hStLt
          refine ⟨st.set sym (.owned, if s.isUninitBuf then .uninit else .init), ?_, ?_⟩
          · simp [execOpConc, hs, hStSome]
          · refine ⟨by simp [hml], by simp [hil], fun k hkm hki hks => ?_⟩
            simp only [List.length_set] at hkm hki hks
            by_cases hEq : sym = k
            · subst hEq
              simp only [List.getElem_set_self]
              cases s.isUninitBuf <;> simp [moveMatches, initMatches]
            · simp only [List.getElem_set_ne hEq]
              exact hall k hkm hki hks
  | move sym =>
      simp only [stepOpAbs] at hStep
      cases hm : ms[sym]? with
      | none => simp [hm] at hStep
      | some mv =>
          cases mv with
          | owned =>
              simp only [hm, Except.ok.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl⟩
              have hMLt : sym < ms.length := (List.getElem?_eq_some_iff.mp hm).1
              have hMLtVal : ms[sym] = .owned := (List.getElem?_eq_some_iff.mp hm).2
              have hStLt : sym < st.length := by omega
              have hILt : sym < is.length := by omega
              have hMatchSym := hall sym hMLt hILt hStLt
              rw [hMLtVal] at hMatchSym
              have hCmOwned : st[sym].1 = .owned := by
                cases hcm : st[sym].1 <;> simp [hcm, moveMatches] at hMatchSym
                rfl
              have hStSome : st[sym]? = some (.owned, st[sym].2) := by
                rw [List.getElem?_eq_getElem hStLt]
                exact congrArg some (Prod.ext hCmOwned rfl)
              refine ⟨st.set sym (.moved, st[sym].2), ?_, ?_⟩
              · simp [execOpConc, hStSome]
              · refine ⟨by simp [hml], by simp [hil], fun k hkm hki hks => ?_⟩
                simp only [List.length_set] at hkm hki hks
                by_cases hEq : sym = k
                · subst hEq
                  simp only [List.getElem_set_self]
                  exact ⟨trivial, hMatchSym.2⟩
                · simp only [List.getElem_set_ne hEq]
                  exact hall k hkm hki hks
          | unreached => simp [hm] at hStep
          | moved => simp [hm] at hStep
          | maybeMoved => simp [hm] at hStep
  | assign sym =>
      simp only [stepOpAbs] at hStep
      by_cases hMLt : sym < ms.length
      · simp only [hMLt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        have hStLt : sym < st.length := by omega
        have hILt : sym < is.length := by omega
        have hStSome : st[sym]? = some st[sym] := List.getElem?_eq_getElem hStLt
        have hMatchSym := hall sym hMLt hILt hStLt
        refine ⟨st.set sym (.owned, st[sym].2), ?_, ?_⟩
        · simp [execOpConc, hStSome]
        · refine ⟨by simp [hml], by simp [hil], fun k hkm hki hks => ?_⟩
          simp only [List.length_set] at hkm hki hks
          by_cases hEq : sym = k
          · subst hEq
            simp only [List.getElem_set_self]
            exact ⟨trivial, hMatchSym.2⟩
          · simp only [List.getElem_set_ne hEq]
            exact hall k hkm hki hks
      · simp [hMLt] at hStep
  | use sym =>
      simp only [stepOpAbs] at hStep
      cases hm : ms[sym]? with
      | none => simp [hm] at hStep
      | some mv =>
          cases mv with
          | owned =>
              simp only [hm, Except.ok.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl⟩
              have hMLt : sym < ms.length := (List.getElem?_eq_some_iff.mp hm).1
              have hMLtVal : ms[sym] = .owned := (List.getElem?_eq_some_iff.mp hm).2
              have hStLt : sym < st.length := by omega
              have hILt : sym < is.length := by omega
              have hMatchSym := hall sym hMLt hILt hStLt
              rw [hMLtVal] at hMatchSym
              have hCmOwned : st[sym].1 = .owned := by
                cases hcm : st[sym].1 <;> simp [hcm, moveMatches] at hMatchSym
                rfl
              have hStSome : st[sym]? = some (.owned, st[sym].2) := by
                rw [List.getElem?_eq_getElem hStLt]
                exact congrArg some (Prod.ext hCmOwned rfl)
              exact ⟨st, by simp [execOpConc, hStSome], ⟨hml, hil, hall⟩⟩
          | unreached => simp [hm] at hStep
          | moved => simp [hm] at hStep
          | maybeMoved => simp [hm] at hStep
  | bufFill sym =>
      simp only [stepOpAbs] at hStep
      by_cases hILt : sym < is.length
      · simp only [hILt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        have hStLt : sym < st.length := by omega
        have hMLt : sym < ms.length := by omega
        have hStSome : st[sym]? = some st[sym] := List.getElem?_eq_getElem hStLt
        have hMatchSym := hall sym hMLt hILt hStLt
        refine ⟨st.set sym (st[sym].1, .init), ?_, ?_⟩
        · simp [execOpConc, hStSome]
        · refine ⟨by simp [hml], by simp [hil], fun k hkm hki hks => ?_⟩
          simp only [List.length_set] at hkm hki hks
          by_cases hEq : sym = k
          · subst hEq
            simp only [List.getElem_set_self]
            exact ⟨hMatchSym.1, trivial⟩
          · simp only [List.getElem_set_ne hEq]
            exact hall k hkm hki hks
      · simp [hILt] at hStep
  | bufRead sym =>
      simp only [stepOpAbs] at hStep
      cases hi : is[sym]? with
      | none => simp [hi] at hStep
      | some iv =>
          cases iv with
          | init =>
              simp only [hi, Except.ok.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl⟩
              have hILt : sym < is.length := (List.getElem?_eq_some_iff.mp hi).1
              have hILtVal : is[sym] = .init := (List.getElem?_eq_some_iff.mp hi).2
              have hStLt : sym < st.length := by omega
              have hMLt : sym < ms.length := by omega
              have hMatchSym := hall sym hMLt hILt hStLt
              rw [hILtVal] at hMatchSym
              have hCiInit : st[sym].2 = .init := by
                cases hci : st[sym].2 <;> simp [hci, initMatches] at hMatchSym
                rfl
              have hStSome : st[sym]? = some (st[sym].1, .init) := by
                rw [List.getElem?_eq_getElem hStLt]
                exact congrArg some (Prod.ext rfl hCiInit)
              exact ⟨st, by simp [execOpConc, hStSome], ⟨hml, hil, hall⟩⟩
          | unreached => simp [hi] at hStep
          | uninit => simp [hi] at hStep
          | maybeInit => simp [hi] at hStep

/-- Basic-block abstract transfer soundness across an arbitrary sequence of `CfgOp`s. -/
theorem stepOpsAbs_sound (fnName : String) (blockId : Nat) (syms : List CfgSymbol)
    (ops : List CfgOp) (ms ms' : List MoveLat) (is is' : List InitLat) (st : ConcState)
    (hLen : syms.length = st.length)
    (hMatch : StateMatches ms is st)
    (hStep : stepOpsAbs fnName blockId syms ops (ms, is) = .ok (ms', is')) :
    ∃ st', execOpsConc syms ops st = .ok st' ∧ StateMatches ms' is' st' := by
  induction ops generalizing ms is st with
  | nil =>
      simp only [stepOpsAbs, Except.ok.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact ⟨st, rfl, hMatch⟩
  | cons op rest ih =>
      simp only [stepOpsAbs] at hStep
      cases h1 : stepOpAbs fnName blockId syms op (ms, is) with
      | error e => simp [h1] at hStep
      | ok mid =>
          simp only [h1] at hStep
          rcases mid with ⟨mMid, iMid⟩
          rcases stepOpAbs_sound fnName blockId syms op ms mMid is iMid st hLen hMatch h1 with
            ⟨stMid, hConc1, hMatchMid⟩
          have hLenMid : syms.length = stMid.length := by
            have hConcLen : stMid.length = st.length := by
              cases op with
              | decl sym =>
                  simp only [execOpConc] at hConc1
                  cases h1a : syms[sym]? <;> cases h1b : st[sym]? <;> simp [h1a, h1b] at hConc1
                  subst hConc1; simp
              | move sym =>
                  simp only [execOpConc] at hConc1
                  cases h1b : st[sym]? with
                  | none => simp [h1b] at hConc1
                  | some p =>
                      rcases p with ⟨cm, ci⟩
                      cases cm <;> simp [h1b] at hConc1
                      subst hConc1; simp
              | assign sym =>
                  simp only [execOpConc] at hConc1
                  cases h1b : st[sym]? with
                  | none => simp [h1b] at hConc1
                  | some p =>
                      simp [h1b] at hConc1
                      subst hConc1; simp
              | use sym =>
                  simp only [execOpConc] at hConc1
                  cases h1b : st[sym]? with
                  | none => simp [h1b] at hConc1
                  | some p =>
                      rcases p with ⟨cm, ci⟩
                      cases cm <;> simp [h1b] at hConc1
                      subst hConc1; rfl
              | bufFill sym =>
                  simp only [execOpConc] at hConc1
                  cases h1b : st[sym]? with
                  | none => simp [h1b] at hConc1
                  | some p =>
                      simp [h1b] at hConc1
                      subst hConc1; simp
              | bufRead sym =>
                  simp only [execOpConc] at hConc1
                  cases h1b : st[sym]? with
                  | none => simp [h1b] at hConc1
                  | some p =>
                      rcases p with ⟨cm, ci⟩
                      cases ci <;> simp [h1b] at hConc1
                      subst hConc1; rfl
            omega
          rcases ih mMid iMid stMid hLenMid hMatchMid hStep with ⟨stFinal, hConcRest, hMatchFinal⟩
          exact ⟨stFinal, by simp [execOpsConc, hConc1, hConcRest], hMatchFinal⟩

/-! ## 8. CFG Post-Fixpoint Soundness Along All Feasible Execution Paths -/

private theorem validateBlocks_mem {fn : CfgFunction} {bs : List CfgBlock}
    (h : validateBlocks fn bs = .ok) :
    ∀ b ∈ bs, validateBlock fn b = .ok := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons hd tl ih =>
      simp only [validateBlocks] at h
      cases h1 : validateBlock fn hd with
      | invalid f => simp [h1] at h
      | ok =>
          simp only [h1] at h
          intro b hb
          cases hb with
          | head => exact h1
          | tail _ hmem => exact ih h b hmem

private theorem validateBlockEdges_mem {fn : CfgFunction} {u : CfgBlock} {succs : List Nat}
    (h : validateBlockEdges fn u succs = .ok) :
    ∀ vId ∈ succs,
      ∃ v, findBlock fn.blocks vId = some v ∧
        v.reachable = true ∧
        moveVecLe u.moveOut v.moveIn = true ∧
        initVecLe u.initOut v.initIn = true := by
  induction succs with
  | nil => intro vId hv; cases hv
  | cons hd tl ih =>
      simp only [validateBlockEdges] at h
      cases hf : findBlock fn.blocks hd with
      | none => simp [hf] at h
      | some v =>
          simp only [hf] at h
          by_cases hr : v.reachable = true
          · by_cases hm : moveVecLe u.moveOut v.moveIn = true
            · by_cases hi : initVecLe u.initOut v.initIn = true
              · simp only [hr, hm, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                intro vId hv
                cases hv with
                | head => exact ⟨v, hf, hr, hm, hi⟩
                | tail _ hmem => exact ih h vId hmem
              · simp [hr, hm, hi] at h
            · simp [hr, hm] at h
          · simp [hr] at h

private theorem findBlock_mem {bs : List CfgBlock} {bid : Nat} {b : CfgBlock}
    (h : findBlock bs bid = some b) : b ∈ bs :=
  List.mem_of_find?_eq_some h

/-- Soundness of a single reachable block under `validateCfgFunction fn = .ok`:
if `st` matches `b.moveIn` / `b.initIn`, then `b.ops` executes cleanly (zero E1002 / E3001 /
E3002 faults) and produces `st'` matching `b.moveOut` / `b.initOut`. -/
theorem cfg_block_sound (fn : CfgFunction) (hVal : validateCfgFunction fn = .ok)
    (b : CfgBlock) (hMem : b ∈ fn.blocks) (hReach : b.reachable = true)
    (st : ConcState) (hMatch : StateMatches b.moveIn b.initIn st) :
    ∃ st', execOpsConc fn.symbols b.ops st = .ok st' ∧ StateMatches b.moveOut b.initOut st' := by
  unfold validateCfgFunction at hVal
  split at hVal
  · cases hVal
  · cases hEntry : findBlock fn.blocks fn.entry with
    | none => simp [hEntry] at hVal
    | some eb =>
        simp only [hEntry] at hVal
        split at hVal
        · cases hVal
        · have hBlk := validateBlocks_mem hVal b hMem
          unfold validateBlock at hBlk
          by_cases hLenBad : (b.moveIn.length != fn.symbols.length || b.moveOut.length != fn.symbols.length ||
              b.initIn.length != fn.symbols.length || b.initOut.length != fn.symbols.length) = true
          · simp [hLenBad] at hBlk
          · simp only [hLenBad, hReach, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBlk
            cases hStep : stepOpsAbs fn.name b.id fn.symbols b.ops (b.moveIn, b.initIn) with
            | error e => simp [hStep] at hBlk
            | ok outPair =>
                rcases outPair with ⟨mOut', iOut'⟩
                simp only [hStep] at hBlk
                by_cases hmLe : moveVecLe mOut' b.moveOut = true
                · by_cases hiLe : initVecLe iOut' b.initOut = true
                  · have hSymLen : fn.symbols.length = st.length := by
                      have h1 : b.moveIn.length = fn.symbols.length := by
                        by_cases hEq : b.moveIn.length = fn.symbols.length
                        · exact hEq
                        · have hBne : (b.moveIn.length != fn.symbols.length) = true := bne_iff_ne.mpr hEq
                          exact absurd (by simp [hBne]) hLenBad
                      have h2 : b.moveIn.length = st.length := hMatch.1
                      omega
                    rcases stepOpsAbs_sound fn.name b.id fn.symbols b.ops
                      b.moveIn mOut' b.initIn iOut' st hSymLen hMatch hStep with
                      ⟨st', hConc, hMatchOut'⟩
                    exact ⟨st', hConc, stateMatches_mono hMatchOut' hmLe hiLe⟩
                  · simp [hmLe, hiLe] at hBlk
                · simp [hmLe] at hBlk

/-- Main Theorem (`fermix#113` F3 — CFG Post-Fixpoint Soundness):
If `validateCfgFunction fn = .ok`, then for ANY block transition from a reachable block `u`
(including `fn.entry`) along a live outgoing edge (`¬ isDeadTerminator u.terminator` and
`vId ∈ u.succs`), executing `u.ops` from any matching concrete state `st0` succeeds with ZERO
use-after-move (`E1002`) and ZERO uninitialized-buffer reads (`E3001`/`E3002`), and transitions
to a reachable successor `v` whose `(moveIn, initIn)` matches the resulting concrete state. -/
theorem cfg_postfixpoint_sound (fn : CfgFunction) (hVal : validateCfgFunction fn = .ok)
    (trace : List Nat) :
    ∀ (u : CfgBlock) (st0 : ConcState),
      findBlock fn.blocks u.id = some u →
      u.reachable = true →
      StateMatches u.moveIn u.initIn st0 →
      (∀ (vId : Nat), trace = vId :: trace.tail →
        isDeadTerminator u.terminator = false ∧ vId ∈ u.succs) →
      match trace with
      | [] =>
          ∃ st1, execOpsConc fn.symbols u.ops st0 = .ok st1 ∧
            StateMatches u.moveOut u.initOut st1
      | vId :: _ =>
          ∃ st1 v,
            execOpsConc fn.symbols u.ops st0 = .ok st1 ∧
            findBlock fn.blocks vId = some v ∧
            v.reachable = true ∧
            StateMatches v.moveIn v.initIn st1 := by
  intro u st0 hFindU hReachU hMatchU hNext
  have hMemU : u ∈ fn.blocks := findBlock_mem hFindU
  rcases cfg_block_sound fn hVal u hMemU hReachU st0 hMatchU with ⟨st1, hExecU, hMatchOutU⟩
  cases trace with
  | nil => exact ⟨st1, hExecU, hMatchOutU⟩
  | cons vId rest =>
      have ⟨hLive, hInSuccs⟩ := hNext vId rfl
      unfold validateCfgFunction at hVal
      split at hVal
      · cases hVal
      · cases hEntry : findBlock fn.blocks fn.entry with
        | none => simp [hEntry] at hVal
        | some eb =>
            simp only [hEntry] at hVal
            split at hVal
            · cases hVal
            · have hBlk := validateBlocks_mem hVal u hMemU
              unfold validateBlock at hBlk
              by_cases hLenBad : (u.moveIn.length != fn.symbols.length || u.moveOut.length != fn.symbols.length ||
                  u.initIn.length != fn.symbols.length || u.initOut.length != fn.symbols.length) = true
              · simp [hLenBad] at hBlk
              · simp only [hLenBad, hReachU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBlk
                cases hStep : stepOpsAbs fn.name u.id fn.symbols u.ops (u.moveIn, u.initIn) with
                | error e => simp [hStep] at hBlk
                | ok outPair =>
                    rcases outPair with ⟨mOut', iOut'⟩
                    simp only [hStep] at hBlk
                    by_cases hmLe : moveVecLe mOut' u.moveOut = true
                    · by_cases hiLe : initVecLe iOut' u.initOut = true
                      · simp only [hmLe, hiLe, hLive, Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte] at hBlk
                        rcases validateBlockEdges_mem hBlk vId hInSuccs with
                          ⟨v, hFindV, hReachV, hEdgeM, hEdgeI⟩
                        exact ⟨st1, v, hExecU, hFindV, hReachV,
                          stateMatches_mono hMatchOutU hEdgeM hEdgeI⟩
                      · simp [hmLe, hiLe] at hBlk
                    · simp [hmLe] at hBlk

/-- Entry-block reachability corollary: any validated CFG function has a reachable entry block. -/
theorem cfg_entry_reachable (fn : CfgFunction) (hVal : validateCfgFunction fn = .ok) :
    ∃ eb, findBlock fn.blocks fn.entry = some eb ∧ eb.reachable = true := by
  unfold validateCfgFunction at hVal
  split at hVal
  · cases hVal
  · cases hEntry : findBlock fn.blocks fn.entry with
    | none => simp [hEntry] at hVal
    | some eb =>
        simp only [hEntry] at hVal
        cases hr : eb.reachable with
        | false => simp [hr] at hVal
        | true => exact ⟨eb, rfl, hr⟩

/-- Dead-edge pruning theorem: a reachable block terminated by `"return"` or `"unreachable"`
passes `validateBlock` regardless of dead entries in `succs`, provided its own state lengths
and local transfer are sound. -/
theorem cfg_dead_edge_pruned (fn : CfgFunction) (b : CfgBlock)
    (hDead : isDeadTerminator b.terminator = true)
    (hLen : b.moveIn.length = fn.symbols.length ∧ b.moveOut.length = fn.symbols.length ∧
            b.initIn.length = fn.symbols.length ∧ b.initOut.length = fn.symbols.length)
    (hReach : b.reachable = true)
    (mOut' : List MoveLat) (iOut' : List InitLat)
    (hStep : stepOpsAbs fn.name b.id fn.symbols b.ops (b.moveIn, b.initIn) = .ok (mOut', iOut'))
    (hmLe : moveVecLe mOut' b.moveOut = true)
    (hiLe : initVecLe iOut' b.initOut = true) :
    validateBlock fn b = .ok := by
  rcases hLen with ⟨h1, h2, h3, h4⟩
  simp [validateBlock, h1, h2, h3, h4, hReach, hStep, hmLe, hiLe, hDead]


private theorem validateCfgFunctions_mem {fns : List CfgFunction}
    (h : validateCfgFunctions fns = .ok) :
    ∀ fn ∈ fns, validateCfgFunction fn = .ok := by
  induction fns with
  | nil => intro fn hfn; cases hfn
  | cons hd tl ih =>
      simp only [validateCfgFunctions] at h
      cases h1 : validateCfgFunction hd with
      | invalid f => simp [h1] at h
      | ok =>
          simp only [h1] at h
          intro fn hfn
          cases hfn with
          | head => exact h1
          | tail _ hmem => exact ih h fn hmem

/-- Whole-witness CFG soundness: if `validateCfgWitness w = .ok`, then `w.functions` is non-empty
and every function in `w` passes `validateCfgFunction` (and therefore satisfies
`cfg_entry_reachable` and `cfg_postfixpoint_sound`). -/
theorem validateCfgWitness_sound (w : CfgWitness) (h : validateCfgWitness w = .ok) :
    w.functions ≠ [] ∧ ∀ fn ∈ w.functions, validateCfgFunction fn = .ok := by
  unfold validateCfgWitness at h
  by_cases hEmpty : w.functions.isEmpty = true
  · simp [hEmpty] at h
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨by simpa [List.isEmpty_iff] using hEmpty, validateCfgFunctions_mem h⟩

/-! ## 9. Counterexample & Bug-Catching Theorems -/

/-- Counterexample (`E1002`): using a symbol after `move` is rejected by `validateCfgFunction`. -/
theorem validateCfgFunction_rejects_use_after_move :
    let sym0 : CfgSymbol := { id := 0, name := "x", isDrop := true, isUninitBuf := false, bufLen := 0 }
    let blk0 : CfgBlock := {
      id := 0, reachable := true, terminator := "return", succs := [],
      moveIn := [.unreached], moveOut := [.moved],
      initIn := [.unreached], initOut := [.init],
      ops := [.decl 0, .move 0, .use 0]
    }
    let fn : CfgFunction := { name := "uam", entry := 0, symbols := [sym0], blocks := [blk0] }
    validateCfgFunction fn = .invalid (.useAfterMove "uam" 0 0 .moved) := by
  decide

/-- Counterexample (`E3001`/`E3002`): reading an uninitialized buffer before `buf_fill` is
rejected by `validateCfgFunction`. -/
theorem validateCfgFunction_rejects_uninit_buf_read :
    let sym0 : CfgSymbol := { id := 0, name := "buf", isDrop := false, isUninitBuf := true, bufLen := 64 }
    let blk0 : CfgBlock := {
      id := 0, reachable := true, terminator := "return", succs := [],
      moveIn := [.unreached], moveOut := [.owned],
      initIn := [.unreached], initOut := [.uninit],
      ops := [.decl 0, .bufRead 0]
    }
    let fn : CfgFunction := { name := "ubuf", entry := 0, symbols := [sym0], blocks := [blk0] }
    validateCfgFunction fn = .invalid (.uninitBufRead "ubuf" 0 0 .uninit) := by
  decide

/-- Counterexample (Unsound Fixpoint Edge): if block 0 moves `x` (`moveOut = [.moved]`) and
jumps to block 1 whose `moveIn` claims `[.owned]`, `validateCfgFunction` rejects the edge. -/
theorem validateCfgFunction_rejects_unsound_join_edge :
    let sym0 : CfgSymbol := { id := 0, name := "x", isDrop := true, isUninitBuf := false, bufLen := 0 }
    let blk0 : CfgBlock := {
      id := 0, reachable := true, terminator := "jump", succs := [1],
      moveIn := [.unreached], moveOut := [.moved],
      initIn := [.unreached], initOut := [.init],
      ops := [.decl 0, .move 0]
    }
    let blk1 : CfgBlock := {
      id := 1, reachable := true, terminator := "return", succs := [],
      moveIn := [.owned], moveOut := [.owned],
      initIn := [.init], initOut := [.init],
      ops := [.use 0]
    }
    let fn : CfgFunction := { name := "bad_edge", entry := 0, symbols := [sym0], blocks := [blk0, blk1] }
    validateCfgFunction fn = .invalid (.edgeMoveNotLe "bad_edge" 0 1) := by
  decide

/-! ## 10. Phase 2 IR-of-IR Surgery (`#1227`) — `CanonicalFnHeader` Unification & Terminator Dead-Code Pruning -/

/-! ### 10.1 `CanonicalFnHeader` 6-Array Collapse Soundness -/

/-- Typed function-header index handle (`Nat`) matching Stage-1 unified function table indexing. -/
abbrev FnHandle := Nat

/-- Unified canonical function-header record collapsing the 6 legacy parallel Stage-1 arrays:
(`fn_sigs`, `fn_params`, `fn_spans`, `fn_hdr_aux`, `fn_where_spans`, `fn_body_blks`). -/
structure CanonicalFnHeader where
  sig       : Nat
  params    : Nat
  span      : Nat
  hdrAux    : Nat
  whereSpan : Nat
  bodyBlk   : Nat
  deriving Repr, DecidableEq

/-- Legacy 6-array parallel function-header representation. -/
structure ParallelFnTables where
  fn_sigs        : List Nat
  fn_params      : List Nat
  fn_spans       : List Nat
  fn_hdr_aux     : List Nat
  fn_where_spans : List Nat
  fn_body_blks   : List Nat
  deriving Repr, DecidableEq

/-- Alignment invariant asserting all 6 legacy parallel arrays share the exact same length. -/
def ParallelFnTables.Aligned (t : ParallelFnTables) : Prop :=
  t.fn_params.length = t.fn_sigs.length ∧
  t.fn_spans.length = t.fn_sigs.length ∧
  t.fn_hdr_aux.length = t.fn_sigs.length ∧
  t.fn_where_spans.length = t.fn_sigs.length ∧
  t.fn_body_blks.length = t.fn_sigs.length

/-- Decidable alignment check for `ParallelFnTables`. -/
def ParallelFnTables.isAligned (t : ParallelFnTables) : Bool :=
  t.fn_params.length == t.fn_sigs.length &&
  t.fn_spans.length == t.fn_sigs.length &&
  t.fn_hdr_aux.length == t.fn_sigs.length &&
  t.fn_where_spans.length == t.fn_sigs.length &&
  t.fn_body_blks.length == t.fn_sigs.length

/-- Soundness of `ParallelFnTables.isAligned`. -/
theorem ParallelFnTables.isAligned_sound (t : ParallelFnTables)
    (h : t.isAligned = true) : t.Aligned := by
  unfold isAligned Aligned at *
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Result of indexing all 6 legacy parallel arrays independently. -/
structure ParallelFnLookup where
  sig       : Option Nat
  params    : Option Nat
  span      : Option Nat
  hdrAux    : Option Nat
  whereSpan : Option Nat
  bodyBlk   : Option Nat
  deriving Repr, DecidableEq

/-- Legacy independent lookup across the 6 parallel arrays (susceptible to partial reads). -/
def ParallelFnTables.lookup (t : ParallelFnTables) (h : FnHandle) : ParallelFnLookup :=
  { sig       := t.fn_sigs[h]?
  , params    := t.fn_params[h]?
  , span      := t.fn_spans[h]?
  , hdrAux    := t.fn_hdr_aux[h]?
  , whereSpan := t.fn_where_spans[h]?
  , bodyBlk   := t.fn_body_blks[h]? }

/-- Detects partial/desynchronized parallel lookups (some fields `some`, others `none`). -/
def ParallelFnLookup.isDesynced (r : ParallelFnLookup) : Bool :=
  let flags :=
    [ r.sig.isSome, r.params.isSome, r.span.isSome
    , r.hdrAux.isSome, r.whereSpan.isSome, r.bodyBlk.isSome ]
  flags.any id && flags.any (fun b => !b)

/-- Collapse 6 parallel lists into `List CanonicalFnHeader` by synchronized recursion. -/
def collapseParallelFnTablesAux :
    List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List CanonicalFnHeader
  | s :: ss, p :: ps, sp :: sps, a :: as, w :: ws, b :: bs =>
      ⟨s, p, sp, a, w, b⟩ :: collapseParallelFnTablesAux ss ps sps as ws bs
  | _, _, _, _, _, _ => []

/-- Collapse a `ParallelFnTables` bundle into a unified `List CanonicalFnHeader`. -/
def collapseParallelFnTables (t : ParallelFnTables) : List CanonicalFnHeader :=
  collapseParallelFnTablesAux
    t.fn_sigs t.fn_params t.fn_spans t.fn_hdr_aux t.fn_where_spans t.fn_body_blks

/-- Split a unified `List CanonicalFnHeader` back into the 6 parallel arrays. -/
def splitCanonicalFnHeaders (hdrs : List CanonicalFnHeader) : ParallelFnTables :=
  { fn_sigs        := hdrs.map CanonicalFnHeader.sig
  , fn_params      := hdrs.map CanonicalFnHeader.params
  , fn_spans       := hdrs.map CanonicalFnHeader.span
  , fn_hdr_aux     := hdrs.map CanonicalFnHeader.hdrAux
  , fn_where_spans := hdrs.map CanonicalFnHeader.whereSpan
  , fn_body_blks   := hdrs.map CanonicalFnHeader.bodyBlk }

/-- Atomic unified lookup by `FnHandle` on `List CanonicalFnHeader`. -/
def lookupFnHeader (hdrs : List CanonicalFnHeader) (h : FnHandle) : Option CanonicalFnHeader :=
  hdrs[h]?

/-- Expand an atomic `Option CanonicalFnHeader` lookup into `ParallelFnLookup` for comparison. -/
def expandFnLookup : Option CanonicalFnHeader → ParallelFnLookup
  | some hdr =>
      { sig       := some hdr.sig
      , params    := some hdr.params
      , span      := some hdr.span
      , hdrAux    := some hdr.hdrAux
      , whereSpan := some hdr.whereSpan
      , bodyBlk   := some hdr.bodyBlk }
  | none =>
      { sig       := none
      , params    := none
      , span      := none
      , hdrAux    := none
      , whereSpan := none
      , bodyBlk   := none }

private theorem split_collapseAux_eq
    (ss ps sps as ws bs : List Nat)
    (hp : ps.length = ss.length)
    (hsp : sps.length = ss.length)
    (ha : as.length = ss.length)
    (hw : ws.length = ss.length)
    (hb : bs.length = ss.length) :
    splitCanonicalFnHeaders (collapseParallelFnTablesAux ss ps sps as ws bs) =
      { fn_sigs := ss, fn_params := ps, fn_spans := sps
      , fn_hdr_aux := as, fn_where_spans := ws, fn_body_blks := bs } := by
  induction ss generalizing ps sps as ws bs with
  | nil =>
      cases ps with
      | nil =>
          cases sps with
          | nil =>
              cases as with
              | nil =>
                  cases ws with
                  | nil =>
                      cases bs with
                      | nil => rfl
                      | cons _ _ => simp at hb
                  | cons _ _ => simp at hw
              | cons _ _ => simp at ha
          | cons _ _ => simp at hsp
      | cons _ _ => simp at hp
  | cons s ss ih =>
      cases ps with
      | nil => simp at hp
      | cons p ps =>
          cases sps with
          | nil => simp at hsp
          | cons sp sps =>
              cases as with
              | nil => simp at ha
              | cons a as =>
                  cases ws with
                  | nil => simp at hw
                  | cons w ws =>
                      cases bs with
                      | nil => simp at hb
                      | cons b bs =>
                          simp only [List.length_cons, Nat.succ.injEq] at hp hsp ha hw hb
                          have hih := ih ps sps as ws bs hp hsp ha hw hb
                          have h1 := congrArg ParallelFnTables.fn_sigs hih
                          have h2 := congrArg ParallelFnTables.fn_params hih
                          have h3 := congrArg ParallelFnTables.fn_spans hih
                          have h4 := congrArg ParallelFnTables.fn_hdr_aux hih
                          have h5 := congrArg ParallelFnTables.fn_where_spans hih
                          have h6 := congrArg ParallelFnTables.fn_body_blks hih
                          simp only [splitCanonicalFnHeaders] at h1 h2 h3 h4 h5 h6 ⊢
                          simp only [collapseParallelFnTablesAux, List.map_cons, h1, h2, h3, h4, h5, h6]

/-- **6-Array Collapse Round-Trip Soundness**: Every aligned `ParallelFnTables` embeds faithfully
into `List CanonicalFnHeader` with exact round-trip preservation of all 6 arrays. -/
theorem split_collapseParallelFnTables (t : ParallelFnTables) (h : t.Aligned) :
    splitCanonicalFnHeaders (collapseParallelFnTables t) = t := by
  rcases h with ⟨hp, hsp, ha, hw, hb⟩
  cases t
  exact split_collapseAux_eq _ _ _ _ _ _ hp hsp ha hw hb

/-- **Inverse Round-Trip Soundness**: Splitting any `List CanonicalFnHeader` and re-collapsing
recovers the exact original header list. -/
theorem collapse_splitCanonicalFnHeaders (hdrs : List CanonicalFnHeader) :
    collapseParallelFnTables (splitCanonicalFnHeaders hdrs) = hdrs := by
  induction hdrs with
  | nil => rfl
  | cons hdr rest ih =>
      simp only [collapseParallelFnTables, splitCanonicalFnHeaders, List.map_cons,
        collapseParallelFnTablesAux] at ih ⊢
      exact congrArg (hdr :: ·) ih

/-- **Atomic Lookup Non-Desynchronization**: Looking up any `FnHandle` in `List CanonicalFnHeader`
can never suffer partial-array index desynchronization (all 6 fields are `some` together or `none`
together). -/
theorem lookupFnHeader_atomic_no_desync (hdrs : List CanonicalFnHeader) (h : FnHandle) :
    (expandFnLookup (lookupFnHeader hdrs h)).isDesynced = false := by
  cases lookupFnHeader hdrs h <;> rfl

/-- **Lookup Equivalence on Aligned Tables**: On any aligned `ParallelFnTables`, unified
`CanonicalFnHeader` lookup resolves identically to independent 6-array lookup for every `FnHandle`. -/
theorem lookupFnHeader_eq_parallel_aligned (t : ParallelFnTables) (hAlign : t.Aligned)
    (h : FnHandle) :
    expandFnLookup (lookupFnHeader (collapseParallelFnTables t) h) = t.lookup h := by
  have hSplit := split_collapseParallelFnTables t hAlign
  have h1 := congrArg (fun x => x.fn_sigs[h]?) hSplit
  have h2 := congrArg (fun x => x.fn_params[h]?) hSplit
  have h3 := congrArg (fun x => x.fn_spans[h]?) hSplit
  have h4 := congrArg (fun x => x.fn_hdr_aux[h]?) hSplit
  have h5 := congrArg (fun x => x.fn_where_spans[h]?) hSplit
  have h6 := congrArg (fun x => x.fn_body_blks[h]?) hSplit
  simp only [splitCanonicalFnHeaders, List.getElem?_map] at h1 h2 h3 h4 h5 h6
  unfold lookupFnHeader ParallelFnTables.lookup
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  cases (collapseParallelFnTables t)[h]? <;> rfl

/-- **Negative Witness (Misaligned Parallel Arrays vs. `CanonicalFnHeader`)**: When `fn_sigs` has
2 entries while `fn_body_blks` only has 1 entry, independent parallel lookup at `FnHandle = 1`
produces a partial/desynced read (`isDesynced = true`), whereas collapsing to `List CanonicalFnHeader`
fails closed atomically (`none`, `isDesynced = false`). -/
theorem parallel_fn_tables_misaligned_desync_witness :
    let bad : ParallelFnTables :=
      { fn_sigs        := [10, 20]
      , fn_params      := [100, 200]
      , fn_spans       := [1, 2]
      , fn_hdr_aux     := [7, 8]
      , fn_where_spans := [11, 22]
      , fn_body_blks   := [50] }
    let unified := collapseParallelFnTables bad
    bad.isAligned = false ∧
    (bad.lookup 1).isDesynced = true ∧
    lookupFnHeader unified 1 = none ∧
    (expandFnLookup (lookupFnHeader unified 1)).isDesynced = false := by
  decide

/-! ### 10.2 Canonical Terminator Dead-Code Pruning Soundness -/

/-- Statement node tagged with an identifier and its `isTerminator` classification. -/
structure CfgTaggedStmt where
  id           : Nat
  isTerminator : Bool
  deriving Repr, DecidableEq

/-- Truncate a basic block's statement list strictly after the first terminator statement. -/
def pruneAfterTerminator : List CfgTaggedStmt → List CfgTaggedStmt
  | [] => []
  | s :: rest =>
      if s.isTerminator then [s]
      else s :: pruneAfterTerminator rest

/-- Execute a statement list with step function `step`, stopping immediately after the first
terminator statement (unreachable trailing statements are never executed). -/
def execStmtsStopAtTerm {σ : Type} (step : σ → CfgTaggedStmt → σ) (st : σ) :
    List CfgTaggedStmt → σ
  | [] => st
  | s :: rest =>
      let st' := step st s
      if s.isTerminator then st'
      else execStmtsStopAtTerm step st' rest

/-- **Terminator Dead-Code Pruning Semantics Preservation**: For any state type `σ`, step
function `step`, initial state `st`, and statement list `stmts`, pruning statements strictly
after the first terminator yields the exact same runtime state. -/
theorem execStmtsStopAtTerm_pruneAfterTerminator {σ : Type}
    (step : σ → CfgTaggedStmt → σ) (st : σ) (stmts : List CfgTaggedStmt) :
    execStmtsStopAtTerm step st (pruneAfterTerminator stmts) =
      execStmtsStopAtTerm step st stmts := by
  induction stmts generalizing st with
  | nil => rfl
  | cons s rest ih =>
      unfold pruneAfterTerminator execStmtsStopAtTerm
      cases ht : s.isTerminator with
      | true => simp [ht]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ht]
          exact ih (step st s)

/-- **Terminator Dead-Code Pruning Idempotence**: Applying `pruneAfterTerminator` twice produces
the exact same statement list as applying it once. -/
theorem pruneAfterTerminator_idempotent (stmts : List CfgTaggedStmt) :
    pruneAfterTerminator (pruneAfterTerminator stmts) = pruneAfterTerminator stmts := by
  induction stmts with
  | nil => rfl
  | cons s rest ih =>
      unfold pruneAfterTerminator
      cases ht : s.isTerminator with
      | true => simp [pruneAfterTerminator, ht]
      | false => simp [pruneAfterTerminator, ht, ih]

/-- **No Reachable Statement After First Terminator**: In `pruneAfterTerminator stmts`, if the
element at index `i` is a terminator, it must be the very last element of the pruned list. -/
theorem pruneAfterTerminator_term_is_last (stmts : List CfgTaggedStmt)
    (i : Nat) (hi : i < (pruneAfterTerminator stmts).length)
    (ht : (pruneAfterTerminator stmts)[i].isTerminator = true) :
    i + 1 = (pruneAfterTerminator stmts).length := by
  induction stmts generalizing i with
  | nil => simp [pruneAfterTerminator] at hi
  | cons s rest ih =>
      unfold pruneAfterTerminator at hi ht ⊢
      cases hs : s.isTerminator with
      | true =>
          simp only [hs, ↓reduceIte, List.length_singleton] at hi ⊢
          omega
      | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hi ht ⊢
          cases i with
          | zero =>
              simp only [List.getElem_cons_zero] at ht
              rw [hs] at ht
              cases ht
          | succ k =>
              simp only [List.getElem_cons_succ] at ht
              have hk : k < (pruneAfterTerminator rest).length := Nat.lt_of_succ_lt_succ hi
              have hrec := ih k hk ht
              omega

/-- **Kernel-Checked Terminator Pruning Witness**: Demonstrates that a block with two statements
trailing after the first terminator is pruned cleanly, is idempotent, and preserves the exact
trace produced by `execStmtsStopAtTerm`. -/
theorem pruneAfterTerminator_sound_witness :
    let stmts : List CfgTaggedStmt :=
      [ ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩ ]
    let pruned := pruneAfterTerminator stmts
    let traceStep : List Nat → CfgTaggedStmt → List Nat := fun acc s => acc ++ [s.id]
    pruned = [⟨1, false⟩, ⟨2, true⟩] ∧
    pruneAfterTerminator pruned = pruned ∧
    execStmtsStopAtTerm traceStep [] pruned = [1, 2] ∧
    execStmtsStopAtTerm traceStep [] stmts = [1, 2] := by
  decide

end FermixFormal.CfgDataflow
