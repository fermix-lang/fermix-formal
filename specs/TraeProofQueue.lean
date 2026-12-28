import FermixFormal.Types
import FermixFormal.Capabilities
import FermixFormal.ResilientABI
import FermixFormal.FCoreV2TrappingAndShortCircuit
import FermixFormal.VerifiedPipeline
import FermixFormal.FCoreBCE
import FermixFormal.VerifiedDropBceLowering
import FermixFormal.DagArena

/-!
# `specs/TraeProofQueue.lean` — READ-ONLY Locked Theorem Signatures for Trae Slot 1

**CONTRACT (DO NOT EDIT IN PROOF PRs):**
This file declares the exact, non-degenerate `Prop` signatures for the next 8 proof obligations
derived from the `fermix-formal#139` proof-depth audit and `fermix` ABI 1.0 closeout.
Because every obligation is written as a pure `Prop` definition (not a `sorry` theorem):
1. This file compiles cleanly under `lake env lean -KwarningAsError=true specs/TraeProofQueue.lean`
   with **zero** `sorry`, **zero** `admit`, **zero** `native_decide`, and **zero** custom axioms.
2. When Trae proves an obligation inside `FermixFormal/*.lean`, Trae **MUST** lock its proved
   theorem verbatim against the exact `stmt_*` definition below (no weakening premises,
   no dropping conjuncts, no changing types):
   ```lean
   -- In SpecCheck.lean (or the module's verification lock):
   example ... := @FermixFormal.<Module>.<theorem_name>
   ```
3. Every proved obligation **MUST** ship alongside:
   - at least **1 positive satisfiability witness** proving the hypotheses are inhabited;
   - at least **1 destructive negative counterexample** proving weakening/breaking 1 guard fails.
4. `AuditEnv.lean` (`lake env lean -DwarningAsError=true AuditEnv.lean`) and `scripts/check_axioms.py` remain strictly enforced.
-/

namespace FermixFormal.TraeProofQueue

open FermixFormal
open FermixFormal.Capabilities
open FermixFormal.ResilientABI
open FermixFormal.FCoreV2
open FermixFormal.FCoreV2Lowering
open FermixFormal.FCoreV2TrappingAndShortCircuit
open FermixFormal.VerifiedPipeline

/-! ## P0-1: `VerifiedPipeline.lean` — Full Arithmetic (`/` `%` `<<` `>>`) E2E Pipeline -/

/-- P0-1: Extends `fcore_v2_pipeline_e2e_sound` so `C23FullExpr` (including 64-bit & 32-bit
div/mod/shift UB guards) is evaluated through the exact same `-fwrapv`-certified `PipelineUnit`.
Target module: `FermixFormal.VerifiedPipeline`.
Required companions: 1 positive witness + 1 negative counterexample (e.g. `INT64_MIN / -1` or
out-of-range shift without guard produces `.ub`). -/
def stmt_fcore_v2_pipeline_full_arith_e2e_sound
    (u : PipelineUnit) (fe : C23FullExpr) (v : Word) : Prop :=
  UnitWellWired u →
  evalExprC23FullGuarded u.st.env fe = some v →
  ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
  ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
  evalExprC23Full true true u.st.env fe = .ok v ∧
  evalExprC23Full true true u.st.env fe ≠ .ub ∧
  (∃ ts', evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
    ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk)

/-! ## P0-2: `Capabilities.lean` — Indirect Calls (Closures / Fn-Ptr / `dyn Interface`) -/

/-- Function declaration extended with indirect call targets (closures, fn pointers, `dyn`). -/
structure IndirectFnDecl where
  caps : CapSet
  rawEffects : List Cap
  directCallees : List FnId
  indirectTargets : List FnId
  deriving Repr

abbrev IndirectProgram := FnId → IndirectFnDecl

def IndirectCapsWellFormed (P : IndirectProgram) : Prop :=
  ∀ f : FnId,
    (∀ c ∈ (P f).rawEffects, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).directCallees, ∀ c ∈ (P g).caps, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).indirectTargets, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

inductive IndirectReach (P : IndirectProgram) : FnId → FnId → Prop where
  | refl (f : FnId) : IndirectReach P f f
  | direct {f g h : FnId} : g ∈ (P f).directCallees → IndirectReach P g h → IndirectReach P f h
  | indirect {f g h : FnId} : g ∈ (P f).indirectTargets → IndirectReach P g h → IndirectReach P f h

/-- P0-2: Transitive capability confinement remains airtight across mixed direct AND indirect
calls (closures, function pointers, `dyn Interface` dispatch).
Target module: `FermixFormal.Capabilities`.
Required companions: 1 positive witness + 1 negative counterexample where an unchecked
indirect target escalates `Cap.mem` / `Cap.asm`. -/
def stmt_cap_confinement_indirect_call_sound
    (P : IndirectProgram) (f g : FnId) (c : Cap) : Prop :=
  IndirectCapsWellFormed P →
  IndirectReach P f g →
  c ∈ (P g).rawEffects →
  c ∈ (P f).caps

/-! ## P0-3: `Capabilities.lean` — Multi-Step Concurrent Interleaving Disjoint Ownership -/

/-- Single scheduler action across threads: transfer a `Send` local by `sink`, or drop a local. -/
inductive SchedStep where
  | sinkXfer (tSrc : ThreadId) (xSrc : VarId) (tDst : ThreadId) (xDst : VarId)
  | dropLocal (t : ThreadId) (x : VarId)
  deriving DecidableEq, Repr

/-- Execute one scheduler step (`dropLocal` clears local binding and releases heap ownership). -/
def execSchedStep (st : ConcState) : SchedStep → Option ConcState
  | .sinkXfer tSrc xSrc tDst xDst => sinkTransfer st tSrc xSrc tDst xDst
  | .dropLocal t x =>
      match st.locals t x with
      | some (loc, _) =>
          some {
            heap := fun l => if l = loc then none else st.heap l
            locals := fun t' x' => if t' = t ∧ x' = x then none else st.locals t' x'
          }
      | none => none

/-- Execute an arbitrary finite concurrent interleaving trace. -/
def execSchedTrace (st : ConcState) : List SchedStep → Option ConcState
  | [] => some st
  | s :: rest =>
      match execSchedStep st s with
      | some st' => execSchedTrace st' rest
      | none => none

/-- P0-3: Under ANY accepted finite concurrent interleaving trace of `sink` transfers and drops,
single-thread exclusive heap ownership (`DisjointOwned`) is strictly preserved.
Target module: `FermixFormal.Capabilities`.
Required companions: 1 multi-thread positive witness + 1 negative counterexample where
transferring a non-`Send` value is rejected / would break isolation. -/
def stmt_send_sink_interleaving_disjoint_sound
    (st st' : ConcState) (trace : List SchedStep) : Prop :=
  DisjointOwned st →
  execSchedTrace st trace = some st' →
  DisjointOwned st'

/-! ## P0-4: `Capabilities.lean` — Runtime Evaluation Step Has No Raw Ptr / MMIO Without `Mem` -/

/-- Runtime effect event emitted when executing an `ExprOp`. -/
inductive CapRuntimeEvent where
  | pureVal
  | rawPtrOrMmio
  deriving DecidableEq, Repr

/-- Operational evaluator for a single `ExprOp` guarded by caller capability set `caps`. -/
def evalCapOp (caps : CapSet) (op : ExprOp) : Option CapRuntimeEvent :=
  if op.forgesRawPtrOrMMIO then
    if caps.has .mem then some .rawPtrOrMmio else none
  else
    some .pureVal

/-- P0-4: For any well-formed `IntrinsicProgram` and any reachable op in a function lacking
`Cap.mem`, evaluating that op under the caller's capability set succeeds as `.pureVal` and
NEVER produces `.rawPtrOrMmio`.
Target module: `FermixFormal.Capabilities`.
Required companions: 1 positive witness + 1 negative counterexample showing an unguarded
`Cap.mem` intrinsic inside a pure function is rejected. -/
def stmt_pure_eval_no_raw_ptr_or_mmio_sound
    (P : IntrinsicProgram) (f g : FnId) (op : ExprOp) : Prop :=
  IntrinsicProgWellFormed P →
  Cap.mem ∉ (P f).caps →
  IntrinsicCallsReach P f g →
  op ∈ (P g).ops →
  evalCapOp (P f).caps op = some .pureVal ∧
  evalCapOp (P f).caps op ≠ some .rawPtrOrMmio

/-! ## P1-1: `ResilientABI.lean` — VWT `_pad0`/`_pad1` Cold Rejection (`fermix#862`) -/

/-- P1-1: Matches `fmx_vwt_valid` in `fermix#862`: any non-zero `_pad0` or `_pad1` forces
`vwtPhase0HardenedFor ptrSize hdr = false` (for every `ptrSize`).
Target module: `FermixFormal.ResilientABI`.
Required companions: 1 zero-pad valid witness + 2 negative witnesses (`_pad0 = 1`, `_pad1 = 1`). -/
def stmt_vwt_pad_zero_cold_reject_sound
    (ptrSize : Nat) (hdr : VwtHeader) : Prop :=
  (hdr.pad0 ≠ 0 ∨ hdr.pad1 ≠ 0) →
  vwtPhase0HardenedFor ptrSize hdr = false

/-! ## P1-2: `ResilientABI.lean` — Multi-Step "Born Frozen" Evolution Chain -/

/-- Check compatibility across an entire multi-version evolution chain. -/
def evolutionChainOk : TypeEvolutionKind → List TypeEvolutionKind → Bool
  | _, [] => true
  | cur, nxt :: rest => evolutionCompatible cur nxt && evolutionChainOk nxt rest

/-- P1-2: Upgrades the 4 `:= rfl` lemmas at `ResilientABI.lean:406-416` to arbitrary-length
evolution chains: every version in a valid evolution chain preserves the exact initial kind.
Target module: `FermixFormal.ResilientABI`.
Required companions: 1 multi-step positive witness + 1 negative counterexample flipping
`.frozen → .resilient` mid-chain. -/
def stmt_born_frozen_resilient_chain_immutable
    (k0 : TypeEvolutionKind) (steps : List TypeEvolutionKind) : Prop :=
  evolutionChainOk k0 steps = true →
  ∀ k ∈ steps, k = k0

/-! ## P1-3: `ResilientABI.lean` — `BitSet[E, U]` `VALID_MASK` Entry Guard (`fermix#787`) -/

/-- Canonical `BitSet[E, U]` entry-guard check matching `fermix#787`:
`if ((bits & ~validMask) != 0) trap()`. -/
def bitsetGuardOk (validMask bits : UInt64) : Bool :=
  (bits &&& (~~~validMask)) == 0

/-- P1-3: `bitsetGuardOk validMask bits = true` holds iff every set bit in `bits` is declared
in `validMask` (equivalently `bits &&& validMask = bits`); any undeclared bit fails closed.
Target module: `FermixFormal.ResilientABI`.
Required companions: 1 valid subset witness + 1 negative witness setting an undeclared bit. -/
def stmt_bitset_valid_mask_guard_sound
    (validMask bits : UInt64) : Prop :=
  bitsetGuardOk validMask bits = true ↔ (bits &&& validMask = bits)

/-! ## P2-1: `ResilientABI.lean` — `fmx_str_t` View Bounds & Literal Length (`fermix#786`) -/

/-- C ABI 2-word UTF-8 byte view `fmx_str_t { const uint8_t *ptr; size_t len; }`. -/
structure FmxStrView where
  ptr : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Non-overflowing view check within address-space limit `addrLimit`. -/
def fmxStrValid (addrLimit : Nat) (s : FmxStrView) : Bool :=
  (s.ptr != 0) && decide (s.ptr + s.len ≤ addrLimit)

/-- Construct an `FmxStrView` from a non-null NUL-terminated C string literal of total size
`totalBytes` (including the trailing NUL byte), yielding payload length `totalBytes - 1`. -/
def fmxStrFromLiteral (ptr totalBytes : Nat) : Option FmxStrView :=
  if ptr != 0 && totalBytes ≥ 1 then
    some { ptr := ptr, len := totalBytes - 1 }
  else
    none

/-- P2-1: Any valid `fmx_str_t` view supports in-bounds, non-overflowing byte indexing for every
`i < s.len`, AND constructing from a non-null NUL-terminated literal of total byte size `n ≥ 1`
(with `ptr + n ≤ addrLimit`) yields a valid view whose payload length is strictly `n - 1`
(excluding the trailing NUL byte).
Target module: `FermixFormal.ResilientABI`.
Required companions: 1 positive literal witness + 1 negative wraparound/NULL witness. -/
def stmt_fmx_str_view_bounds_sound
    (addrLimit : Nat) (s : FmxStrView) : Prop :=
  (fmxStrValid addrLimit s = true →
    s.ptr ≠ 0 ∧ (∀ i, i < s.len → s.ptr + i < addrLimit)) ∧
  (∀ litPtr n, litPtr ≠ 0 → 1 ≤ n → litPtr + n ≤ addrLimit →
    ∃ v, fmxStrFromLiteral litPtr n = some v ∧
      v.len = n - 1 ∧
      fmxStrValid addrLimit v = true ∧
      (∀ i, i < v.len → v.ptr + i < addrLimit))

/-! ==========================================================================
## Batch 2 — Extended Non-Vacuous Proof-Queue Obligations (P0-5..P0-8, P1-4..P1-5)
========================================================================== -/

/-! ## P0-5: `VerifiedPipeline.lean` — Statement-Level Control Flow (`if`/`while`) + `where requires` + BCE E2E -/

/-- Statement-level control-flow IR extending `VerifiedPipeline` beyond pure arithmetic
with conditional branching, bounded `while` loops, and slice-indexed loops. -/
inductive PipeCtrlStmt where
  | skip
  | seq (s1 s2 : PipeCtrlStmt)
  | ite (cond : Bool) (thenS elseS : PipeCtrlStmt)
  | whileLoop (iters : Nat) (body : PipeCtrlStmt)
  | sliceLoop (base n : Interval.I64)
  deriving Repr, DecidableEq

/-- Observable outcome of evaluating a `PipeCtrlStmt` against a slice. -/
inductive PipeCtrlOutcome (α : Type) where
  | ok (reads : List α)
  | oobTrap
  deriving Repr, DecidableEq

/-- Static `where requires` domination predicate: every `sliceLoop` reachable in `c`
is guarded by a sound `FCoreBCE.DominatedLoopGuard` against slice length `slen`. -/
def WhereRequiresBounded (slen : Interval.I64) : PipeCtrlStmt → Prop
  | .skip => True
  | .seq s1 s2 => WhereRequiresBounded slen s1 ∧ WhereRequiresBounded slen s2
  | .ite _ t e => WhereRequiresBounded slen t ∧ WhereRequiresBounded slen e
  | .whileLoop _ body => WhereRequiresBounded slen body
  | .sliceLoop base n => FCoreBCE.DominatedLoopGuard base n slen

/-- Checked statement-level evaluator using `FCoreBCE.evalCheckedLoop`. -/
def evalPipeCtrlChecked {α : Type} (s : FCoreBCE.Slice α) : PipeCtrlStmt → PipeCtrlOutcome α
  | .skip => .ok []
  | .seq s1 s2 =>
      match evalPipeCtrlChecked s s1 with
      | .oobTrap => .oobTrap
      | .ok r1 =>
          match evalPipeCtrlChecked s s2 with
          | .oobTrap => .oobTrap
          | .ok r2 => .ok (r1 ++ r2)
  | .ite cond t e => if cond then evalPipeCtrlChecked s t else evalPipeCtrlChecked s e
  | .whileLoop 0 _ => .ok []
  | .whileLoop (k + 1) body =>
      match evalPipeCtrlChecked s body with
      | .oobTrap => .oobTrap
      | .ok r1 =>
          match evalPipeCtrlChecked s (.whileLoop k body) with
          | .oobTrap => .oobTrap
          | .ok r2 => .ok (r1 ++ r2)
  | .sliceLoop base n =>
      match FCoreBCE.evalCheckedLoop s base n with
      | some rs => .ok rs
      | none => .oobTrap

/-- BCE-elided statement-level evaluator using `FCoreBCE.evalUncheckedLoop`. -/
def evalPipeCtrlBce {α : Type} (s : FCoreBCE.Slice α) : PipeCtrlStmt → List α
  | .skip => []
  | .seq s1 s2 => evalPipeCtrlBce s s1 ++ evalPipeCtrlBce s s2
  | .ite cond t e => if cond then evalPipeCtrlBce s t else evalPipeCtrlBce s e
  | .whileLoop 0 _ => []
  | .whileLoop (k + 1) body => evalPipeCtrlBce s body ++ evalPipeCtrlBce s (.whileLoop k body)
  | .sliceLoop base n => FCoreBCE.evalUncheckedLoop s base n

/-- P0-5: Extends `VerifiedPipeline` beyond pure arithmetic to statement-level control flow
(`if`/`while`) + `where requires` slice bounds + BCE-eliminated indexing.
Target module: `FermixFormal.VerifiedPipeline`. -/
def stmt_fcore_v2_pipeline_stmt_bce_e2e_sound
    (u : PipelineUnit) (s : FCoreBCE.Slice Word) (prog : PipeCtrlStmt) : Prop :=
  UnitWellWired u →
  WhereRequiresBounded s.slen prog →
  ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
  ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
  evalPipeCtrlChecked s prog = .ok (evalPipeCtrlBce s prog) ∧
  evalPipeCtrlChecked s prog ≠ .oobTrap ∧
  (∃ ts', evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
    ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk)

/-- P0-5 positive witness: premises are inhabited by a concrete non-trivial program
combining `if`/`while`, a `where requires` slice bound, and BCE-eliminated indexing. -/
def stmt_fcore_v2_pipeline_stmt_bce_e2e_pos_witness : Prop :=
  ∃ (u : PipelineUnit) (s : FCoreBCE.Slice Word) (prog : PipeCtrlStmt),
    (∃ c t e, prog = .ite c t e ∨ ∃ k b, prog = .whileLoop k b ∨
      prog = .seq (.ite c t e) (.whileLoop k b)) ∧
    UnitWellWired u ∧
    WhereRequiresBounded s.slen prog ∧
    evalPipeCtrlChecked s prog = .ok (evalPipeCtrlBce s prog) ∧
    evalPipeCtrlChecked s prog ≠ .oobTrap

/-- P0-5 negative witness: removing the `where requires` precondition yields a concrete
slice + statement program that triggers `.oobTrap` under checked evaluation. -/
def stmt_fcore_v2_pipeline_stmt_bce_e2e_neg_witness : Prop :=
  ∃ (s : FCoreBCE.Slice Word) (prog : PipeCtrlStmt),
    ¬ WhereRequiresBounded s.slen prog ∧
    evalPipeCtrlChecked s prog = .oobTrap

/-! ## P0-6: `VerifiedDropBceLowering.lean` — `errdefer` + Local Drops on `fail` & Async Cancellation -/

/-- Exit path of a lexical resource scope (`CORE_DROP_ERRDEFER`). -/
inductive ScopeExitKind where
  | normal
  | failExit
  | cancelExit
  deriving Repr, DecidableEq

/-- Resource lifecycle operation recorded on the lexical scope stack. -/
inductive ErrDeferOp where
  | acquire (id : VerifiedDropBceLowering.LocalId)
  | regErrDefer (id : VerifiedDropBceLowering.LocalId)
  | dropLocal (id : VerifiedDropBceLowering.LocalId)
  deriving Repr, DecidableEq

/-- Observable cleanup event emitted during scope unwinding. -/
inductive CleanupEvent where
  | evDrop (id : VerifiedDropBceLowering.LocalId)
  | evErrDefer (id : VerifiedDropBceLowering.LocalId)
  deriving Repr, DecidableEq

/-- Resource id referenced by a `CleanupEvent`. -/
def CleanupEvent.id : CleanupEvent → VerifiedDropBceLowering.LocalId
  | .evDrop id => id
  | .evErrDefer id => id

/-- Entry stored on the runtime LIFO unwind stack. -/
inductive StackEntry where
  | res (id : VerifiedDropBceLowering.LocalId)
  | errHandler (id : VerifiedDropBceLowering.LocalId)
  deriving Repr, DecidableEq

def StackEntry.id : StackEntry → VerifiedDropBceLowering.LocalId
  | .res id => id
  | .errHandler id => id

/-- Remove the first occurrence of resource `id` when explicitly dropped before exit. -/
def removeLiveRes (id : VerifiedDropBceLowering.LocalId) : List StackEntry → List StackEntry
  | [] => []
  | .res r :: rest => if r == id then rest else .res r :: removeLiveRes id rest
  | e :: rest => e :: removeLiveRes id rest

/-- Collect the LIFO stack of still-live resources and registered `errdefer` handlers. -/
def buildUnwindStack : List ErrDeferOp → List StackEntry → List StackEntry
  | [], stk => stk
  | .acquire id :: rest, stk => buildUnwindStack rest (.res id :: stk)
  | .regErrDefer id :: rest, stk => buildUnwindStack rest (.errHandler id :: stk)
  | .dropLocal id :: rest, stk => buildUnwindStack rest (removeLiveRes id stk)

/-- Unwind a LIFO stack according to `ScopeExitKind`.
On `.normal`, drops live resources in LIFO order and skips `errdefer` handlers.
On `.failExit` or `.cancelExit`, runs both resource drops and `errdefer` handlers in strict LIFO order. -/
def unwindErrDeferStack (exit : ScopeExitKind) : List StackEntry → List CleanupEvent
  | [] => []
  | .res id :: rest => .evDrop id :: unwindErrDeferStack exit rest
  | .errHandler id :: rest =>
      match exit with
      | .normal => unwindErrDeferStack exit rest
      | .failExit | .cancelExit => .evErrDefer id :: unwindErrDeferStack exit rest

/-- All live resource ids acquired and not yet dropped on the unwind stack. -/
def liveResourceIds (stk : List StackEntry) : List VerifiedDropBceLowering.LocalId :=
  stk.filterMap fun
    | .res id => some id
    | .errHandler _ => none

/-- All ids present on the unwind stack in LIFO order. -/
def expectedLifoIds (exit : ScopeExitKind) (stk : List StackEntry) :
    List VerifiedDropBceLowering.LocalId :=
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

/-- P0-6: Formalizes `errdefer` + local ownership drops on `fail` early-exit and async
cancellation paths: unwinding executes strictly in LIFO order with zero leaks and zero
double-drops. Target module: `FermixFormal.VerifiedDropBceLowering`. -/
def stmt_fcore_v2_errdefer_lifo_cancel_e2e_sound
    (ops : List ErrDeferOp) (exit : ScopeExitKind) : Prop :=
  let stk := buildUnwindStack ops []
  let trace := unwindErrDeferStack exit stk
  (stk.map StackEntry.id).Nodup →
  (exit = .failExit ∨ exit = .cancelExit) →
  trace.map CleanupEvent.id = expectedLifoIds exit stk ∧
  ZeroLeaks stk trace ∧
  ZeroDoubleDrops trace

/-- P0-6 positive witness: concrete multi-resource block with `errdefer` exiting via both
`failExit` and `cancelExit` in strict LIFO order with zero leaks and zero double-drops. -/
def stmt_fcore_v2_errdefer_lifo_cancel_e2e_pos_witness : Prop :=
  let ops : List ErrDeferOp := [.acquire 0, .regErrDefer 1, .acquire 2]
  let stk := buildUnwindStack ops []
  (stk.map StackEntry.id).Nodup ∧
  (unwindErrDeferStack .failExit stk = [.evDrop 2, .evErrDefer 1, .evDrop 0]) ∧
  (unwindErrDeferStack .cancelExit stk = [.evDrop 2, .evErrDefer 1, .evDrop 0]) ∧
  ZeroLeaks stk (unwindErrDeferStack .failExit stk) ∧
  ZeroDoubleDrops (unwindErrDeferStack .failExit stk)

/-- P0-6 negative witness: omitting an `errdefer` handler causes a missing release (leak)
or duplicating a drop violates `ZeroDoubleDrops`. -/
def stmt_fcore_v2_errdefer_lifo_cancel_e2e_neg_witness : Prop :=
  let ops : List ErrDeferOp := [.acquire 0, .regErrDefer 1, .acquire 2]
  let stk := buildUnwindStack ops []
  let leakedTrace : List CleanupEvent := [.evDrop 2, .evErrDefer 1]
  let doubleDropTrace : List CleanupEvent := [.evDrop 2, .evErrDefer 1, .evDrop 0, .evDrop 0]
  ¬ ZeroLeaks stk leakedTrace ∧ ¬ ZeroDoubleDrops doubleDropTrace

/-! ## P0-7: `MVS.lean` — Concrete Heap Semantics for Law of Exclusivity (`#139` Upgrade) -/

/-- Concrete byte/word heap address and integer cell value. -/
abbrev HeapAddr := Nat
abbrev HeapVal := Int
abbrev ConcreteHeap := HeapAddr → HeapVal

/-- Address layout assigning each projected `MVS.Place` to a concrete `HeapAddr`. -/
abbrev PlaceLayout := MVS.Place → HeapAddr

/-- A concrete heap layout separates all non-overlapping places onto distinct addresses. -/
def LayoutSeparatesDisjoint (layout : PlaceLayout) : Prop :=
  ∀ p q : MVS.Place, MVS.Place.overlaps p q = false → layout p ≠ layout q

/-- Single concrete heap update at address `a`. -/
def writeHeapAddr (h : ConcreteHeap) (a : HeapAddr) (v : HeapVal) : ConcreteHeap :=
  fun x => if x = a then v else h x

/-- P0-7: Upgrades `#139` tautology `MVS.exclusivity_forbids_rw_and_ww_alias` to small-step
concrete heap semantics (`HeapAddr → HeapVal`). Exclusively-borrowed `in`/`inout` call
sequences never suffer RW or WW aliasing races on concrete heap addresses.
Target module: `FermixFormal.MVS`. -/
def stmt_mvs_exclusivity_heap_semantics_sound
    (args : List MVS.CallArg) (layout : PlaceLayout) (h : ConcreteHeap) (v : HeapVal)
    (i j : Nat) (hi : i < args.length) (hj : j < args.length) : Prop :=
  MVS.CallArgsExclusive args →
  LayoutSeparatesDisjoint layout →
  i ≠ j →
  (args[i].mode = .inoutMode ∨ args[j].mode = .inoutMode) →
  let ai := layout args[i].place
  let aj := layout args[j].place
  ai ≠ aj ∧
  writeHeapAddr h ai v aj = h aj ∧
  writeHeapAddr h ai v ai = v

/-- P0-7 positive witness: valid disjoint `in`/`inout` call sequence on concrete heap
with non-interfering address updates. -/
def stmt_mvs_exclusivity_heap_semantics_pos_witness : Prop :=
  ∃ (args : List MVS.CallArg) (layout : PlaceLayout) (h : ConcreteHeap) (v : HeapVal),
    MVS.CallArgsExclusive args ∧
    LayoutSeparatesDisjoint layout ∧
    args.length = 2 ∧
    (∃ (h0 : 0 < args.length) (h1 : 1 < args.length),
      layout args[0].place ≠ layout args[1].place ∧
      writeHeapAddr h (layout args[0].place) v (layout args[1].place) =
        h (layout args[1].place))

/-- P0-7 negative witness: bypassing exclusivity with dual `inout` aliases to the same
concrete address yields an observable dirty write/read mismatch. -/
def stmt_mvs_exclusivity_heap_semantics_neg_witness : Prop :=
  ∃ (p : MVS.Place) (layout : PlaceLayout) (h : ConcreteHeap) (v1 v2 : HeapVal),
    let args : List MVS.CallArg := [⟨.inoutMode, p⟩, ⟨.inoutMode, p⟩]
    ¬ MVS.CallArgsExclusive args ∧
    v1 ≠ v2 ∧
    writeHeapAddr (writeHeapAddr h (layout p) v1) (layout p) v2 (layout p) ≠ v1

/-! ## P0-8: `Projection.lean` — Concrete `alloc`/`realloc`/`free` Heap Liveness (`#139` Upgrade) -/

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
  scope : Projection.ScopeState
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
  Projection.ProjectionsLive st.scope ∧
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

/-- P0-8: Upgrades `#139` tautology `Projection.projection_never_dangles` to concrete
`alloc`/`realloc`/`free` heap traces. Every valid borrow window keeps projected views
backed by live, in-bounds allocated blocks. Target module: `FermixFormal.Projection`. -/
def stmt_projection_heap_liveness_sound
    (st st' : HeapProjState) (trace : List HeapProjOp) : Prop :=
  HeapProjLive st →
  execHeapProjTrace st trace = some st' →
  HeapProjLive st' ∧
  (∀ owner ∈ st'.scope.activeProjections,
    ∃ blk : AllocBlock, st'.heap owner = some blk ∧ blk.live = true ∧
      accessHeapProj st' owner 0 = .ok blk.base ∧
      accessHeapProj st' owner 0 ≠ .danglingFault)

/-- P0-8 positive witness: concrete trace with `alloc`, `enterProj`, `readProj`, `exitProj`,
and `freeOwner` where every read inside the borrow window stays live and in-bounds. -/
def stmt_projection_heap_liveness_pos_witness : Prop :=
  let st0 : HeapProjState :=
    { scope := { liveOwners := fun _ => false, activeProjections := [] }, heap := fun _ => none }
  ∃ st1 st2 : HeapProjState,
    execHeapProjTrace st0 [.alloc 0 1024 16, .enterProj 0, .readProj 0 8] = some st1 ∧
    accessHeapProj st1 0 8 = .ok 1032 ∧
    execHeapProjTrace st1 [.exitProj 0, .freeOwner 0] = some st2

/-- P0-8 negative witness: allowing `realloc` or `free` during a live borrow window is
rejected by `stepHeapProj` and bypassing it causes a concrete `.danglingFault`. -/
def stmt_projection_heap_liveness_neg_witness : Prop :=
  let stLive : HeapProjState :=
    { scope := { liveOwners := fun v => v == 0, activeProjections := [0] }
    , heap := fun v => if v = 0 then some ⟨1024, 16, true⟩ else none }
  let stFreed : HeapProjState :=
    { scope := stLive.scope, heap := fun _ => none }
  stepHeapProj stLive (.freeOwner 0) = none ∧
  stepHeapProj stLive (.reallocOwner 0 2048 32) = none ∧
  accessHeapProj stFreed 0 0 = .danglingFault

/-! ## P1-4: `ResilientABI.lean` — Concrete Byte-Offset/Alignment VWT Dispatch (`#139` Upgrade) -/

/-- Alignment invariant for every field descriptor in a `VWT`: each non-empty field's
byte offset is aligned to `min v.align sz`. -/
def VwtFieldsAligned (v : VWT) : Prop :=
  ∀ fid off sz,
    v.fieldOffset fid = some off →
    v.fieldSize fid = some sz →
    0 < sz →
    off % (Nat.min v.align sz) = 0

/-- P1-4: Upgrades `#139` tautologies `ResilientABI.vwt_evolution_destructor_safe` and
`vwt_evolution_field_access_safe` to concrete byte-offset, size, and alignment memory
semantics across multi-version struct evolution (`v1` -> `v2` adding/reordering fields).
Target module: `FermixFormal.ResilientABI`. -/
def stmt_resilient_vwt_layout_dispatch_sound
    (v1 v2 : VWT) (clientFields : List FieldId) (buf : ByteBuf) (fid : FieldId) (sz : Nat) : Prop :=
  ABICompatibleEvolution v1 v2 clientFields →
  VwtFieldsAligned v2 →
  fid ∈ clientFields →
  v1.fieldSize fid = some sz →
  (∃ off2 bs,
    v2.fieldOffset fid = some off2 ∧
    v2.fieldSize fid = some sz ∧
    off2 + sz ≤ v2.size ∧
    (0 < sz → off2 % (Nat.min v2.align sz) = 0) ∧
    execVwtFieldRead v2 buf fid = some bs ∧
    bs.length = sz) ∧
  (v2.hasDestructor = true →
    ∃ sym, v2.destroySymbol = some sym ∧ execVwtDestroy v2 = .called sym)

/-- P1-4 positive witness: concrete `exampleVWTv1` -> `exampleVWTv2` struct evolution
with valid aligned VWT field read on reordered field `0` and destructor dispatch `1001`. -/
def stmt_resilient_vwt_layout_dispatch_pos_witness : Prop :=
  ABICompatibleEvolution exampleVWTv1 exampleVWTv2 [0, 1] ∧
  VwtFieldsAligned exampleVWTv2 ∧
  exampleVWTv1.fieldOffset 0 = some 0 ∧
  exampleVWTv2.fieldOffset 0 = some 16 ∧
  execVwtDestroy exampleVWTv2 = .called 1001

/-- P1-4 negative witness: using hardcoded `v1` static offset `0` on evolved `v2` layout
accesses the wrong field (`f1` instead of `f0`), and an unaligned or out-of-bounds offset
violates alignment/bounds invariants. -/
def stmt_resilient_vwt_layout_dispatch_neg_witness : Prop :=
  exampleVWTv1.fieldOffset 0 = some 0 ∧
  exampleVWTv2.fieldOffset 1 = some 0 ∧
  exampleVWTv2.fieldOffset 0 ≠ exampleVWTv1.fieldOffset 0 ∧
  (21 : Nat) + 8 > exampleVWTv2.size ∧
  (5 : Nat) % Nat.min exampleVWTv2.align 8 ≠ 0

/-! ## P1-5: `DagArena.lean` — ADR-10 Flat 4-`i64` Arena Acyclicity & Child Bounds -/

/-- ADR-10 flat 4-`i64` arena node encoding (`tag`, `payload`, `child0`, `child1`
with `-1` representing an absent child). -/
structure Flat4I64Node where
  tag : Int
  payload : Int
  child0 : Int
  child1 : Int
  deriving Repr, DecidableEq

/-- Decode a `Flat4I64Node` into a `DagArena.DagNode` keeping non-negative child handles. -/
def Flat4I64Node.toDagNode (n : Flat4I64Node) : DagArena.DagNode :=
  let c0 := if n.child0 ≥ 0 then [n.child0.toNat] else []
  let c1 := if n.child1 ≥ 0 then [n.child1.toNat] else []
  { tag := n.tag.toNat, payload := n.payload.toNat, children := c0 ++ c1 }

/-- Monotone append step: accepts a new node only if every child index is strictly `< a.nodes.length`. -/
def monotoneAppendStep (a : DagArena.DagArena) (node : DagArena.DagNode) :
    Option DagArena.DagArena :=
  if node.children.all (fun c => decide (c < a.nodes.length)) then
    some ⟨a.nodes ++ [node]⟩
  else
    none

/-- Build an arena sequentially via checked monotone append steps. -/
def execMonotoneAppends (a : DagArena.DagArena) : List DagArena.DagNode → Option DagArena.DagArena
  | [] => some a
  | n :: rest =>
      match monotoneAppendStep a n with
      | some a' => execMonotoneAppends a' rest
      | none => none

/-- P1-5: Any ADR-10 arena constructed from `DagArena.empty` by valid monotone append steps
is strictly topologically ordered, strictly acyclic (no cycle reachable from any node), and
every child handle is strictly `< a'.nodes.length`. Target module: `FermixFormal.DagArena`. -/
def stmt_adr10_flat_arena_dag_acyclic_and_bounds_sound
    (nodes : List DagArena.DagNode) (a' : DagArena.DagArena) : Prop :=
  execMonotoneAppends DagArena.DagArena.empty nodes = some a' →
  a'.TopoOrdered ∧
  a'.Acyclic ∧
  (∀ h node c, a'.get? h = some node → c ∈ node.children → c < a'.nodes.length)

/-- P1-5 positive witness: concrete multi-node DAG built from ADR-10 flat 4-`i64` nodes
via valid monotone appends satisfying topological ordering, acyclicity, and child bounds. -/
def stmt_adr10_flat_arena_dag_acyclic_and_bounds_pos_witness : Prop :=
  let raw : List Flat4I64Node := [
    ⟨1, 10, -1, -1⟩,
    ⟨1, 20, -1, -1⟩,
    ⟨2, 0, 0, 1⟩,
    ⟨3, 0, 2, 0⟩
  ]
  ∃ a' : DagArena.DagArena,
    execMonotoneAppends DagArena.DagArena.empty (raw.map Flat4I64Node.toDagNode) = some a' ∧
    a'.nodes.length = 4 ∧
    a'.TopoOrdered ∧
    a'.Acyclic

/-- P1-5 negative witness: attempting a self-loop (`child = 0` at index `0`) or forward edge
(`child = 1` at index `0`) is rejected by `monotoneAppendStep`, and bypassing it violates
`TopoOrdered` / `Acyclic` / child bounds. -/
def stmt_adr10_flat_arena_dag_acyclic_and_bounds_neg_witness : Prop :=
  let selfLoopNode : DagArena.DagNode := { tag := 1, payload := 0, children := [0] }
  let fwdEdgeNode : DagArena.DagNode := { tag := 1, payload := 0, children := [1] }
  let badSelfLoopArena : DagArena.DagArena := ⟨[selfLoopNode]⟩
  let badFwdArena : DagArena.DagArena := ⟨[fwdEdgeNode]⟩
  monotoneAppendStep DagArena.DagArena.empty selfLoopNode = none ∧
  monotoneAppendStep DagArena.DagArena.empty fwdEdgeNode = none ∧
  ¬ badSelfLoopArena.TopoOrdered ∧
  ¬ badSelfLoopArena.Acyclic ∧
  ¬ badFwdArena.TopoOrdered

end FermixFormal.TraeProofQueue
