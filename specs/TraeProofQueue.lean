import FermixFormal.Types
import FermixFormal.Capabilities
import FermixFormal.ResilientABI
import FermixFormal.FCoreV2TrappingAndShortCircuit
import FermixFormal.VerifiedPipeline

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

end FermixFormal.TraeProofQueue
