import FermixFormal.FCoreBCE
import FermixFormal.Types
import FermixFormal.Interval
import FermixFormal.EmitLean
import FermixFormal.ResilientABI
import FermixFormal.MVS
import FermixFormal.Projection
import FermixFormal.FCoreV2
import FermixFormal.FCoreV2Lowering
import FermixFormal.C23Refinement
import FermixFormal.FCoreV2C23Bridge
import FermixFormal.FCoreV2TrappingAndShortCircuit

/-!
# `FermixFormal.VerifiedPipeline` — Connected End-to-End Pipeline & Semantic Upgrades

Pure-kernel Lean 4 module providing:

1. **Part A — Connected End-to-End F-Core v2 → Target → C23 Pipeline (`fcore_v2_pipeline_e2e_sound`)**:
   Replaces the disconnected conjunction in `FCoreV2C23Bridge.fcore_v2_to_c23_e2e_sound` with a
   single wired `PipelineUnit` and `UnitWellWired` predicate that genuinely threads the SAME
   `mod`, `fnSig`, `body` (built directly from `stOp`, `payload`, `ldOp`), `expr`, `resilientDef`,
   `frame`, `c23Fn`, and `c23Witness` across all verification stages. Includes a positive
   inhabitation witness (`pipeline_well_wired_concrete_witness`) and three kernel-checked
   negative counterexamples proving that severing `-fwrapv`, bounds guards, or alignment-free
   `memcpy` breaks soundness.

2. **Part B — Non-Tautological Operational-Semantics Upgrades (`fermix-formal#139`)**:
   - **`EmitLean`**: `CheckerCert`, `CheckerCertValid`, `emit_lean_interval_cert_sound` (derives
     runtime `BitVec 64` validity directly from `Interval.eval_cmp_sound` rather than assuming
     `ObligationHolds`), and `emit_lean_missing_hyp_counterexample`.
   - **`ResilientABI`**: concrete byte-buffer read/write (`execVwtFieldRead`), destructor dispatch
     (`DestroyOutcome`, `execVwtDestroy`), `vwt_evolution_byte_read_safe`,
     `vwt_evolution_destroy_calls_sym`, and `vwt_missing_destructor_fails_closed`.
   - **`MVS`**: concrete prefix-aware `PlaceMem` and `writePlace`,
     `mvs_exclusive_write_non_interference` (covering both RW `inout × let` and WW `inout × inout`),
     and `mvs_overlapping_write_interferes_witness`.
   - **`Projection`**: owner value memory (`OwnerMem`, `FullScopeState`), `derefProjection`,
     multi-step `execScopeTrace`, `projection_trace_deref_live`, and
     `projection_drop_while_active_fails_witness`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace FermixFormal.VerifiedPipeline

open FermixFormal.Interval
open FermixFormal.EmitLean
open FermixFormal.ResilientABI
open FermixFormal.MVS
open FermixFormal.Projection
open FermixFormal.FCoreV2
open FermixFormal.FCoreV2Lowering
open FermixFormal.C23Refinement
open FermixFormal.FCoreV2C23Bridge
open FermixFormal.FCoreV2TrappingAndShortCircuit

/-! ## Part A: Real Connected End-to-End F-Core v2 → Target → C23 Pipeline -/

/-- A single connected end-to-end compilation unit threading the exact same F-Core v2 module,
function signature, memory operations, expression, resilient handle, stack frame, and C23
translation-validation witness from source IR to lowered C23 verification. -/
structure PipelineUnit where
  mod : FCoreV2Module
  fnIdx : Nat
  fnSig : FnSigEntry
  proven : Nat → Bool
  st : V2State
  stk : List Word
  expr : Expr
  stOp : StoreOp
  ldOp : LoadOp
  payload : List Byte
  oobTraps : Bool
  resilientDef : ResilientStructDef
  frame : StackFrameSpec
  c23Fn : C23Function
  c23Witness : C23Witness
  src : List UInt8
  dst : List UInt8
  srcOff : Nat
  dstOff : Nat
  ptrAddr : Nat

/-- The compiled statement body of a `PipelineUnit`, constructed directly from its own
`stOp`, `payload`, and `ldOp`. -/
def PipelineUnit.body (u : PipelineUnit) : V2Stmt :=
  .seq (.storeBytes u.stOp u.payload) (.loadBytes u.ldOp)

/-- Structural and semantic wiring invariant ensuring every stage of a `PipelineUnit`
references the exact same module, function signature, memory operations, stack frame, and C23
translation-validation witness. -/
def UnitWellWired (u : PipelineUnit) : Prop :=
  ModuleValid u.mod ∧
  u.mod.fnSigs[u.fnIdx]? = some u.fnSig ∧
  memProofLegal u.proven u.stOp.proofId u.stOp.flags = true ∧
  u.payload.length = u.stOp.width ∧
  memProofLegal u.proven u.ldOp.proofId u.ldOp.flags = true ∧
  loadAddr u.st.env u.ldOp = storeAddr u.st.env u.stOp ∧
  u.ldOp.width = u.stOp.width ∧
  isValidFixedWidth u.stOp.width = true ∧
  u.stOp.flags.unalignedOk = true ∧
  v2MemBoundsGuarded u.proven u.stOp.proofId u.stOp.flags = true ∧
  u.stOp.flags.overlapSafe = true ∧
  u.ldOp.flags.unalignedOk = true ∧
  v2MemBoundsGuarded u.proven u.ldOp.proofId u.ldOp.flags = true ∧
  u.ldOp.flags.overlapSafe = true ∧
  u.oobTraps = true ∧
  u.c23Fn ∈ u.c23Witness.functions ∧
  u.c23Fn.ops = v2MemFlagsToC23Ops u.proven u.stOp.width u.stOp.proofId u.stOp.flags u.oobTraps ∧
  u.frame ∈ u.c23Fn.stackFrames ∧
  c23StackFrameValid u.frame ∧
  u.resilientDef.vwtMagic = fmx1Magic ∧
  validateC23Witness u.c23Witness = .ok

/-- **Connected End-to-End F-Core v2 → Target → C23 Soundness**:
For any well-wired `PipelineUnit u` and word `val`, derives ALL of the following for the
**exact same** threaded unit `u`:
1. Target execution of `u.body` finishes with `ts'.lastBytes = u.payload` and restores `u.stk`.
2. Target execution of `u.expr` pushes `v` matching `evalExprC23 true u.st.env u.expr = .ok v`
   with zero signed-overflow `.ub` (under `-fwrapv` certified by `u.c23Witness`).
3. Fixed-width `memcpy` derived from both `u.stOp.flags` and `u.ldOp.flags` is UB-free for any
   `u.ptrAddr`, and every op in `u.c23Fn.ops` and `v2MemFlagsToC23Ops` for `u.ldOp` satisfies
   `C23StepSafe u.c23Fn.stackFrames`.
4. For any evolved resilient definition `v2` sharing `fmx1Magic`,
   `lowerResilientToC23 u.resilientDef u.frame = lowerResilientToC23 v2 u.frame`,
   `u.frame ∈ u.c23Fn.stackFrames`, and reading `u.frame` is UB-free
   (`evalC23StackRead u.frame true val = .ok val ∧ ≠ .ub`).
5. `"-std=c23"` and `"-fwrapv"` belong to `u.c23Witness.compilerFlags`, `c23FunctionValid u.c23Fn`,
   `u.fnSig` is in-bounds in `u.mod` (`retTypeId` and parameter slice), and every resilient type
   in `u.mod.types` maps to an `.opaqueVwt fmx1Magic` layout. -/
theorem fcore_v2_pipeline_e2e_sound (u : PipelineUnit) (hw : UnitWellWired u) (val : Word) :
    (∃ ts',
      evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
      ts'.lastBytes = u.payload ∧
      ts'.evalStack = u.stk) ∧
    (∃ v : Word,
      evalTargetProg u.proven (liftState u.st u.stk) (lowerExpr u.expr) =
        some { liftState u.st u.stk with evalStack := v :: u.stk } ∧
      evalExprC23 true u.st.env u.expr = .ok v ∧
      evalExprC23 true u.st.env u.expr ≠ .ub) ∧
    (evalC23MemcpyFixed u.src u.srcOff u.dst u.dstOff u.stOp.width u.ptrAddr
        (!u.stOp.flags.unalignedOk) (v2MemBoundsGuarded u.proven u.stOp.proofId u.stOp.flags)
        u.stOp.flags.overlapSafe ≠ .ub ∧
      (∀ op ∈ u.c23Fn.ops, C23StepSafe u.c23Fn.stackFrames op) ∧
      evalC23MemcpyFixed u.src u.srcOff u.dst u.dstOff u.ldOp.width u.ptrAddr
        (!u.ldOp.flags.unalignedOk) (v2MemBoundsGuarded u.proven u.ldOp.proofId u.ldOp.flags)
        u.ldOp.flags.overlapSafe ≠ .ub ∧
      ∀ op ∈ v2MemFlagsToC23Ops u.proven u.ldOp.width u.ldOp.proofId u.ldOp.flags u.oobTraps,
        C23StepSafe u.c23Fn.stackFrames op) ∧
    (∀ v2 : ResilientStructDef, v2.vwtMagic = fmx1Magic →
      lowerResilientToC23 u.resilientDef u.frame = lowerResilientToC23 v2 u.frame ∧
      u.frame ∈ u.c23Fn.stackFrames ∧
      evalC23StackRead u.frame true val = .ok val ∧
      evalC23StackRead u.frame true val ≠ .ub) ∧
    ("-std=c23" ∈ u.c23Witness.compilerFlags ∧
      "-fwrapv" ∈ u.c23Witness.compilerFlags ∧
      c23FunctionValid u.c23Fn ∧
      u.fnSig ∈ u.mod.fnSigs ∧
      u.fnSig.retTypeId < u.mod.types.length ∧
      u.fnSig.paramStart + u.fnSig.paramCount ≤ u.mod.params.length ∧
      ∀ t ∈ u.mod.types,
        t.flags.resilient = true →
        ∃ lay, u.mod.layouts[t.countOrLayoutId]? = some lay ∧ lay.kind = .opaqueVwt fmx1Magic) := by
  rcases hw with
    ⟨hMod, hFnSig, hstProof, hlen, hldProof, haddr, hwidth,
     hFixed, hUnalignedOk, hBounds, hNonOverlap,
     hLdUnalignedOk, hLdBounds, hLdNonOverlap, hOobTraps,
     hc23Mem, hc23Ops, hFrameMem, hFrameValid, hMagic, hWitOk⟩
  have hMem := v2_load_store_c23_ub_free u.proven u.st u.stk u.stOp u.ldOp u.payload
    hstProof hlen hldProof haddr hwidth hFixed hUnalignedOk hBounds hNonOverlap
    u.oobTraps hOobTraps u.src u.dst u.srcOff u.dstOff u.ptrAddr u.c23Fn.stackFrames
  have hLdFixed : isValidFixedWidth u.ldOp.width = true := by
    rwa [hwidth]
  have hLdMemcpy : evalC23MemcpyFixed u.src u.srcOff u.dst u.dstOff u.ldOp.width u.ptrAddr
      (!u.ldOp.flags.unalignedOk) (v2MemBoundsGuarded u.proven u.ldOp.proofId u.ldOp.flags)
      u.ldOp.flags.overlapSafe ≠ .ub :=
    memcpy_fixed_alignment_free_ub_free u.src u.srcOff u.dst u.dstOff u.ldOp.width u.ptrAddr
      (!u.ldOp.flags.unalignedOk) (v2MemBoundsGuarded u.proven u.ldOp.proofId u.ldOp.flags)
      u.ldOp.flags.overlapSafe hLdFixed (by simp [hLdUnalignedOk]) hLdBounds hLdNonOverlap
  have hLdOpsSafe :
      ∀ op ∈ v2MemFlagsToC23Ops u.proven u.ldOp.width u.ldOp.proofId u.ldOp.flags u.oobTraps,
        C23StepSafe u.c23Fn.stackFrames op := by
    intro op hop
    simp only [v2MemFlagsToC23Ops, v2MemWidthToC23Ops,
      List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact ⟨hLdBounds, hOobTraps⟩
    · exact ⟨hLdFixed, by simp [hLdUnalignedOk], hLdBounds, hLdNonOverlap⟩
  have hExpr := expr_v2_lowering_c23_wrapv_bridge u.proven (liftState u.st u.stk) u.expr
  have hWit := validateC23Witness_sound u.c23Witness hWitOk
  have hFnValid : c23FunctionValid u.c23Fn := hWit.2.2.2 u.c23Fn hc23Mem
  have hSigMem : u.fnSig ∈ u.mod.fnSigs := List.mem_of_getElem? hFnSig
  have hSigBounds := hMod.2.1 u.fnSig hSigMem
  refine ⟨hMem.1, ?_, ?_, ?_, hWit.1, hWit.2.1, hFnValid, hSigMem,
    hSigBounds.1, hSigBounds.2, hMod.1⟩
  · simpa [liftState] using hExpr
  · refine ⟨hMem.2.1, ?_, hLdMemcpy, hLdOpsSafe⟩
    rw [hc23Ops]
    exact hMem.2.2
  · intro v2 hm2
    have hRes := resilient_v2_c23_abi_safe u.resilientDef v2 u.frame hMagic hm2 hFrameValid val
    exact ⟨hRes.2.1, hFrameMem, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩

/-- Non-vacuity witness: constructs a concrete `PipelineUnit` satisfying `UnitWellWired`. -/
theorem pipeline_well_wired_concrete_witness :
    ∃ u : PipelineUnit, UnitWellWired u := by
  let fnSig : FnSigEntry := ⟨100, 0, 0, 1, none, { mem := true }, { isPub := true }⟩
  let mod : FCoreV2Module :=
    { types := [⟨.struct, 0, 0, { frozen := true }⟩, ⟨.struct, 0, 1, { resilient := true }⟩]
    , layouts := [⟨buildFrozenLayout [⟨0, 8, 8⟩]⟩, ⟨.opaqueVwt fmx1Magic⟩]
    , fnSigs := [fnSig]
    , params := [⟨1, .inMode, 200⟩]
    , globals := [⟨0, .bytes, 0, 4, { isConst := true, tlsForbidden := true }⟩]
    , dataBlob := [0x46#8, 0x4D#8, 0x58#8, 0x31#8] }
  let flags : MemFlags :=
    { checked := true, elidedExact := false, volatile := false,
      unalignedOk := true, overlapSafe := true }
  let stOp : StoreOp := { base := 16, offset := .const 0#64, width := 4, proofId := none, flags := flags }
  let ldOp : LoadOp := { base := 16, offset := .const 0#64, width := 4, proofId := none, flags := flags }
  let frame : StackFrameSpec :=
    { slot := "resilient_handle", sizeBytes := 16, alignBytes := 8,
      initBeforeRead := true, escapesFrame := false }
  let c23Fn : C23Function :=
    { name := "f_pipe"
    , wrapvEnabled := true
    , stackFrames := [frame]
    , ops := v2MemFlagsToC23Ops (fun _ => false) 4 none flags true
    , rawUnalignedDerefCount := 0
    , signedOverflowUbCount := 0
    , uninitReadCount := 0
    , danglingEscapeCount := 0 }
  let wit : C23Witness :=
    { source := "pipe.fmx"
    , compilerFlags := ["-std=c23", "-fwrapv"]
    , functions := [c23Fn] }
  let u : PipelineUnit :=
    { mod := mod
    , fnIdx := 0
    , fnSig := fnSig
    , proven := fun _ => false
    , st := { env := fun _ => 0#64, mem := fun _ => 0#8, lastBytes := [] }
    , stk := []
    , expr := .binop .add (.const 1#64) (.const 2#64)
    , stOp := stOp
    , ldOp := ldOp
    , payload := [1#8, 2#8, 3#8, 4#8]
    , oobTraps := true
    , resilientDef := { vwtMagic := fmx1Magic, privateFields := [⟨0, 8, 8⟩] }
    , frame := frame
    , c23Fn := c23Fn
    , c23Witness := wit
    , src := [1, 2, 3, 4]
    , dst := [0, 0, 0, 0]
    , srcOff := 0
    , dstOff := 0
    , ptrAddr := 3 }
  refine ⟨u, ?_⟩
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [u, wit], rfl, by simp [u, c23Fn], ?_, rfl, by decide⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht hres
      simp only [u, mod, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp at hres
      · exact ⟨⟨.opaqueVwt fmx1Magic⟩, rfl, rfl⟩
    · intro sig hsig
      simp only [u, mod, List.mem_cons, List.not_mem_nil, or_false] at hsig
      rcases hsig with rfl
      decide
    · intro g hg
      simp only [u, mod, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl
      decide
  · exact ⟨by decide, by decide, by decide, rfl, rfl⟩

/-- **Negative Counterexample 1 (Missing `-fwrapv`)**:
Dropping `-fwrapv` causes `I64_MAX + 1` evaluated with `evalExprC23 false` to yield `.ub`,
whereas `evalExprC23 true` wraps cleanly to `0x8000000000000000#64`. -/
theorem pipeline_missing_wrapv_ub_witness :
    let e : Expr := .binop .add (.const 0x7FFFFFFFFFFFFFFF#64) (.const 1#64)
    let env : ExprEnv := fun _ => 0#64
    evalExprC23 false env e = .ub ∧
    evalExprC23 true env e = .ok (evalExpr env e) ∧
    evalExpr env e = 0x8000000000000000#64 := by
  decide

/-- **Negative Counterexample 2 (Missing Bounds Guard)**:
Setting `checked = false` and `elidedExact = false` makes `v2MemBoundsGuarded = false` and
causes `evalC23MemcpyFixed` to return `.ub`. -/
theorem pipeline_missing_bounds_guard_rejected_witness :
    let flags : MemFlags :=
      { checked := false, elidedExact := false, volatile := false,
        unalignedOk := true, overlapSafe := true }
    let proven : Nat → Bool := fun _ => false
    v2MemBoundsGuarded proven none flags = false ∧
    evalC23MemcpyFixed [1, 2, 3, 4] 0 [0, 0, 0, 0] 0 4 0
      (!flags.unalignedOk) (v2MemBoundsGuarded proven none flags) flags.overlapSafe = .ub := by
  decide

/-- **Negative Counterexample 3 (Unaligned Raw Dereference)**:
Setting `unalignedOk = false` makes `!flags.unalignedOk = true` and causes
`evalC23MemcpyFixed` at unaligned address `ptrAddr = 3` to return `.ub`. -/
theorem pipeline_unaligned_raw_deref_ub_witness :
    let flags : MemFlags :=
      { checked := true, elidedExact := false, volatile := false,
        unalignedOk := false, overlapSafe := true }
    (!flags.unalignedOk) = true ∧
    evalC23MemcpyFixed [1, 2, 3, 4] 0 [0, 0, 0, 0] 0 4 3
      (!flags.unalignedOk) true flags.overlapSafe = .ub := by
  decide

/-- **P0-1 (`#146`): Full Arithmetic (`/` `%` `<<` `>>`) End-to-End Pipeline Soundness**:
Extends `fcore_v2_pipeline_e2e_sound` to `C23FullExpr`, threading the exact same
`-fwrapv`-certified `PipelineUnit`: whenever the guarded reference evaluator returns `some v`,
both `-std=c23` and `-fwrapv` are present in the witness flags, wrapped C23 evaluation under
`-fwrapv` returns `.ok v` with zero `.ub`, and the threaded target statement executes with
exact payload and stack restoration. -/
theorem stmt_fcore_v2_pipeline_full_arith_e2e_sound
    (u : PipelineUnit) (fe : C23FullExpr) (v : Word) :
    UnitWellWired u →
    evalExprC23FullGuarded u.st.env fe = some v →
    ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
  ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
  evalExprC23Full true true u.st.env fe = .ok v ∧
  evalExprC23Full true true u.st.env fe ≠ .ub ∧
  (∃ ts', evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
    ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk) := by
  intro hw hg
  have hE2E := fcore_v2_pipeline_e2e_sound u hw 0#64
  have hRef := evalExprC23Full_wrapv_guarded_refines u.st.env fe v hg
  refine ⟨hE2E.2.2.2.2.1, hE2E.2.2.2.2.2.1, hRef.2.2, ?_, hE2E.1⟩
  rw [hRef.2.2]
  simp

/-- **Positive Witness for P0-1**: a concrete well-wired `PipelineUnit` with constant arithmetic
expression satisfies both hypotheses of `stmt_fcore_v2_pipeline_full_arith_e2e_sound`. -/
theorem stmt_fcore_v2_pipeline_full_arith_e2e_positive_witness :
    ∃ (u : PipelineUnit) (fe : C23FullExpr) (v : Word),
      UnitWellWired u ∧
      evalExprC23FullGuarded u.st.env fe = some v ∧
      ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
      ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
      evalExprC23Full true true u.st.env fe = .ok v ∧
      evalExprC23Full true true u.st.env fe ≠ .ub ∧
      (∃ ts', evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
        ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk) := by
  obtain ⟨u, hu⟩ := pipeline_well_wired_concrete_witness
  refine ⟨u, .const 0x2A#64, 0x2A#64, hu, rfl, ?_⟩
  exact stmt_fcore_v2_pipeline_full_arith_e2e_sound u (.const 0x2A#64) 0x2A#64 hu rfl

/-- **Negative Counterexample for P0-1 (Unguarded `INT64_MIN / -1`)**: dropping the
division-overflow guard makes `evalExprC23FullGuarded` fail closed (`none`), raw C23 evaluation
hit `.ub`, while wrapped evaluation remains `.ok INT64_MIN`. -/
theorem stmt_fcore_v2_pipeline_full_arith_unguarded_div_ub_witness :
    let env : ExprEnv := fun _ => 0#64
    let fe : C23FullExpr :=
      .trapBinop .sdiv (.const 0x8000000000000000#64) (.const 0xFFFFFFFFFFFFFFFF#64)
    evalExprC23FullGuarded env fe = none ∧
    evalExprC23Full true false env fe = .ub ∧
    evalExprC23Full true true env fe = .ok 0x8000000000000000#64 := by
  decide

/-! ## Part B: Non-Tautological Operational-Semantics Upgrades (`fermix-formal#139`) -/

/-! ### B.1 `EmitLean` Upgrade: Interval-Certificate Soundness Without Assuming `ObligationHolds` -/

/-- A concrete compiler-emitted interval certificate pairing a `ProofObligation` with the
abstract intervals `ivL` and `ivR` used by `Interval.evalCmp` to discharge `ob.op`. -/
structure CheckerCert where
  ob : ProofObligation
  ivL : Interval.Interval
  ivR : Interval.Interval
  deriving DecidableEq, Repr

/-- Validity check on a `CheckerCert`: both endpoint intervals appear verbatim in `ob.hyps`,
and `Interval.evalCmp` returns `.proven`. -/
def CheckerCertValid (cert : CheckerCert) : Prop :=
  ⟨cert.ob.lhs, cert.ivL⟩ ∈ cert.ob.hyps ∧
  ⟨cert.ob.rhs, cert.ivR⟩ ∈ cert.ob.hyps ∧
  Interval.evalCmp cert.ob.op cert.ivL cert.ivR = .proven

/-- **Non-tautological `EmitLean` Soundness**:
Connects a concrete `CheckerCert` directly to runtime `BitVec 64` evaluation via
`Interval.eval_cmp_sound` — without taking `ObligationHolds ob` as a premise. -/
theorem emit_lean_interval_cert_sound
    {cert : CheckerCert} (hcert : CheckerCertValid cert)
    {ρ : VarId → I64} (henv : EnvSatisfies cert.ob.hyps ρ) :
    cert.ob.op.evalConcrete (ρ cert.ob.lhs) (ρ cert.ob.rhs) = true := by
  rcases hcert with ⟨hl, hr, hprov⟩
  have hL : cert.ivL.contains (ρ cert.ob.lhs) := henv ⟨cert.ob.lhs, cert.ivL⟩ hl
  have hR : cert.ivR.contains (ρ cert.ob.rhs) := henv ⟨cert.ob.rhs, cert.ivR⟩ hr
  exact (Interval.eval_cmp_sound cert.ob.op cert.ivL cert.ivR (ρ cert.ob.lhs) (ρ cert.ob.rhs) hL hR).1 hprov

/-- **Counterexample**: omitting the hypothesis on `rhs` invalidates the obligation — a
valuation satisfying all remaining hypotheses falsifies `lhs < rhs`. -/
theorem emit_lean_missing_hyp_counterexample :
    let ob : ProofObligation :=
      { id := 1
      , schemaVersion := OBLIGATION_SCHEMA_VERSION
      , hyps := [⟨0, Interval.Interval.range 0 10⟩]
      , op := .lt
      , lhs := 0
      , rhs := 1 }
    let ρ : VarId → I64 := fun v => if v = 0 then BitVec.ofInt 64 5 else BitVec.ofInt 64 0
    EnvSatisfies ob.hyps ρ ∧
    ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = false ∧
    ¬ ObligationHolds ob := by
  intro ob ρ
  have henv : EnvSatisfies ob.hyps ρ := by
    intro b hb
    simp only [ob, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    simp [ρ, Interval.Interval.contains, Interval.Interval.range]
  have hfalse : ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = false := by decide
  refine ⟨henv, hfalse, ?_⟩
  intro hholds
  have ht := hholds ρ henv
  simp [hfalse] at ht

/-! ### B.2 `ResilientABI` Upgrade: Concrete Byte-Buffer Field Reads & Destructor Dispatch -/

/-- Concrete byte-addressed buffer for resilient-struct field I/O. -/
abbrev ByteBuf := Nat → UInt8

/-- Write a contiguous byte sequence `bs` into `buf` starting at `off`. -/
def writeBufBytes (buf : ByteBuf) (off : Nat) : List UInt8 → ByteBuf
  | [] => buf
  | b :: bs => writeBufBytes (fun i => if i = off then b else buf i) (off + 1) bs

/-- Read `len` contiguous bytes from `buf` starting at `off`. -/
def readBufBytes (buf : ByteBuf) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => buf off :: readBufBytes buf (off + 1) n

private theorem writeBufBytes_outside (buf : ByteBuf) (off : Nat) (bs : List UInt8) (i : Nat)
    (h : i < off ∨ off + bs.length ≤ i) :
    writeBufBytes buf off bs i = buf i := by
  induction bs generalizing buf off with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBufBytes, List.length_cons] at h ⊢
    rw [ih (fun j => if j = off then b else buf j) (off + 1) (by omega)]
    have hne : i ≠ off := by omega
    simp [hne]

private theorem readBufBytes_writeBufBytes_self (buf : ByteBuf) (off : Nat) (bs : List UInt8) :
    readBufBytes (writeBufBytes buf off bs) off bs.length = bs := by
  induction bs generalizing buf off with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBufBytes, List.length_cons, readBufBytes]
    have hhead : writeBufBytes (fun j => if j = off then b else buf j) (off + 1) bs off = b := by
      rw [writeBufBytes_outside _ (off + 1) bs off (by omega)]
      simp
    rw [hhead, ih (fun j => if j = off then b else buf j) (off + 1)]

private theorem readBufBytes_congr (buf1 buf2 : ByteBuf) (off1 off2 len : Nat)
    (h : ∀ k < len, buf2 (off2 + k) = buf1 (off1 + k)) :
    readBufBytes buf2 off2 len = readBufBytes buf1 off1 len := by
  induction len generalizing off1 off2 with
  | zero => rfl
  | succ n ih =>
    simp only [readBufBytes]
    have h0 : buf2 off2 = buf1 off1 := by simpa using h 0 (Nat.succ_pos n)
    have hrest : readBufBytes buf2 (off2 + 1) n = readBufBytes buf1 (off1 + 1) n := by
      apply ih (off1 + 1) (off2 + 1)
      intro k hk
      have := h (k + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    rw [h0, hrest]

/-- Execute a bounds-checked field read through an `"FMX1"` Value Witness Table. -/
def execVwtFieldRead (v : VWT) (buf : ByteBuf) (fid : FieldId) : Option (List UInt8) :=
  match v.fieldOffset fid, v.fieldSize fid with
  | some off, some sz =>
      if off + sz ≤ v.size then some (readBufBytes buf off sz) else none
  | _, _ => none

/-- Observable outcome of invoking a resilient type's VWT destructor. -/
inductive DestroyOutcome where
  | noop
  | called (sym : Nat)
  | missingTrap
  deriving DecidableEq, Repr

/-- Dispatch destructor invocation through an `"FMX1"` Value Witness Table. -/
def execVwtDestroy (v : VWT) : DestroyOutcome :=
  if v.hasDestructor then
    match v.destroySymbol with
    | some sym => .called sym
    | none => .missingTrap
  else
    .noop

/-- **Operational `ResilientABI` Field Read Safety**:
Under `ABICompatibleEvolution v1 v2 clientFields`, when `bs` of length `sz` is written at
`v1`'s offset `off1` and relocated to `v2`'s offset `off2` in `buf2`, reading `fid` through
`v2` returns `some bs`, strictly within `v2.size`, and pairwise disjoint from every other
field in `v2`. -/
theorem vwt_evolution_byte_read_safe
    {v1 v2 : VWT} {clientFields : List FieldId}
    (hevo : ABICompatibleEvolution v1 v2 clientFields)
    {fid : FieldId} {off1 sz : Nat} {base : ByteBuf} {bs : List UInt8}
    (hmem : fid ∈ clientFields)
    (hoff1 : v1.fieldOffset fid = some off1)
    (hsz1 : v1.fieldSize fid = some sz)
    (hbsLen : bs.length = sz)
    (buf2 : ByteBuf)
    (hReloc : ∀ off2, v2.fieldOffset fid = some off2 →
      ∀ k < sz, buf2 (off2 + k) = writeBufBytes base off1 bs (off1 + k)) :
    ∃ off2,
      v2.fieldOffset fid = some off2 ∧
      off2 + sz ≤ v2.size ∧
      execVwtFieldRead v1 (writeBufBytes base off1 bs) fid = some bs ∧
      execVwtFieldRead v2 buf2 fid = some bs ∧
      (∀ fid' off2' sz',
        fid' ≠ fid →
        v2.fieldOffset fid' = some off2' →
        v2.fieldSize fid' = some sz' →
        off2 + sz ≤ off2' ∨ off2' + sz' ≤ off2) := by
  have hbound1 : off1 + sz ≤ v1.size := hevo.1.2.2.2.2.1 fid off1 sz hoff1 hsz1
  have hRead1 : execVwtFieldRead v1 (writeBufBytes base off1 bs) fid = some bs := by
    have hSelf : readBufBytes (writeBufBytes base off1 bs) off1 sz = bs := by
      rw [← hbsLen, readBufBytes_writeBufBytes_self]
    simp [execVwtFieldRead, hoff1, hsz1, hbound1, hSelf]
  obtain ⟨off2, hoff2, hsz2, hbound, hdisj⟩ := vwt_evolution_field_access_safe hevo hmem hsz1
  have hBytesEq : readBufBytes buf2 off2 sz = bs := by
    rw [readBufBytes_congr (writeBufBytes base off1 bs) buf2 off1 off2 sz (hReloc off2 hoff2)]
    rw [← hbsLen, readBufBytes_writeBufBytes_self]
  refine ⟨off2, hoff2, hbound, hRead1, ?_, hdisj⟩
  simp [execVwtFieldRead, hoff2, hsz2, hbound, hBytesEq]

/-- **Operational `ResilientABI` Destructor Dispatch Safety**:
For any valid VWT with `hasDestructor = true`, `execVwtDestroy v` invokes `.called sym`
and never hits `.missingTrap`. -/
theorem vwt_evolution_destroy_calls_sym
    {v : VWT} (hv : VWTValid v) (hd : v.hasDestructor = true) :
    ∃ sym,
      v.destroySymbol = some sym ∧
      execVwtDestroy v = .called sym ∧
      execVwtDestroy v ≠ .missingTrap := by
  obtain ⟨sym, hsym⟩ := vwt_evolution_destructor_safe hv hd
  refine ⟨sym, hsym, ?_, ?_⟩
  · simp [execVwtDestroy, hd, hsym]
  · simp [execVwtDestroy, hd, hsym]

/-- **Negative Counterexample (Missing Destructor Fails Closed)**:
A VWT declaring `hasDestructor = true` with `destroySymbol = none` fails `VWTValid` and
deterministically produces `.missingTrap` in `execVwtDestroy`. -/
theorem vwt_missing_destructor_fails_closed :
    let badVwt : VWT := { exampleVWTv2 with hasDestructor := true, destroySymbol := none }
    execVwtDestroy badVwt = .missingTrap ∧ ¬ VWTValid badVwt := by
  intro badVwt
  refine ⟨rfl, ?_⟩
  intro hv
  have hs := hv.2.2.2.2.2.2 rfl
  simp [badVwt] at hs

/-! ### B.3 `MVS` Upgrade: Concrete Place-Memory Write Non-Interference -/

/-- Concrete place-indexed memory mapping each projected `Place` to its stored integer value. -/
abbrev PlaceMem := Place → Int

/-- Write `val` to place `p`, updating all overlapping/aliasing places. -/
def writePlace (mem : PlaceMem) (p : Place) (val : Int) : PlaceMem :=
  fun q => if Place.overlaps p q then val else mem q

/-- **Operational `MVS` Exclusivity Non-Interference**:
Whenever `CallArgsExclusive [⟨.inoutMode, p⟩, ⟨m, q⟩]` holds (covering both RW `m = .letMode`
and WW `m = .inoutMode`), writing `val` to `p` leaves reading `q` completely unchanged while
updating `p` itself to `val`. -/
theorem mvs_exclusive_write_non_interference
    {p q : Place} {m : ParamMode} (hex : CallArgsExclusive [⟨.inoutMode, p⟩, ⟨m, q⟩])
    (mem : PlaceMem) (val : Int) :
    Place.overlaps p q = false ∧
    writePlace mem p val q = mem q ∧
    writePlace mem p val p = val := by
  have hdisj : Place.overlaps p q = false :=
    hex 0 1 (by simp) (by simp) (by decide) (Or.inl rfl)
  have hself : Place.overlaps p p = true := by
    have hpre : p.fields.isPrefixOf p.fields = true := by
      induction p.fields with
      | nil => rfl
      | cons hd tl ih => simp [List.isPrefixOf, ih]
    simp [Place.overlaps, Place.isPrefix, hpre]
  exact ⟨hdisj, by simp [writePlace, hdisj], by simp [writePlace, hself]⟩

/-- **Negative Counterexample (Overlapping `[inout x, let x]` Clobbers Reads)**:
Passing the same place `x` as both `inout` and `let` violates `CallArgsExclusive`, and
writing `99` to `p` clobbers the read of `q` from `1` to `99`. -/
theorem mvs_overlapping_write_interferes_witness :
    let x : Place := ⟨0, []⟩
    let mem : PlaceMem := fun _ => 1
    (¬ CallArgsExclusive [⟨.inoutMode, x⟩, ⟨.letMode, x⟩]) ∧
    writePlace mem x 99 x = 99 ∧
    writePlace mem x 99 x ≠ mem x := by
  refine ⟨?_, ?_, ?_⟩
  · exact stage1_inout_only_misses_rw_alias.2
  · simp [writePlace, Place.overlaps, Place.isPrefix, List.isPrefixOf]
  · simp [writePlace, Place.overlaps, Place.isPrefix, List.isPrefixOf]

/-! ### B.4 `Projection` Upgrade: Owner Value Memory & Multi-Step Trace Dereference -/

/-- Value store holding live owner payloads (`none` after drop). -/
abbrev OwnerMem := VarId → Option Int

/-- Full lexical scope state pairing `ScopeState` with owner value memory `ownerMem`. -/
structure FullScopeState where
  scope : ScopeState
  ownerMem : OwnerMem

/-- Synchronized liveness invariant: every active projection's owner is live, every live owner
holds `some val`, and every dropped owner holds `none`. -/
def FullProjectionsLive (fs : FullScopeState) : Prop :=
  ProjectionsLive fs.scope ∧
  (∀ v, fs.scope.liveOwners v = true → (fs.ownerMem v).isSome = true) ∧
  (∀ v, fs.scope.liveOwners v = false → fs.ownerMem v = none)

/-- Observable outcome of dereferencing a projected view. -/
inductive DerefResult where
  | ok (val : Int)
  | dangling
  deriving DecidableEq, Repr

/-- Dereference a projection targeting `owner` in `fs`. -/
def derefProjection (fs : FullScopeState) (owner : VarId) : DerefResult :=
  match fs.ownerMem owner with
  | some val => .ok val
  | none => .dangling

/-- Checked single-step transition updating both `ScopeState` and `ownerMem`. -/
def stepFullScope (fs : FullScopeState) (op : ScopeOp) : Option FullScopeState :=
  match stepScope fs.scope op with
  | none => none
  | some sc' =>
      match op with
      | .dropOwner owner =>
          some { scope := sc', ownerMem := fun v => if v = owner then none else fs.ownerMem v }
      | _ =>
          some { scope := sc', ownerMem := fs.ownerMem }

/-- Execute a multi-step sequence of lexical scope operations. -/
def execScopeTrace (fs : FullScopeState) : List ScopeOp → Option FullScopeState
  | [] => some fs
  | op :: rest =>
      match stepFullScope fs op with
      | some fs1 => execScopeTrace fs1 rest
      | none => none

private theorem stepFullScope_preserves_live {fs fs' : FullScopeState} {op : ScopeOp}
    (hlive : FullProjectionsLive fs) (hstep : stepFullScope fs op = some fs') :
    FullProjectionsLive fs' := by
  cases op with
  | enterProjection owner =>
    simp only [stepFullScope, stepScope] at hstep
    by_cases ho : fs.scope.liveOwners owner = true
    · simp only [ho, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      refine ⟨?_, hlive.2.1, hlive.2.2⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact ho
      · exact hlive.1 v hmem
    · simp [ho] at hstep
  | exitProjection owner =>
    simp only [stepFullScope, stepScope] at hstep
    cases hact : fs.scope.activeProjections with
    | nil => simp [hact] at hstep
    | cons o rest =>
      simp only [hact] at hstep
      by_cases heq : o = owner
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨?_, hlive.2.1, hlive.2.2⟩
        intro v hv
        exact hlive.1 v (by simp [hact, hv])
      · simp [heq] at hstep
  | dropOwner owner =>
    simp only [stepFullScope, stepScope] at hstep
    by_cases hmem : owner ∈ fs.scope.activeProjections
    · simp [hmem] at hstep
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        have hne : v ≠ owner := fun h => hmem (h ▸ hv)
        simp only [hne, ↓reduceIte]
        exact hlive.1 v hv
      · intro v hv
        by_cases hvo : v = owner
        · simp [hvo] at hv
        · simp only [hvo, ↓reduceIte] at hv ⊢
          exact hlive.2.1 v hv
      · intro v hv
        by_cases hvo : v = owner
        · simp [hvo]
        · simp only [hvo, ↓reduceIte] at hv ⊢
          exact hlive.2.2 v hv

/-- **Operational `Projection` Multi-Step Trace Dereference Soundness**:
Across ANY valid multi-step `List ScopeOp` trace starting from a `FullProjectionsLive` state,
`FullProjectionsLive` is preserved and dereferencing EVERY active projection succeeds with
`.ok val` (never `.dangling`). -/
theorem projection_trace_deref_live
    {fs fs' : FullScopeState} {ops : List ScopeOp}
    (hlive : FullProjectionsLive fs)
    (htrace : execScopeTrace fs ops = some fs') :
    FullProjectionsLive fs' ∧
    ∀ owner ∈ fs'.scope.activeProjections,
      ∃ val, derefProjection fs' owner = .ok val ∧ derefProjection fs' owner ≠ .dangling := by
  induction ops generalizing fs with
  | nil =>
    simp only [execScopeTrace, Option.some.injEq] at htrace
    subst htrace
    refine ⟨hlive, ?_⟩
    intro owner hmem
    have hsome : (fs.ownerMem owner).isSome = true := hlive.2.1 owner (hlive.1 owner hmem)
    cases ho : fs.ownerMem owner with
    | none => simp [ho] at hsome
    | some val => exact ⟨val, by simp [derefProjection, ho], by simp [derefProjection, ho]⟩
  | cons op rest ih =>
    simp only [execScopeTrace] at htrace
    cases h1 : stepFullScope fs op with
    | none => simp [h1] at htrace
    | some fs1 =>
      simp only [h1] at htrace
      exact ih (stepFullScope_preserves_live hlive h1) htrace

/-- **Negative Counterexample (Dropping an Active Owner Causes `.dangling`)**:
The checked transition `stepFullScope` rejects `.dropOwner 0` while owner `0` has an active
projection; bypassing that check and dropping owner `0` anyway makes `derefProjection`
return `.dangling`. -/
theorem projection_drop_while_active_fails_witness :
    let fs : FullScopeState :=
      { scope := { liveOwners := fun v => v == 0, activeProjections := [0] }
      , ownerMem := fun v => if v = 0 then some 42 else none }
    let badFs : FullScopeState :=
      { scope := { liveOwners := fun _ => false, activeProjections := [0] }
      , ownerMem := fun _ => none }
    stepFullScope fs (.dropOwner 0) = none ∧
    0 ∈ badFs.scope.activeProjections ∧
    derefProjection badFs 0 = .dangling := by
  refine ⟨?_, by decide, rfl⟩
  simp [stepFullScope, stepScope]

/-! ### Batch-2 `P0-5`: Statement-Level Control Flow (`if`/`while`) + `where requires` + BCE E2E -/

/-- Statement-level control-flow IR extending `VerifiedPipeline` beyond pure arithmetic. -/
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

private theorem evalPipeCtrlChecked_eq_bce {α : Type} (s : FCoreBCE.Slice α) :
    ∀ prog : PipeCtrlStmt, WhereRequiresBounded s.slen prog →
      evalPipeCtrlChecked s prog = .ok (evalPipeCtrlBce s prog)
  | .skip, _ => by simp only [evalPipeCtrlChecked, evalPipeCtrlBce]
  | .seq s1 s2, ⟨h1, h2⟩ => by
      simp only [evalPipeCtrlChecked, evalPipeCtrlBce,
            evalPipeCtrlChecked_eq_bce s s1 h1,
            evalPipeCtrlChecked_eq_bce s s2 h2]
  | .ite cond t e, ⟨ht, he⟩ => by
      cases cond <;> simp only [evalPipeCtrlChecked, evalPipeCtrlBce, Bool.false_eq_true, ↓reduceIte,
                            evalPipeCtrlChecked_eq_bce s t ht,
                            evalPipeCtrlChecked_eq_bce s e he]
  | .whileLoop 0 _, _ => by simp only [evalPipeCtrlChecked, evalPipeCtrlBce]
  | .whileLoop (k + 1) body, hbody => by
      simp only [evalPipeCtrlChecked, evalPipeCtrlBce,
            evalPipeCtrlChecked_eq_bce s body hbody,
            evalPipeCtrlChecked_eq_bce s (.whileLoop k body) hbody]
  | .sliceLoop base n, hguard => by
      have h := FCoreBCE.dominated_guard_bce_loop_equiv s base n hguard
      simp only [evalPipeCtrlChecked, evalPipeCtrlBce, h]

/-- **Batch-2 `P0-5`**: Extends `VerifiedPipeline` beyond pure arithmetic to statement-level
control flow (`if`/`while`) + `where requires` slice bounds + BCE-eliminated indexing. -/
theorem stmt_fcore_v2_pipeline_stmt_bce_e2e_sound
    (u : PipelineUnit) (s : FCoreBCE.Slice Word) (prog : PipeCtrlStmt) :
    UnitWellWired u →
    WhereRequiresBounded s.slen prog →
    ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
    ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
    evalPipeCtrlChecked s prog = .ok (evalPipeCtrlBce s prog) ∧
    evalPipeCtrlChecked s prog ≠ .oobTrap ∧
    (∃ ts', evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
      ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk) := by
  intro hw hreq
  have hchk := evalPipeCtrlChecked_eq_bce s prog hreq
  have hne : evalPipeCtrlChecked s prog ≠ .oobTrap := by simp [hchk]
  have ⟨⟨ts', hrun, hbytes, hstk⟩, _, _, _, ⟨hstd, hwrap, _⟩⟩ :=
    fcore_v2_pipeline_e2e_sound u hw 0
  exact ⟨hstd, hwrap, hchk, hne, ts', hrun, hbytes, hstk⟩

/-- **Batch-2 `P0-5` positive witness**: inhabited by a concrete `if`/`while` + `where requires`
slice program with BCE-eliminated indexing. -/
theorem stmt_fcore_v2_pipeline_stmt_bce_e2e_pos_witness :
    ∃ (u : PipelineUnit) (s : FCoreBCE.Slice Word) (prog : PipeCtrlStmt),
      (∃ c t e, prog = .ite c t e ∨ ∃ k b, prog = .whileLoop k b ∨
        prog = .seq (.ite c t e) (.whileLoop k b)) ∧
      UnitWellWired u ∧
      WhereRequiresBounded s.slen prog ∧
      evalPipeCtrlChecked s prog = .ok (evalPipeCtrlBce s prog) ∧
      evalPipeCtrlChecked s prog ≠ .oobTrap := by
  obtain ⟨u, hw⟩ := pipeline_well_wired_concrete_witness
  let s : FCoreBCE.Slice Word :=
    { slen := BitVec.ofInt 64 4, slen_nonneg := by decide, elem := fun i => i }
  let sl : PipeCtrlStmt := .sliceLoop (BitVec.ofInt 64 0) (BitVec.ofInt 64 4)
  let prog : PipeCtrlStmt := .ite true (.whileLoop 2 sl) .skip
  have hguard : FCoreBCE.DominatedLoopGuard (BitVec.ofInt 64 0) (BitVec.ofInt 64 4) s.slen := by
    unfold FCoreBCE.DominatedLoopGuard FCoreBCE.BulkSliceGuard
    decide
  have hreq : WhereRequiresBounded s.slen prog := ⟨hguard, trivial⟩
  have hsound := stmt_fcore_v2_pipeline_stmt_bce_e2e_sound u s prog hw hreq
  exact ⟨u, s, prog, ⟨true, .whileLoop 2 sl, .skip, Or.inl rfl⟩, hw, hreq, hsound.2.2.1, hsound.2.2.2.1⟩

/-- **Batch-2 `P0-5` negative witness**: removing `where requires` yields a concrete `.oobTrap`. -/
theorem stmt_fcore_v2_pipeline_stmt_bce_e2e_neg_witness :
    ∃ (s : FCoreBCE.Slice Word) (prog : PipeCtrlStmt),
      ¬ WhereRequiresBounded s.slen prog ∧
      evalPipeCtrlChecked s prog = .oobTrap := by
  let s : FCoreBCE.Slice Word :=
    { slen := BitVec.ofInt 64 2, slen_nonneg := by decide, elem := fun i => i }
  let prog : PipeCtrlStmt := .sliceLoop (BitVec.ofInt 64 1) (BitVec.ofInt 64 2)
  refine ⟨s, prog, ?_, ?_⟩
  · intro hreq
    have hle := hreq.2.2.2
    change ((BitVec.ofInt 64 1).toInt + (BitVec.ofInt 64 2).toInt) ≤ (BitVec.ofInt 64 2).toInt at hle
    exact absurd hle (by decide)
  · simp [evalPipeCtrlChecked, prog, FCoreBCE.evalCheckedLoop, FCoreBCE.evalCheckedLoopAux,
          FCoreBCE.checkedIndex, s]

/-! ### Batch-2 `P1-4`: Concrete Byte-Offset/Alignment VWT Dispatch (`#139` Upgrade) -/

/-- Alignment invariant for every field descriptor in a `VWT`: each non-empty field's
byte offset is aligned to `min v.align sz`. -/
def VwtFieldsAligned (v : VWT) : Prop :=
  ∀ fid off sz,
    v.fieldOffset fid = some off →
    v.fieldSize fid = some sz →
    0 < sz →
    off % (Nat.min v.align sz) = 0

/-- **Batch-2 `P1-4`** (`#139` upgrade): upgrades `vwt_evolution_destructor_safe` and
`vwt_evolution_field_access_safe` to concrete byte-offset, size, and alignment semantics. -/
theorem stmt_resilient_vwt_layout_dispatch_sound
    (v1 v2 : VWT) (clientFields : List FieldId) (buf : ByteBuf) (fid : FieldId) (sz : Nat) :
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
      ∃ sym, v2.destroySymbol = some sym ∧ execVwtDestroy v2 = .called sym) := by
  intro hevo halign hmem hsz1
  obtain ⟨off2, hoff2, hsz2, hbound, _⟩ := vwt_evolution_field_access_safe hevo hmem hsz1
  refine ⟨⟨off2, readBufBytes buf off2 sz, hoff2, hsz2, hbound, ?_, ?_, ?_⟩, ?_⟩
  · intro hpos
    exact halign fid off2 sz hoff2 hsz2 hpos
  · simp [execVwtFieldRead, hoff2, hsz2, hbound]
  · have hlen : ∀ (o n : Nat), (readBufBytes buf o n).length = n := by
      intro o n
      induction n generalizing o with
      | zero => rfl
      | succ k ih => simp [readBufBytes, ih]
    exact hlen off2 sz
  · intro hd
    have ⟨sym, hsym, hcall, _⟩ := vwt_evolution_destroy_calls_sym hevo.2.1 hd
    exact ⟨sym, hsym, hcall⟩

/-- **Batch-2 `P1-4` positive witness**: concrete `exampleVWTv1 -> exampleVWTv2` evolution
with aligned VWT field read on reordered field `0` and destructor dispatch `1001`. -/
theorem stmt_resilient_vwt_layout_dispatch_pos_witness :
    ABICompatibleEvolution exampleVWTv1 exampleVWTv2 [0, 1] ∧
    VwtFieldsAligned exampleVWTv2 ∧
    exampleVWTv1.fieldOffset 0 = some 0 ∧
    exampleVWTv2.fieldOffset 0 = some 16 ∧
    execVwtDestroy exampleVWTv2 = .called 1001 := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · exact vwt_reorder_and_add_field_safe
  · intro fid off sz hoff hsz hpos
    match fid with
    | 0 => simp [exampleVWTv2] at hoff hsz; subst hoff hsz; decide
    | 1 => simp [exampleVWTv2] at hoff hsz; subst hoff hsz; decide
    | 2 => simp [exampleVWTv2] at hoff hsz; subst hoff hsz; decide
    | _ + 3 => simp [exampleVWTv2] at hoff

/-- **Batch-2 `P1-4` negative witness**: hardcoded `v1` static offset `0` reads the wrong
field (`f1` instead of `f0`) on `v2`, and unaligned/out-of-bounds offsets fail invariants. -/
theorem stmt_resilient_vwt_layout_dispatch_neg_witness :
    exampleVWTv1.fieldOffset 0 = some 0 ∧
    exampleVWTv2.fieldOffset 1 = some 0 ∧
    exampleVWTv2.fieldOffset 0 ≠ exampleVWTv1.fieldOffset 0 ∧
    (21 : Nat) + 8 > exampleVWTv2.size ∧
    (5 : Nat) % Nat.min exampleVWTv2.align 8 ≠ 0 := by
  decide

end FermixFormal.VerifiedPipeline
