import FermixFormal.FCoreV2
import FermixFormal.SimdVec
import FermixFormal.FCoreV2Lowering
import FermixFormal.C23Refinement

/-!
# `FermixFormal.FCoreV2C23Bridge` — End-to-End F-Core v2 → C23 Refinement & UB-Freedom Bridge (`fermix#167` Phase 2.3)

Pure-kernel Lean 4 formalization closing the formal loop for Wave H2 Phase 2.3:
composing F-Core v2 four-table semantics (`FCoreV2`), `Simd[T, N]` chunk+tail lowering and
`@cpu_has(Avx2)` dispatch (`SimdVec`, `FCoreV2Lowering`), and restricted C23 `-fwrapv` semantic
refinement & UB-freedom (`C23Refinement`).

1. **F-Core v2 `Expr` / `Load` / `Store` → Restricted C23 `-fwrapv` Refinement**:
   - `evalExprC23` models C23 evaluation of `FCoreV2.Expr` parameterized by `wrapv : Bool`.
   - `fcore_v2_expr_wrapv_refines_c23`: under `-fwrapv`, every `FCoreV2.Expr` evaluates to
     `.ok (evalExpr env e)` with zero signed-overflow UB (`≠ .ub`).
   - `expr_v2_lowering_c23_wrapv_bridge`: composes `lowerExpr_sound` with `evalExprC23 true`.
   - `v2_load_store_c23_ub_free`: composes `lower_store_load_roundtrip` with alignment-free
     fixed-width `memcpy` (`memcpy_fixed_alignment_free_ub_free`) and `C23StepSafe`.
2. **`LAYOUT_OPAQUE_VWT` Resilient-Struct ABI Bridge (`resilient_v2_c23_abi_safe`)**:
   - Proves that lowering a `resilient struct` to an opaque C23 handle + caller-supplied
     stack slot hides all internal field offsets (`exposesInternalOffsets = false`), remains
     bit-for-bit invariant across field additions/reordering
     (`lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame`), and—given
     `c23StackFrameValid frame`—satisfies `c23StackFrameValid` and `stack_frame_lifetime_ub_free`.
3. **`Simd[T, N]` C23 Emission Refinement & UB-Freedom (`simd_v2_c23_refines_ub_free`)**:
   - Composes pow2-chunk + scalar-tail multi-step lowering (`simd_multistep_chunk_tail_equiv`),
     guarded `__SSE2__`/`__AVX__` target selection (`selectVectorTier_legal`,
     `guarded_vector_size_equiv_scalar`), and `@cpu_has(Avx2)` dispatch
     (`cpu_has_simd_dispatch_equiv`) with `-fwrapv` `BitVec 64` refinement and alignment-free
     `memcpy` UB-freedom.
4. **End-to-End Composition (`fcore_v2_to_c23_e2e_sound`) & Counterexample Witnesses**:
   - `unguarded_signed_overflow_without_wrapv_ub_witness`: `I64_MAX + 1` triggers `.ub` when
     `wrapv = false`, but refines `evalExpr` when `wrapv = true`.
   - `exposing_resilient_offsets_breaks_abi_witness`: concrete layout exposure violates
     ABI invariance across resilient field evolution, unlike `LAYOUT_OPAQUE_VWT`.
   - `unaligned_raw_deref_c23_ub_witness`: raw aligned dereference (`alignedRequired = true`)
     at `ptrAddr = 3` triggers `.ub`, whereas fixed-width `memcpy` (`alignedRequired = false`)
     is UB-free.
-/

namespace FermixFormal.FCoreV2C23Bridge

open FermixFormal.FCoreV2
open FermixFormal.SimdVec
open FermixFormal.FCoreV2Lowering
open FermixFormal.C23Refinement

/-! ## 1. F-Core v2 `Expr` / `Load` / `Store` → Restricted C23 `-fwrapv` Bridge -/

/-- Restricted C23 evaluation of an `FCoreV2.Expr`, routing signed arithmetic (`neg`, `add`,
`sub`, `mul`) through `evalC23Arith wrapv`. -/
def evalExprC23 (wrapv : Bool) (env : ExprEnv) : Expr → C23Outcome Word
  | .const v => .ok v
  | .var id => .ok (env id)
  | .unop .neg e =>
    match evalExprC23 wrapv env e with
    | .ok v => evalC23Arith wrapv .sub 0#64 v
    | .trap => .trap
    | .ub => .ub
  | .unop .bitNot e =>
    match evalExprC23 wrapv env e with
    | .ok v => .ok (~~~v)
    | .trap => .trap
    | .ub => .ub
  | .binop op l r =>
    match evalExprC23 wrapv env l, evalExprC23 wrapv env r with
    | .ok vl, .ok vr =>
      match op with
      | .add => evalC23Arith wrapv .add vl vr
      | .sub => evalC23Arith wrapv .sub vl vr
      | .mul => evalC23Arith wrapv .mul vl vr
      | .bitAnd => .ok (vl &&& vr)
      | .bitOr => .ok (vl ||| vr)
      | .bitXor => .ok (vl ^^^ vr)
    | .ub, _ => .ub
    | _, .ub => .ub
    | .trap, _ => .trap
    | _, .trap => .trap

/-- **F-Core v2 `Expr` → C23 `-fwrapv` Refinement & UB-Freedom**:
When `-fwrapv` is enabled (`wrapv = true`), every `FCoreV2.Expr` evaluates to `.ok (evalExpr env e)`
and never exhibits signed-overflow `.ub`. -/
theorem fcore_v2_expr_wrapv_refines_c23 (env : ExprEnv) (e : Expr) :
    evalExprC23 true env e = .ok (evalExpr env e) ∧
    evalExprC23 true env e ≠ .ub := by
  induction e with
  | const v =>
    simp [evalExprC23, evalExpr]
  | var id =>
    simp [evalExprC23, evalExpr]
  | unop op e ih =>
    cases op with
    | neg =>
      have hsub := wrapv_sub_refines_core_bv64 0#64 (evalExpr env e)
      have hzero : evalCoreBv64 .sub 0#64 (evalExpr env e) = -evalExpr env e := by
        simp [evalCoreBv64]
      rw [hzero] at hsub
      simp only [evalExprC23, evalExpr, ih.1]
      exact hsub
    | bitNot =>
      simp [evalExprC23, evalExpr, ih.1]
  | binop op l r ihl ihr =>
    cases op with
    | add =>
      have hadd := wrapv_add_refines_core_bv64 (evalExpr env l) (evalExpr env r)
      simp only [evalExprC23, evalExpr, ihl.1, ihr.1]
      exact hadd
    | sub =>
      have hsub := wrapv_sub_refines_core_bv64 (evalExpr env l) (evalExpr env r)
      simp only [evalExprC23, evalExpr, ihl.1, ihr.1]
      exact hsub
    | mul =>
      have hmul := wrapv_mul_refines_core_bv64 (evalExpr env l) (evalExpr env r)
      simp only [evalExprC23, evalExpr, ihl.1, ihr.1]
      exact hmul
    | bitAnd =>
      simp [evalExprC23, evalExpr, ihl.1, ihr.1]
    | bitOr =>
      simp [evalExprC23, evalExpr, ihl.1, ihr.1]
    | bitXor =>
      simp [evalExprC23, evalExpr, ihl.1, ihr.1]

/-- **Lowered `Expr` → C23 `-fwrapv` Bridge**:
Executing lowered `FCoreV2.Expr` instructions on `TargetState` pushes the exact word `v`
certified by `evalExprC23 true ts.regs e = .ok v`. -/
theorem expr_v2_lowering_c23_wrapv_bridge (proven : Nat → Bool) (ts : TargetState) (e : Expr) :
    ∃ v : Word,
      evalTargetProg proven ts (lowerExpr e) = some { ts with evalStack := v :: ts.evalStack } ∧
      evalExprC23 true ts.regs e = .ok v ∧
      evalExprC23 true ts.regs e ≠ .ub := by
  refine ⟨evalExpr ts.regs e, lowerExpr_sound proven ts e, ?_⟩
  exact fcore_v2_expr_wrapv_refines_c23 ts.regs e

/-- Derive whether an F-Core v2 memory operation's bounds are guarded (runtime-checked or
statically proven elided) directly from its `MemFlags` and proof table. -/
def v2MemBoundsGuarded (proven : Nat → Bool) (proofId : Option Nat) (flags : MemFlags) : Bool :=
  flags.checked || (flags.elidedExact && memProofLegal proven proofId flags)

/-- Lower a fixed-width F-Core v2 memory operation to its restricted C23 witness operations
(`boundsAccess` + `memcpyFixed`), taking alignment, bounds-guard, overlap-safety, and
OOB-trap behavior as explicit inputs instead of hardcoding self-certified flags. -/
def v2MemWidthToC23Ops (width : Nat)
    (alignedRequired boundsGuarded nonOverlapping oobTraps : Bool) : List C23Op :=
  [.boundsAccess boundsGuarded oobTraps,
   .memcpyFixed width alignedRequired boundsGuarded nonOverlapping]

/-- Derive restricted C23 witness operations directly from an F-Core v2 memory operation's
`MemFlags` and proof table. -/
def v2MemFlagsToC23Ops (proven : Nat → Bool) (width : Nat) (proofId : Option Nat)
    (flags : MemFlags) (oobTraps : Bool) : List C23Op :=
  v2MemWidthToC23Ops width (!flags.unalignedOk)
    (v2MemBoundsGuarded proven proofId flags) flags.overlapSafe oobTraps

/-- **Lowered `Load`/`Store` → C23 Fixed-Width `memcpy` UB-Freedom Bridge**:
For any legal F-Core v2 `StoreOp` and `LoadOp` with matching effective addresses, valid fixed
width (`width ∈ {1, 2, 4, 8, 16}`), alignment-free `unalignedOk`, guarded bounds, overlap-safe
flag, and trapping OOB behavior:
1. Lowered `V2Stmt` execution succeeds with `ts'.lastBytes = payload`.
2. Both `memcpyFixed` operations are UB-free (`≠ .ub`) for any pointer alignment `ptrAddr`.
3. All emitted `C23Op`s satisfy `C23StepSafe frames`. -/
theorem v2_load_store_c23_ub_free (proven : Nat → Bool) (st : V2State) (stk : List Word)
    (stOp : StoreOp) (ldOp : LoadOp) (payload : List Byte)
    (hstProof : memProofLegal proven stOp.proofId stOp.flags = true)
    (hlen : payload.length = stOp.width)
    (hldProof : memProofLegal proven ldOp.proofId ldOp.flags = true)
    (haddr : loadAddr st.env ldOp = storeAddr st.env stOp)
    (hwidth : ldOp.width = stOp.width)
    (hFixed : isValidFixedWidth stOp.width = true)
    (hUnalignedOk : stOp.flags.unalignedOk = true)
    (hBounds : v2MemBoundsGuarded proven stOp.proofId stOp.flags = true)
    (hNonOverlap : stOp.flags.overlapSafe = true)
    (oobTraps : Bool) (hOobTraps : oobTraps = true)
    (src dst : List UInt8) (srcOff dstOff ptrAddr : Nat)
    (frames : List StackFrameSpec) :
    (∃ ts',
      evalTargetProg proven (liftState st stk)
        (lowerV2Stmt (.seq (.storeBytes stOp payload) (.loadBytes ldOp))) = some ts' ∧
      ts'.lastBytes = payload ∧
      ts'.evalStack = stk) ∧
    evalC23MemcpyFixed src srcOff dst dstOff stOp.width ptrAddr
      (!stOp.flags.unalignedOk) (v2MemBoundsGuarded proven stOp.proofId stOp.flags)
      stOp.flags.overlapSafe ≠ .ub ∧
    (∀ op ∈ v2MemFlagsToC23Ops proven stOp.width stOp.proofId stOp.flags oobTraps,
      C23StepSafe frames op) := by
  refine ⟨lower_store_load_roundtrip proven st stk stOp ldOp payload
      hstProof hlen hldProof haddr hwidth, ?_, ?_⟩
  · exact memcpy_fixed_alignment_free_ub_free src srcOff dst dstOff stOp.width ptrAddr
      (!stOp.flags.unalignedOk) (v2MemBoundsGuarded proven stOp.proofId stOp.flags)
      stOp.flags.overlapSafe hFixed (by simp [hUnalignedOk]) hBounds hNonOverlap
  · intro op hop
    simp only [v2MemFlagsToC23Ops, v2MemWidthToC23Ops,
      List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact ⟨hBounds, hOobTraps⟩
    · exact ⟨hFixed, by simp [hUnalignedOk], hBounds, hNonOverlap⟩

/-! ## 2. `LAYOUT_OPAQUE_VWT` Resilient-Struct → C23 ABI Bridge -/

/-- Caller-visible C23 lowering record for an F-Core v2 `resilient struct` under
`LAYOUT_OPAQUE_VWT`: pairs the `"FMX1"` handle contract with the caller/IR-supplied C23
stack-frame slot descriptor and an offset-exposure flag. -/
structure ResilientC23Handle where
  handleContract : ResilientHandleContract
  stackFrame : StackFrameSpec
  exposesOffsets : Bool
  deriving DecidableEq, Repr

/-- Lower a `ResilientStructDef` to its caller-visible C23 ABI handle and stack-frame contract.
The caller/IR provides the concrete `StackFrameSpec` (`slot`, `sizeBytes`, `alignBytes`,
`initBeforeRead`, `escapesFrame`) rather than hardcoding self-certified constants. -/
def lowerResilientToC23 (d : ResilientStructDef) (frame : StackFrameSpec) : ResilientC23Handle :=
  { handleContract := resilientHandleContract d
  , stackFrame := frame
  , exposesOffsets := exposesInternalOffsets (resilientCallerLayout d) }

/-- **Resilient-Struct F-Core v2 → C23 ABI & Lifetime Safety (`resilient_v2_c23_abi_safe`)**:
Across any two versions `v1`, `v2` of a `resilient struct` with `"FMX1"` VWT magic (regardless of
adding, removing, or reordering `privateFields`) and any valid `StackFrameSpec`:
1. Caller-visible C23 lowering never exposes static internal offsets (`exposesOffsets = false`).
2. `lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame` (bit-identical caller ABI & slot).
3. The layout remains `.opaqueVwt fmx1Magic`.
4. Reading the initialized handle slot in C23 satisfies `c23StackFrameValid` and is UB-free
   (`evalC23StackRead ... = .ok val ∧ ≠ .ub`). -/
theorem resilient_v2_c23_abi_safe (v1 v2 : ResilientStructDef) (frame : StackFrameSpec)
    (hm1 : v1.vwtMagic = fmx1Magic) (hm2 : v2.vwtMagic = fmx1Magic)
    (hFrame : c23StackFrameValid frame) (val : Word) :
    (lowerResilientToC23 v1 frame).exposesOffsets = false ∧
    lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame ∧
    (lowerResilientToC23 v1 frame).handleContract.layout = .opaqueVwt fmx1Magic ∧
    c23StackFrameValid (lowerResilientToC23 v1 frame).stackFrame ∧
    evalC23StackRead (lowerResilientToC23 v1 frame).stackFrame true val = .ok val ∧
    evalC23StackRead (lowerResilientToC23 v1 frame).stackFrame true val ≠ .ub := by
  have hOpq := opaque_vwt_hides_internal_offsets v1 v2 (hm1.trans hm2.symm)
  have hEvo := resilient_layout_evolution_preserves_handle v1 v2 hm1 hm2
  have hStack := stack_frame_lifetime_ub_free frame true val
    hFrame.1 hFrame.2.1 hFrame.2.2.1 hFrame.2.2.2.1 hFrame.2.2.2.2 rfl
  refine ⟨?_, ?_, ?_, hFrame, hStack.1, hStack.2⟩
  · simp [lowerResilientToC23, hOpq.1]
  · simp [lowerResilientToC23, hEvo.1, hOpq.2]
  · exact hEvo.2

/-! ## 3. `Simd[T, N]` Pow2-Chunk + Scalar-Tail C23 Emission Refinement & UB-Freedom -/

/-- **`Simd[T, N]` F-Core v2 → C23 Refinement & UB-Freedom (`simd_v2_c23_refines_ub_free`)**:
For any lane width `w`, lane count `n`, C23 target feature configuration `feat` (`__SSE2__`,
`__AVX__`), binary `BitVec w` operation `f`, and hardware capability `hwHasAvx2 : Bool`:
1. `selectVectorTier feat` selects a target-legal vector tier (`tierLegalForTarget = true`).
2. Multi-step `chunkTailSchedule`, guarded `vector_size` (`evalGuardedSimdBinary feat`), and
   runtime `@cpu_has(Avx2)` dispatch (`evalCapBranch hwHasAvx2`) all produce the exact same
   `SimdVec w n` as reference `mapBinary f a b` with zero floating-point associativity axioms
   and total capability confinement (`capConfined false = true`).
3. Supporting `-fwrapv` 64-bit index/offset arithmetic refines `evalCoreBv64` with zero
   signed-overflow UB (`≠ .ub`).
4. Fixed-width SIMD/scalar `memcpy` (`width ∈ {1, 2, 4, 8, 16}`, `alignedRequired = false`,
   `boundsGuarded = true`, `nonOverlapping = true`) is UB-free for every `ptrAddr`. -/
theorem simd_v2_c23_refines_ub_free {w n : Nat} (feat : C23TargetFeatures)
    (f : BitVec w → BitVec w → BitVec w) (a b init : SimdVec w n)
    (hwHasAvx2 : Bool) (op : CoreArithOp) (x y : Word)
    (src dst : List UInt8) (srcOff dstOff width ptrAddr : Nat)
    (alignedRequired boundsGuarded nonOverlapping : Bool)
    (hWidth : isValidFixedWidth width = true)
    (hUnalignedOk : alignedRequired = false)
    (hBounds : boundsGuarded = true)
    (hNonOverlap : nonOverlapping = true) :
    let tier := selectVectorTier feat
    let k := tierChunkWidth tier
    let hk := tierChunkWidth_pos tier
    let fastFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (evalTierSimdBinary .avx256 f p.1 p.2, p.2)
    let scalarFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (mapBinary f p.1 p.2, p.2)
    let prog : CapBranchProg (SimdVec w n × SimdVec w n) :=
      .ifCpuHasAvx2 (.avx2FastPath fastFn) (.pureScalar scalarFn)
    tierLegalForTarget feat tier = true ∧
    runSimdSteps hk f a b init (chunkTailSchedule n k) = mapBinary f a b ∧
    evalGuardedSimdBinary feat f a b = mapBinary f a b ∧
    capConfined false prog = true ∧
    evalCapBranch hwHasAvx2 prog (a, b) = some (mapBinary f a b, b) ∧
    evalC23Arith true op x y = .ok (evalCoreBv64 op x y) ∧
    evalC23Arith true op x y ≠ .ub ∧
    evalC23MemcpyFixed src srcOff dst dstOff width ptrAddr
      alignedRequired boundsGuarded nonOverlapping ≠ .ub := by
  intro tier k hk fastFn scalarFn prog
  have hLegal := selectVectorTier_legal feat
  have hMulti := simd_multistep_chunk_tail_equiv hk f a b init
  have hGuard := guarded_vector_size_equiv_scalar feat f a b
  have hDisp := cpu_has_simd_dispatch_equiv (w := w) (n := n) f
  have hArith : evalC23Arith true op x y = .ok (evalCoreBv64 op x y) ∧
      evalC23Arith true op x y ≠ .ub := by
    cases op with
    | add => exact wrapv_add_refines_core_bv64 x y
    | sub => exact wrapv_sub_refines_core_bv64 x y
    | mul => exact wrapv_mul_refines_core_bv64 x y
  have hMem := memcpy_fixed_alignment_free_ub_free src srcOff dst dstOff width ptrAddr
    alignedRequired boundsGuarded nonOverlapping hWidth hUnalignedOk hBounds hNonOverlap
  exact ⟨hLegal, hMulti.1, hGuard.1, hDisp.1, hDisp.2 hwHasAvx2 a b, hArith.1, hArith.2, hMem⟩

/-! ## 4. End-to-End Composition (`fcore_v2_to_c23_e2e_sound`) -/

/-- **End-to-End F-Core v2 → Restricted C23 Refinement & UB-Freedom Soundness**:

> **Deprecated**: This theorem is a disconnected 6-way conjunction over independent inputs
> (module, statement, expression, resilient defs, SIMD vector, and C23 witness are not wired
> together). Prefer `FermixFormal.VerifiedPipeline.fcore_v2_pipeline_e2e_sound`, which threads
> a single connected `PipelineUnit` through every stage. Retained with its original signature
> to preserve `SpecCheck.lean` backwards compatibility.

Composes all four Wave 2.3 pillars into a single machine-checked bridge:
1. F-Core v2 four-table `ModuleValid mod` holds.
2. Any F-Core v2 `V2Stmt` lowers faithfully to target machine instructions (`lowerV2Stmt_sound`),
   and every pure `Expr` refines restricted C23 `-fwrapv` with zero signed-overflow UB.
3. Resilient struct evolution across `v1 → v2` under `LAYOUT_OPAQUE_VWT` preserves the C23 ABI
   handle and caller-supplied valid stack-frame lifetime safety (`resilient_v2_c23_abi_safe`).
4. `Simd[T, N]` guarded pow2-chunk + scalar-tail + `@cpu_has(Avx2)` C23 emission refines
   `SimdVec` bit-for-bit with zero signed-overflow or unaligned-access UB.
5. Any accepted `C23Witness` (`validateC23Witness w = .ok`) enforces `-std=c23 -fwrapv` and
   `c23FunctionValid` across all functions. -/
theorem fcore_v2_to_c23_e2e_sound
    (mod : FCoreV2Module) (hMod : ModuleValid mod)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt) (e : Expr)
    (v1 v2 : ResilientStructDef) (frame : StackFrameSpec)
    (hm1 : v1.vwtMagic = fmx1Magic) (hm2 : v2.vwtMagic = fmx1Magic)
    (hFrame : c23StackFrameValid frame)
    {w n : Nat} (feat : C23TargetFeatures) (f : BitVec w → BitVec w → BitVec w)
    (a b init : SimdVec w n) (hwHasAvx2 : Bool)
    (wit : C23Witness) (hWit : validateC23Witness wit = .ok) :
    ModuleValid mod ∧
    evalTargetProg proven (liftState st stk) (lowerV2Stmt s) =
      (execV2Stmt proven st s).map (fun st' => liftState st' stk) ∧
    (evalExprC23 true st.env e = .ok (evalExpr st.env e) ∧ evalExprC23 true st.env e ≠ .ub) ∧
    ((lowerResilientToC23 v1 frame).exposesOffsets = false ∧
      lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame ∧
      c23StackFrameValid (lowerResilientToC23 v1 frame).stackFrame) ∧
    (tierLegalForTarget feat (selectVectorTier feat) = true ∧
      evalGuardedSimdBinary feat f a b = mapBinary f a b ∧
      runSimdSteps (tierChunkWidth_pos (selectVectorTier feat)) f a b init
        (chunkTailSchedule n (tierChunkWidth (selectVectorTier feat))) = mapBinary f a b ∧
      evalCapBranch hwHasAvx2
        (.ifCpuHasAvx2
          (.avx2FastPath (fun p : SimdVec w n × SimdVec w n =>
            (evalTierSimdBinary .avx256 f p.1 p.2, p.2)))
          (.pureScalar (fun p : SimdVec w n × SimdVec w n =>
            (mapBinary f p.1 p.2, p.2)))) (a, b) = some (mapBinary f a b, b)) ∧
    ("-std=c23" ∈ wit.compilerFlags ∧
      "-fwrapv" ∈ wit.compilerFlags ∧
      ∀ fn ∈ wit.functions, c23FunctionValid fn) := by
  have hExpr := fcore_v2_expr_wrapv_refines_c23 st.env e
  have hRes := resilient_v2_c23_abi_safe v1 v2 frame hm1 hm2 hFrame 0#64
  have hSimd := simd_v2_c23_refines_ub_free feat f a b init hwHasAvx2 .add 0#64 0#64
    [] [] 0 0 8 0 false true true (by decide) rfl rfl rfl
  have hC23 := validateC23Witness_sound wit hWit
  refine ⟨hMod, lowerV2Stmt_sound proven st stk s, hExpr, ?_, ?_, ?_⟩
  · exact ⟨hRes.1, hRes.2.1, hRes.2.2.2.1⟩
  · exact ⟨hSimd.1, hSimd.2.2.1, hSimd.2.1, hSimd.2.2.2.2.1⟩
  · exact ⟨hC23.1, hC23.2.1, hC23.2.2.2⟩

/-! ## 5. Kernel-Checked Negative Counterexample Witnesses -/

/-- **Counterexample Witness 1 (Unguarded Signed Overflow Without `-fwrapv`)**:
Evaluating `I64_MAX + 1` (`0x7FFFFFFFFFFFFFFF#64 + 1#64`) in `FCoreV2.Expr` with `wrapv = false`
produces `.ub`, breaking C23 refinement; with `wrapv = true` (`-fwrapv`) it produces
`.ok 0x8000000000000000#64 = .ok (evalExpr env e)`. -/
theorem unguarded_signed_overflow_without_wrapv_ub_witness :
    let e : Expr := .binop .add (.const 0x7FFFFFFFFFFFFFFF#64) (.const 1#64)
    let env : ExprEnv := fun _ => 0#64
    evalExprC23 false env e = .ub ∧
    evalExprC23 true env e = .ok (evalExpr env e) ∧
    evalExpr env e = 0x8000000000000000#64 := by
  decide

/-- **Counterexample Witness 2 (Exposing Resilient Internal Offsets Breaks ABI Safety)**:
Adding a private field to a struct exposes concrete internal offsets (`exposesInternalOffsets = true`)
and changes `buildFrozenLayout`, breaking caller ABI compatibility across versions—whereas
`lowerResilientToC23` under `LAYOUT_OPAQUE_VWT` hides offsets and remains identical. -/
theorem exposing_resilient_offsets_breaks_abi_witness :
    let v1 : ResilientStructDef := { vwtMagic := fmx1Magic, privateFields := [⟨0, 4, 4⟩] }
    let v2 : ResilientStructDef := { vwtMagic := fmx1Magic, privateFields := [⟨0, 8, 8⟩, ⟨1, 4, 4⟩] }
    let frame : StackFrameSpec := {
      slot := "resilient_vwt_handle"
      sizeBytes := 16
      alignBytes := 8
      initBeforeRead := true
      escapesFrame := false
    }
    let badLay1 := buildFrozenLayout v1.privateFields
    let badLay2 := buildFrozenLayout v2.privateFields
    exposesInternalOffsets badLay1 = true ∧
    badLay1 ≠ badLay2 ∧
    (lowerResilientToC23 v1 frame).exposesOffsets = false ∧
    lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame := by
  decide

/-- **Counterexample Witness 3 (Raw Unaligned Dereference & Missing `-fwrapv` Trigger UB)**:
Issuing a raw aligned 4-byte dereference (`alignedRequired = true`) at unaligned address
`ptrAddr = 3` yields `.ub`, and omitting `-fwrapv` from `C23Witness` is rejected with
`.invalid .missingWrapvFlag` for arbitrary UB-counter inputs—whereas `alignedRequired = false`
fixed-width `memcpy` is UB-free. -/
theorem unaligned_raw_deref_c23_ub_witness (rawUnaligned signedOverflow : Nat) :
    let src : List UInt8 := [1, 2, 3, 4]
    let dst : List UInt8 := [0, 0, 0, 0]
    let badWit : C23Witness := {
      source := "v2_simd.fmx",
      compilerFlags := ["-std=c23"],
      functions := [{
        name := "v2_add", wrapvEnabled := true,
        stackFrames := [],
        ops := [.arithWrapv "add_i64" "(a + b)" true],
        rawUnalignedDerefCount := rawUnaligned, signedOverflowUbCount := signedOverflow,
        uninitReadCount := 0, danglingEscapeCount := 0
      }]
    }
    evalC23MemcpyFixed src 0 dst 0 4 3 true true true = .ub ∧
    evalC23MemcpyFixed src 0 dst 0 4 3 false true true = .ok [1, 2, 3, 4] ∧
    validateC23Witness badWit = .invalid .missingWrapvFlag := by
  refine ⟨by decide, by decide, ?_⟩
  simp [validateC23Witness]

/-- **Counterexample Witness 4 (Unsafe `MemFlags` Are Never Silently Masked as Safe)**:
`v2MemFlagsToC23Ops` preserves `checked = false, elidedExact = false, overlapSafe = false`,
so the lowered operations fail `C23StepSafe` and `evalC23MemcpyFixed` returns `.ub`. -/
theorem non_safe_mem_flags_rejected_witness :
    let unsafeFlags : MemFlags := {
      checked := false, elidedExact := false, volatile := false,
      unalignedOk := true, overlapSafe := false
    }
    let ops := v2MemFlagsToC23Ops (fun _ => false) 8 none unsafeFlags true
    (¬ ∀ op ∈ ops, C23StepSafe [] op) ∧
    evalC23MemcpyFixed [1, 2, 3, 4, 5, 6, 7, 8] 0 [0, 0, 0, 0, 0, 0, 0, 0] 0
      8 0 (!unsafeFlags.unalignedOk)
      (v2MemBoundsGuarded (fun _ => false) none unsafeFlags)
      unsafeFlags.overlapSafe = .ub := by
  refine ⟨?_, by decide⟩
  intro h
  have hmem : C23Op.boundsAccess false true ∈
      v2MemFlagsToC23Ops (fun _ => false) 8 none
        { checked := false, elidedExact := false, volatile := false,
          unalignedOk := true, overlapSafe := false } true := by
    simp [v2MemFlagsToC23Ops, v2MemWidthToC23Ops, v2MemBoundsGuarded]
  have hsafe := h _ hmem
  simp [C23StepSafe] at hsafe

end FermixFormal.FCoreV2C23Bridge
