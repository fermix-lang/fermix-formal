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

/-! ## 6. High-Risk C23 64-Bit Integer UB Semantics & Defense Theorems (`fermix#552` P1)

Explicit restricted-C23 operational semantics, exact guards, UB-freedom defense theorems, and
kernel-checked counterexample witnesses covering:
- Signed 64-bit division and remainder (`sdiv`, `srem`): UB on `divisor = 0` or
  `(dividend = INT64_MIN ∧ divisor = -1)`.
- Unsigned 64-bit division and remainder (`udiv`, `urem`): UB on `divisor = 0`.
- 64-bit shifts (`shl`, `lshr`, `ashr`): UB on `shift ≥ 64` or negative signed shift; UB-free
  when `shift.toNat < 64` or masked with `& 63`.

Pure-kernel Lean 4: zero `sorry`, zero `native_decide`, zero custom axioms. -/

/-- Minimum signed 64-bit two's-complement word (`INT64_MIN = -2^63`). -/
def int64MinWord : Word := 0x8000000000000000#64

/-- Signed 64-bit two's-complement representation of `-1`. -/
def negOneWord : Word := 0xFFFFFFFFFFFFFFFF#64

/-- Bitmask `63` (`0x3F`) bounding a 64-bit shift amount to `[0, 63]`. -/
def shiftMask63 : Word := 63#64

/-- High-risk C23 64-bit integer operations with undefined-behavior boundaries. -/
inductive C23IntUbOp where
  | sdiv
  | srem
  | udiv
  | urem
  | shl
  | lshr
  | ashr
  deriving Repr, DecidableEq

/-- Exact guard for signed 64-bit `/` and `%`:
`divisor ≠ 0 ∧ ¬(dividend = INT64_MIN ∧ divisor = -1)`. -/
def signedDivGuard (lhs rhs : Word) : Bool :=
  rhs != 0#64 && !(lhs == int64MinWord && rhs == negOneWord)

/-- Exact guard for unsigned 64-bit `/` and `%`: `divisor ≠ 0`. -/
def unsignedDivGuard (rhs : Word) : Bool :=
  rhs != 0#64

/-- Exact guard for 64-bit shifts: `0 ≤ shift.toInt ∧ shift.toInt < 64`. -/
def shiftAmountGuard64 (shift : Word) : Bool :=
  decide (0 ≤ shift.toInt ∧ shift.toInt < 64)

/-- Mask a 64-bit shift count with `& 63`. -/
def maskShift64 (shift : Word) : Word :=
  shift &&& shiftMask63

/-- Unified C23 UB-elimination guard for `C23IntUbOp`. -/
def c23IntUbOpGuard : C23IntUbOp → Word → Word → Bool
  | .sdiv, l, r => signedDivGuard l r
  | .srem, l, r => signedDivGuard l r
  | .udiv, _, r => unsignedDivGuard r
  | .urem, _, r => unsignedDivGuard r
  | .shl, _, r => shiftAmountGuard64 r
  | .lshr, _, r => shiftAmountGuard64 r
  | .ashr, _, r => shiftAmountGuard64 r

/-- Exact `BitVec 64` reference semantics for `C23IntUbOp`. -/
def evalIntUbBv64 : C23IntUbOp → Word → Word → Word
  | .sdiv, l, r => l.sdiv r
  | .srem, l, r => l.srem r
  | .udiv, l, r => l.udiv r
  | .urem, l, r => l.umod r
  | .shl, l, r => l <<< r.toNat
  | .lshr, l, r => l >>> r.toNat
  | .ashr, l, r => l.sshiftRight r.toNat

/-- Restricted C23 operational semantics for 64-bit div/mod/shift operations:
returns `.ok (evalIntUbBv64 op l r)` iff `c23IntUbOpGuard op l r = true`, otherwise `.ub`. -/
def evalC23IntUb (op : C23IntUbOp) (l r : Word) : C23Outcome Word :=
  if c23IntUbOpGuard op l r then .ok (evalIntUbBv64 op l r) else .ub

/-- Masked 64-bit shift evaluation applying `& 63` to the shift amount before shifting. -/
def evalC23ShiftMasked (op : C23IntUbOp) (l r : Word) : C23Outcome Word :=
  evalC23IntUb op l (maskShift64 r)

theorem signedDivGuard_iff (l r : Word) :
    signedDivGuard l r = true ↔ r ≠ 0#64 ∧ ¬(l = int64MinWord ∧ r = negOneWord) := by
  by_cases hr : r = 0#64 <;>
    by_cases hm : l = int64MinWord <;>
    by_cases hn : r = negOneWord <;>
    simp [signedDivGuard, hr, hm, hn]

theorem unsignedDivGuard_iff (r : Word) :
    unsignedDivGuard r = true ↔ r ≠ 0#64 := by
  by_cases hr : r = 0#64 <;> simp [unsignedDivGuard, hr]

/-- A 64-bit two's-complement shift count satisfies `0 ≤ r.toInt < 64` iff `r.toNat < 64`
(negative signed shift amounts satisfy `r.toNat ≥ 2^63 ≥ 64`). -/
theorem shiftAmountGuard64_iff_toNat_lt_64 (r : Word) :
    shiftAmountGuard64 r = true ↔ r.toNat < 64 := by
  simp only [shiftAmountGuard64, decide_eq_true_eq]
  have htoInt : r.toInt =
      if 2 * r.toNat < 2 ^ 64 then (r.toNat : Int)
      else (r.toNat : Int) - (2 ^ 64 : Int) :=
    BitVec.toInt_eq_toNat_cond r
  have hlt : r.toNat < 2 ^ 64 := r.isLt
  rw [htoInt]
  split <;> omega

theorem maskShift64_toNat_lt_64 (r : Word) :
    (maskShift64 r).toNat < 64 := by
  have h : (maskShift64 r).toNat = r.toNat &&& 63 := by
    simp [maskShift64, shiftMask63]
  rw [h]
  have hle : r.toNat &&& 63 ≤ 63 := Nat.and_le_right
  omega

theorem shiftAmountGuard64_maskShift64 (r : Word) :
    shiftAmountGuard64 (maskShift64 r) = true :=
  (shiftAmountGuard64_iff_toNat_lt_64 (maskShift64 r)).mpr (maskShift64_toNat_lt_64 r)

/-- **Unified Guarded Defense Theorem**: whenever `c23IntUbOpGuard op l r = true`,
`evalC23IntUb op l r` refines `evalIntUbBv64 op l r` with zero C23 UB. -/
theorem c23_int_ub_guarded_refines (op : C23IntUbOp) (l r : Word)
    (hg : c23IntUbOpGuard op l r = true) :
    evalC23IntUb op l r = .ok (evalIntUbBv64 op l r) ∧
    evalC23IntUb op l r ≠ .ub := by
  simp [evalC23IntUb, hg]

/-- **Signed 64-bit Division Defense**: guarded `sdiv` is UB-free and exact. -/
theorem sdiv_guarded_ub_free (l r : Word)
    (hr : r ≠ 0#64) (hnoov : ¬(l = int64MinWord ∧ r = negOneWord)) :
    evalC23IntUb .sdiv l r = .ok (l.sdiv r) ∧
    evalC23IntUb .sdiv l r ≠ .ub :=
  c23_int_ub_guarded_refines .sdiv l r ((signedDivGuard_iff l r).mpr ⟨hr, hnoov⟩)

/-- **Signed 64-bit Remainder Defense**: guarded `srem` is UB-free and exact. -/
theorem srem_guarded_ub_free (l r : Word)
    (hr : r ≠ 0#64) (hnoov : ¬(l = int64MinWord ∧ r = negOneWord)) :
    evalC23IntUb .srem l r = .ok (l.srem r) ∧
    evalC23IntUb .srem l r ≠ .ub :=
  c23_int_ub_guarded_refines .srem l r ((signedDivGuard_iff l r).mpr ⟨hr, hnoov⟩)

/-- **Unsigned 64-bit Division Defense**: nonzero `udiv` is UB-free and exact. -/
theorem udiv_guarded_ub_free (l r : Word) (hr : r ≠ 0#64) :
    evalC23IntUb .udiv l r = .ok (l.udiv r) ∧
    evalC23IntUb .udiv l r ≠ .ub :=
  c23_int_ub_guarded_refines .udiv l r ((unsignedDivGuard_iff r).mpr hr)

/-- **Unsigned 64-bit Remainder Defense**: nonzero `urem` is UB-free and exact. -/
theorem urem_guarded_ub_free (l r : Word) (hr : r ≠ 0#64) :
    evalC23IntUb .urem l r = .ok (l.umod r) ∧
    evalC23IntUb .urem l r ≠ .ub :=
  c23_int_ub_guarded_refines .urem l r ((unsignedDivGuard_iff r).mpr hr)

/-- **64-bit Left Shift Defense**: `shl` with `r.toNat < 64` is UB-free and exact. -/
theorem shl_guarded_ub_free (l r : Word) (hr : r.toNat < 64) :
    evalC23IntUb .shl l r = .ok (l <<< r.toNat) ∧
    evalC23IntUb .shl l r ≠ .ub :=
  c23_int_ub_guarded_refines .shl l r ((shiftAmountGuard64_iff_toNat_lt_64 r).mpr hr)

/-- **64-bit Logical Right Shift Defense**: `lshr` with `r.toNat < 64` is UB-free and exact. -/
theorem lshr_guarded_ub_free (l r : Word) (hr : r.toNat < 64) :
    evalC23IntUb .lshr l r = .ok (l >>> r.toNat) ∧
    evalC23IntUb .lshr l r ≠ .ub :=
  c23_int_ub_guarded_refines .lshr l r ((shiftAmountGuard64_iff_toNat_lt_64 r).mpr hr)

/-- **64-bit Arithmetic Right Shift Defense**: `ashr` with `r.toNat < 64` is UB-free and exact. -/
theorem ashr_guarded_ub_free (l r : Word) (hr : r.toNat < 64) :
    evalC23IntUb .ashr l r = .ok (l.sshiftRight r.toNat) ∧
    evalC23IntUb .ashr l r ≠ .ub :=
  c23_int_ub_guarded_refines .ashr l r ((shiftAmountGuard64_iff_toNat_lt_64 r).mpr hr)

/-- **Masked 64-bit Shift Defense**: masking the shift amount with `& 63` eliminates UB for
every shift operator (`shl`, `lshr`, `ashr`) and every 64-bit shift count `r`. -/
theorem masked_shift_ub_free (op : C23IntUbOp) (l r : Word)
    (hop : op = .shl ∨ op = .lshr ∨ op = .ashr) :
    evalC23ShiftMasked op l r = .ok (evalIntUbBv64 op l (maskShift64 r)) ∧
    evalC23ShiftMasked op l r ≠ .ub := by
  have hg : c23IntUbOpGuard op l (maskShift64 r) = true := by
    rcases hop with rfl | rfl | rfl <;> exact shiftAmountGuard64_maskShift64 r
  exact c23_int_ub_guarded_refines op l (maskShift64 r) hg

/-- **Counterexample Witness 5 (Unguarded Division/Modulo by Zero Triggers C23 UB)**:
All four 64-bit division/remainder operators evaluate to `.ub` when divisor is `0#64`,
and evaluate to `.ok ... ≠ .ub` when divisor is nonzero (`3#64`). -/
theorem div_by_zero_c23_ub_witness :
    evalC23IntUb .sdiv 42#64 0#64 = .ub ∧
    evalC23IntUb .srem 42#64 0#64 = .ub ∧
    evalC23IntUb .udiv 42#64 0#64 = .ub ∧
    evalC23IntUb .urem 42#64 0#64 = .ub ∧
    evalC23IntUb .sdiv 42#64 3#64 = .ok 14#64 ∧
    evalC23IntUb .srem 42#64 3#64 = .ok 0#64 ∧
    evalC23IntUb .udiv 42#64 3#64 = .ok 14#64 ∧
    evalC23IntUb .urem 42#64 3#64 = .ok 0#64 := by
  decide

/-- **Counterexample Witness 6 (`INT64_MIN / -1` and `INT64_MIN % -1` Trigger C23 UB)**:
Signed 64-bit division/remainder overflow yields `.ub` for `(INT64_MIN, -1)`, while guarded
division/remainder with divisor `2#64` yields `.ok ... ≠ .ub`. -/
theorem int64_min_div_neg_one_c23_ub_witness :
    evalC23IntUb .sdiv int64MinWord negOneWord = .ub ∧
    evalC23IntUb .srem int64MinWord negOneWord = .ub ∧
    evalC23IntUb .sdiv int64MinWord 2#64 = .ok 0xC000000000000000#64 ∧
    evalC23IntUb .srem int64MinWord 2#64 = .ok 0#64 := by
  decide

/-- **Counterexample Witness 7 (Out-of-Range & Negative Shifts Trigger C23 UB)**:
Shifting by `64#64`, `65#64`, or `-1#64` (`negOneWord`) produces `.ub` for `shl`, `lshr`, and
`ashr`; shifting by `63#64` or applying `& 63` (`evalC23ShiftMasked`) yields `.ok ... ≠ .ub`. -/
theorem shift_oob_c23_ub_witness :
    evalC23IntUb .shl 1#64 64#64 = .ub ∧
    evalC23IntUb .lshr 1#64 64#64 = .ub ∧
    evalC23IntUb .ashr 1#64 64#64 = .ub ∧
    evalC23IntUb .shl 1#64 65#64 = .ub ∧
    evalC23IntUb .shl 1#64 negOneWord = .ub ∧
    evalC23IntUb .lshr 1#64 negOneWord = .ub ∧
    evalC23IntUb .ashr 1#64 negOneWord = .ub ∧
    evalC23IntUb .shl 1#64 63#64 = .ok int64MinWord ∧
    evalC23ShiftMasked .shl 1#64 64#64 = .ok 1#64 ∧
    evalC23ShiftMasked .lshr int64MinWord 64#64 = .ok int64MinWord ∧
    evalC23ShiftMasked .ashr int64MinWord negOneWord = .ok negOneWord := by
  decide

/-- Exact bijection mapping `FCoreV2Lowering.CheckedIntOp` to `C23IntUbOp`. -/
def toC23IntUbOp : CheckedIntOp → C23IntUbOp
  | .sdiv => .sdiv
  | .srem => .srem
  | .udiv => .udiv
  | .urem => .urem
  | .shl => .shl
  | .lshr => .lshr
  | .ashr => .ashr

theorem checkedIntOpGuard_eq_c23 (op : CheckedIntOp) (l r : Word) :
    checkedIntOpGuard op l r = c23IntUbOpGuard (toC23IntUbOp op) l r := by
  cases op <;> rfl

theorem evalCheckedIntBv64_eq_c23 (op : CheckedIntOp) (l r : Word) :
    evalCheckedIntBv64 op l r = evalIntUbBv64 (toC23IntUbOp op) l r := by
  cases op <;> rfl

/-- **Checked Lowering ↔ C23 Integer UB-Freedom Bridge**:
Executing `lowerV2CheckedStmt (.checkedAssign dst op lhs rhs)` traps cleanly (`none`) iff
`evalC23IntUb (toC23IntUbOp op) vl vr = .ub`, and otherwise succeeds with the exact `BitVec 64`
word certified by `evalC23IntUb (toC23IntUbOp op) vl vr = .ok v`. -/
theorem lowerCheckedAssign_refines_c23_int_ub (proven : Nat → Bool) (st : V2State)
    (stk : List Word) (dst : Nat) (op : CheckedIntOp) (lhs rhs : Expr) :
    let vl := evalExpr st.env lhs
    let vr := evalExpr st.env rhs
    (evalCheckedTargetProg proven (liftState st stk)
      (lowerV2CheckedStmt (.checkedAssign dst op lhs rhs)) = none ↔
      evalC23IntUb (toC23IntUbOp op) vl vr = .ub) ∧
    (∀ v : Word,
      evalC23IntUb (toC23IntUbOp op) vl vr = .ok v →
      evalCheckedTargetProg proven (liftState st stk)
        (lowerV2CheckedStmt (.checkedAssign dst op lhs rhs)) =
        some (liftState { st with env := updEnv st.env dst v } stk)) := by
  intro vl vr
  have hL := lowerCheckedAssign_trap_iff_guard_fails proven st stk dst op lhs rhs
  have hG := checkedIntOpGuard_eq_c23 op vl vr
  have hV := evalCheckedIntBv64_eq_c23 op vl vr
  constructor
  · rw [hL.1, hG]
    unfold evalC23IntUb
    cases hg : c23IntUbOpGuard (toC23IntUbOp op) vl vr <;> simp
  · intro v hv
    unfold evalC23IntUb at hv
    cases hg : c23IntUbOpGuard (toC23IntUbOp op) vl vr with
    | false => simp [hg] at hv
    | true =>
      simp only [hg, ↓reduceIte, C23Outcome.ok.injEq] at hv
      have hguard : checkedIntOpGuard op vl vr = true := by rw [hG, hg]
      have hres := hL.2 hguard
      rw [hV, hv] at hres
      exact hres

end FermixFormal.FCoreV2C23Bridge
