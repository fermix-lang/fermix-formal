import FermixFormal.NativeX86Lowering
import FermixFormal.AbiLayoutCore

/-!
# `FermixFormal.AbiClassifier` — Formal ABI 1.0 Calling-Convention Classifier (SysV AMD64 & Win64)

Pure-kernel, zero-axiom Lean 4 specification and executable classifier for the Fermix ABI 1.0
calling conventions on **SysV AMD64** and **Win64 / MSVC x64** (`fermix#631`, Phase 1).

Models calling-convention classification as a pure function:
  `(TargetAbi, LinkageKind, IsVariadic, RetLayout, ArgLayouts) ↦ CallPlan`

Key properties proved in this module:
1. **SysV eightbyte class algebra** (`mergeClass_comm`, `mergeClass_assoc`, `mergeClass_idem`,
   `mergeClass_integer_dominates_sse`): `MEMORY` absorbs, `INTEGER` dominates `SSE`.
2. **SysV `extern "C"` >16B `MEMORY` class soundness** (`sysv_externC_large_struct_is_memory`):
   Any `extern "C"` / `export "C"` aggregate with `size > 16` is ALWAYS passed by value on the
   stack (`byValStack`) and NEVER by hidden pointer in a GPR (directly ruling out the `fermix#629`
   `c_sum24(c_mk24(10, 20, 30))` native-backend calling-convention bug).
3. **Internal static vs `extern "C"` linkage distinction** (`sysv_internal_large_struct_by_ptr`):
   Internal static Fermix functions lower `>16B` read-only structs via hidden pointer
   (`byPtrInReg` / `byPtrOnStack`), matching Stage-1 C23 Route A `const T * FMX_RESTRICT`.
4. **Win64 / MSVC aggregate value-size law** (`win64AggByValueSize_iff`,
   `win64_struct_return_sret_iff`, `win64_non_pow2_struct_by_ptr`): Aggregates are passed/returned
   by value iff `size ∈ {1, 2, 4, 8}`; all other sizes (3, 5, 6, 7, >8B, including 16B `PairVal` /
   `FmxClosure` and 24B `WideTriple`) require `sret` on return and hidden pointer passing for args.
5. **Hidden `sret` slot reservation & register disjointness** (`sret_reserves_first_slot`,
   `classifyCall_regs_nodup`): Returning via `sret` shifts the initial argument slot (`RDI` on
   SysV, `RCX` on Win64), and no two parameter slots (nor `sret`) ever collide on the same
   physical register.
6. **Stack monotonicity, 8-byte alignment, and Win64 32-byte shadow space**
   (`classifyCall_stack_aligned8`, `win64_shadow_space_preserved`): Outgoing stack slots are
   8-byte aligned, strictly non-overlapping, and on Win64 always start at offset `≥ 32`.
7. **Variadic ABI laws** (`sysv_vararg_al_exact_and_bounded`, `win64_vararg_float_mirrored`):
   SysV variadic `AL` equals the exact count of `XMM` register arguments (`≤ 8`); Win64 variadic
   float arguments in slots `0..3` are mirrored into the corresponding GPR (`RCX`/`RDX`/`R8`/`R9`).
8. **16-byte call-site stack alignment & Win64 SEH frame alignment**
   (`callSiteFrameBytes_aligned16`, `win64_unwind_frame_aligned16`): Connects directly to
   `NativeX86Lowering.Aligned16` / `alignUp16`.
-/

namespace FermixFormal.AbiClassifier

open FermixFormal.NativeX86Lowering (Aligned16 alignUp16 alignUp16_ge alignUp16_mod)
export FermixFormal.NativeX86Lowering (EightbyteClass GprReg XmmReg RegSlot)
export FermixFormal.AbiLayoutCore (LinkageKind stackSlotSize stackSlotSize_pos stackSlotSize_ge
  stackSlotSize_mod8 alignUp alignUp_ge alignUp_mod PhysLoc AbstractRetLoc AbstractCallPlan)

/-! ## 1. Targets, Linkage, and Type Layout Model -/

/-- Supported ABI targets: SysV AMD64, Win64/MSVC x64, and ARM AAPCS64. -/
inductive TargetAbi where
  | sysvAmd64
  | win64Msvc
  | aapcs64
  deriving DecidableEq, Repr, BEq

/-- AAPCS64 general-purpose registers (`x0..x7` args, `x8` indirect result / `sret`). -/
inductive AapcsGpr where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8
  deriving DecidableEq, Repr, BEq

/-- AAPCS64 FP/SIMD argument/return registers (`v0..v7`). -/
inductive AapcsVec where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7
  deriving DecidableEq, Repr, BEq

/-- AAPCS64 physical register slot. -/
inductive AapcsRegSlot where
  | x (r : AapcsGpr)
  | v (r : AapcsVec)
  deriving DecidableEq, Repr, BEq

/-- SysV AMD64 §3.2.3 eightbyte class merge operator. -/
def mergeClass (a b : EightbyteClass) : EightbyteClass :=
  match a, b with
  | .memory, _ => .memory
  | _, .memory => .memory
  | .integer, _ => .integer
  | _, .integer => .integer
  | .sse, .sse => .sse

theorem mergeClass_comm (a b : EightbyteClass) : mergeClass a b = mergeClass b a := by
  cases a <;> cases b <;> rfl

theorem mergeClass_assoc (a b c : EightbyteClass) :
    mergeClass (mergeClass a b) c = mergeClass a (mergeClass b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mergeClass_idem (a : EightbyteClass) : mergeClass a a = a := by
  cases a <;> rfl

theorem mergeClass_memory_left (a : EightbyteClass) : mergeClass .memory a = .memory := by
  cases a <;> rfl

theorem mergeClass_memory_right (a : EightbyteClass) : mergeClass a .memory = .memory := by
  cases a <;> rfl

theorem mergeClass_integer_dominates_sse :
    mergeClass .integer .sse = .integer ∧ mergeClass .sse .integer = .integer :=
  ⟨rfl, rfl⟩

/-- Abstract ABI type layout covering all six Fermix ABI 1.0 contract surfaces. -/
inductive TypeLayout where
  /-- Scalar integer, pointer, boolean, or `BitSet[E, u8/u16/u32/u64]` backing integer. -/
  | intScalar (size : Nat)
  /-- Scalar IEEE-754 floating point (`f32` = 4B, `f64` = 8B). -/
  | floatScalar (size : Nat)
  /-- Aggregate `@frozen struct`, `frozen enum`, or `FmxClosure` (`{ fn, env }`). -/
  | structAgg (size align : Nat) (eb0 eb1 : EightbyteClass)
  /-- Fixed-size array `[T; N]`. -/
  | arrayAgg (size align : Nat)
  /-- Fat slice `{ ptr, len }` (16 bytes, two integer eightbytes). -/
  | sliceAgg
  /-- Homogeneous Floating-point Aggregate (AAPCS64 HFA when `elemSize ∈ {4, 8}` and `1 ≤ count ≤ 4`). -/
  | hfaAgg (elemSize count : Nat)
  /-- Void / zero-sized parameter or return type. -/
  | voidTy
  deriving DecidableEq, Repr, BEq

/-- Parameter passing decision for a single argument. -/
inductive ArgPassing where
  /-- Zero-sized / `void` parameter erased from the ABI (consumes no register or stack slot). -/
  | erased
  /-- Passed directly in one register (GPR or XMM). -/
  | inReg (r : RegSlot)
  /-- Passed directly in two registers (SysV 9..16B aggregate or slice). -/
  | inTwoRegs (r0 r1 : RegSlot)
  /-- Passed directly in one AAPCS64 register (`x0..x7` or `v0..v7`). -/
  | inAapcsReg (r : AapcsRegSlot)
  /-- Passed directly in consecutive AAPCS64 registers (9..16B GPR pair or HFA `v` registers). -/
  | inAapcsRegs (rs : List AapcsRegSlot)
  /-- Passed by value on the outgoing stack at `offset` occupying `slotBytes` (multiple of 8). -/
  | byValStack (offset slotBytes : Nat)
  /-- Passed by hidden pointer in a GPR (Win64 non-{1,2,4,8}B agg, C array decay, or SysV internal >16B struct). -/
  | byPtrInReg (r : GprReg)
  /-- Passed by hidden pointer in an AAPCS64 GPR (`x0..x7`). -/
  | byPtrInAapcsReg (r : AapcsGpr)
  /-- Passed by hidden pointer spilled to the outgoing stack at `offset`. -/
  | byPtrOnStack (offset : Nat)
  /-- Win64 variadic float in positional slot `0..3`: passed in `XMMi` and mirrored in `GPRi`. -/
  | inRegAndMirrorGpr (x : XmmReg) (g : GprReg)
  deriving DecidableEq, Repr, BEq

/-- Return value passing decision. -/
inductive RetPassing where
  | retVoid
  | retInReg (r : RegSlot)
  | retInTwoRegs (r0 r1 : RegSlot)
  | retSret (ptrReg : GprReg)
  | retAapcsReg (r : AapcsRegSlot)
  | retAapcsRegs (rs : List AapcsRegSlot)
  | retAapcsSret (ptrReg : AapcsGpr)
  deriving DecidableEq, Repr, BEq

/-- Complete calling-convention plan for a call signature. -/
structure CallPlan where
  target : TargetAbi
  linkage : LinkageKind
  isVariadic : Bool
  ret : RetPassing
  args : List ArgPassing
  shadowSpaceBytes : Nat
  outStackBytes : Nat
  sysvAlSseCount : Option Nat
  win64NeedsUnwindInfo : Bool
  deriving DecidableEq, Repr, BEq

/-! ## 2. Register Indexing and Size Helpers -/

/-- Win64 aggregate by-value size predicate: strictly `{1, 2, 4, 8}` bytes. -/
def win64AggByValueSize (sz : Nat) : Bool :=
  sz == 1 || sz == 2 || sz == 4 || sz == 8

theorem win64AggByValueSize_iff (sz : Nat) :
    win64AggByValueSize sz = true ↔ sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 := by
  unfold win64AggByValueSize
  simp [Bool.or_eq_true, beq_iff_eq]
  omega

/-- SysV AMD64 integer parameter register by 0-based index (`0..5`). -/
def sysvGpr (idx : Nat) : GprReg :=
  match idx with
  | 0 => .rdi
  | 1 => .rsi
  | 2 => .rdx
  | 3 => .rcx
  | 4 => .r8
  | _ => .r9

/-- Win64 integer parameter register by 0-based positional slot (`0..3`). -/
def win64Gpr (idx : Nat) : GprReg :=
  match idx with
  | 0 => .rcx
  | 1 => .rdx
  | 2 => .r8
  | _ => .r9

/-- XMM parameter register by 0-based index (`0..7` on SysV, `0..3` on Win64). -/
def xmmByIdx (idx : Nat) : XmmReg :=
  match idx with
  | 0 => .xmm0
  | 1 => .xmm1
  | 2 => .xmm2
  | 3 => .xmm3
  | 4 => .xmm4
  | 5 => .xmm5
  | 6 => .xmm6
  | _ => .xmm7

/-- AAPCS64 integer parameter register by 0-based index (`0..7` → `x0..x7`). -/
def aapcsGpr (idx : Nat) : AapcsGpr :=
  match idx with
  | 0 => .x0
  | 1 => .x1
  | 2 => .x2
  | 3 => .x3
  | 4 => .x4
  | 5 => .x5
  | 6 => .x6
  | _ => .x7

/-- AAPCS64 FP/SIMD parameter register by 0-based index (`0..7` → `v0..v7`). -/
def aapcsVec (idx : Nat) : AapcsVec :=
  match idx with
  | 0 => .v0
  | 1 => .v1
  | 2 => .v2
  | 3 => .v3
  | 4 => .v4
  | 5 => .v5
  | 6 => .v6
  | _ => .v7

/-- Predicate identifying an AAPCS64 Homogeneous Floating-point Aggregate (1..4 `f32`/`f64`). -/
def isHfa (elemSize count : Nat) : Bool :=
  (elemSize == 4 || elemSize == 8) && (1 ≤ count) && (count ≤ 4)

theorem aapcsGpr_injective {i j : Nat} (hi : i < 8) (hj : j < 8)
    (heq : aapcsGpr i = aapcsGpr j) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => cases heq
  | i + 8, _ => omega
  | _, j + 8 => omega

theorem aapcsVec_injective {i j : Nat} (hi : i < 8) (hj : j < 8)
    (heq : aapcsVec i = aapcsVec j) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => cases heq
  | i + 8, _ => omega
  | _, j + 8 => omega

theorem sysvGpr_injective {i j : Nat} (hi : i < 6) (hj : j < 6)
    (heq : sysvGpr i = sysvGpr j) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 => cases heq
  | i + 6, _ => omega
  | _, j + 6 => omega

theorem win64Gpr_injective {i j : Nat} (hi : i < 4) (hj : j < 4)
    (heq : win64Gpr i = win64Gpr j) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 => cases heq
  | i + 4, _ => omega
  | _, j + 4 => omega

theorem xmmByIdx_injective {i j : Nat} (hi : i < 8) (hj : j < 8)
    (heq : xmmByIdx i = xmmByIdx j) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => cases heq
  | i + 8, _ => omega
  | _, j + 8 => omega

/-! ## 3. Pure Return & Parameter Classifier -/

/-- Classify how a return value is passed on `target`. -/
def classifyReturn (target : TargetAbi) (retTy : TypeLayout) : RetPassing :=
  match target, retTy with
  | _, .voidTy => .retVoid
  | .aapcs64, .intScalar sz =>
      if sz == 0 then .retVoid else .retAapcsReg (.x .x0)
  | .aapcs64, .floatScalar sz =>
      if sz == 0 then .retVoid else .retAapcsReg (.v .v0)
  | .aapcs64, .sliceAgg => .retAapcsRegs [.x .x0, .x .x1]
  | .aapcs64, .hfaAgg esz cnt =>
      if cnt == 0 || esz == 0 then .retVoid
      else if isHfa esz cnt then
        .retAapcsRegs ((List.range cnt).map (fun k => .v (aapcsVec k)))
      else
        let sz := esz * cnt
        if sz > 16 then .retAapcsSret .x8
        else if sz ≤ 8 then .retAapcsReg (.x .x0)
        else .retAapcsRegs [.x .x0, .x .x1]
  | .aapcs64, .arrayAgg sz _ =>
      if sz == 0 then .retVoid
      else if sz > 16 then .retAapcsSret .x8
      else if sz ≤ 8 then .retAapcsReg (.x .x0)
      else .retAapcsRegs [.x .x0, .x .x1]
  | .aapcs64, .structAgg sz _ _ _ =>
      if sz == 0 then .retVoid
      else if sz > 16 then .retAapcsSret .x8
      else if sz ≤ 8 then .retAapcsReg (.x .x0)
      else .retAapcsRegs [.x .x0, .x .x1]
  | .sysvAmd64, .hfaAgg esz cnt =>
      if cnt == 0 || esz == 0 then .retVoid
      else
        let sz := esz * cnt
        if sz > 16 then .retSret .rdi
        else if sz ≤ 8 then .retInReg (.xmm .xmm0)
        else .retInTwoRegs (.xmm .xmm0) (.xmm .xmm1)
  | .win64Msvc, .hfaAgg esz cnt =>
      if cnt == 0 || esz == 0 then .retVoid
      else if win64AggByValueSize (esz * cnt) then .retInReg (.gpr .rax)
      else .retSret .rcx
  | _, .intScalar _ => .retInReg (.gpr .rax)
  | _, .floatScalar _ => .retInReg (.xmm .xmm0)
  | .sysvAmd64, .sliceAgg => .retInTwoRegs (.gpr .rax) (.gpr .rdx)
  | .win64Msvc, .sliceAgg => .retSret .rcx
  | .sysvAmd64, .arrayAgg sz _ =>
      if sz > 16 then .retSret .rdi
      else if sz ≤ 8 then .retInReg (.gpr .rax)
      else .retInTwoRegs (.gpr .rax) (.gpr .rdx)
  | .win64Msvc, .arrayAgg sz _ =>
      if win64AggByValueSize sz then .retInReg (.gpr .rax)
      else .retSret .rcx
  | .win64Msvc, .structAgg sz _ _ _ =>
      if win64AggByValueSize sz then .retInReg (.gpr .rax)
      else .retSret .rcx
  | .sysvAmd64, .structAgg sz _ eb0 eb1 =>
      if sz > 16 || eb0 == .memory || (sz > 8 && eb1 == .memory) then
        .retSret .rdi
      else if sz ≤ 8 then
        .retInReg (if eb0 == .sse then .xmm .xmm0 else .gpr .rax)
      else
        match eb0, eb1 with
        | .sse, .sse => .retInTwoRegs (.xmm .xmm0) (.xmm .xmm1)
        | .sse, .integer => .retInTwoRegs (.xmm .xmm0) (.gpr .rax)
        | .integer, .sse => .retInTwoRegs (.gpr .rax) (.xmm .xmm0)
        | _, _ => .retInTwoRegs (.gpr .rax) (.gpr .rdx)

/-- Whether a return passing mode consumes slot 0 for a hidden `sret` pointer (SysV/Win64 only;
AAPCS64 uses dedicated `x8` and does NOT shift `x0..x7`). -/
def RetPassing.isSret : RetPassing → Bool
  | .retSret _ => true
  | _ => false

/-- Incremental register/stack allocation state across a parameter list. -/
structure AbiState where
  nextInt : Nat
  nextSse : Nat
  nextSlot : Nat
  outStackBytes : Nat
  deriving DecidableEq, Repr, BEq

/-- Initial state before classifying the first explicit argument. -/
def initState (target : TargetAbi) (ret : RetPassing) : AbiState :=
  let sretShift := if ret.isSret then 1 else 0
  { nextInt := sretShift
    nextSse := 0
    nextSlot := sretShift
    outStackBytes := match target with
      | .win64Msvc => 32
      | .sysvAmd64 | .aapcs64 => 0 }

/-- SysV 9..16B non-MEMORY aggregate atomic two-register (or whole-stack spill) classifier. -/
def classifySysvTwoEightbytes (eb0 eb1 : EightbyteClass) (st : AbiState) (sz : Nat) :
    ArgPassing × AbiState :=
  match eb0, eb1 with
  | .sse, .sse =>
      if st.nextSse + 2 ≤ 8 then
        (.inTwoRegs (.xmm (xmmByIdx st.nextSse)) (.xmm (xmmByIdx (st.nextSse + 1))),
          { st with nextSse := st.nextSse + 2 })
      else
        let slotSz := stackSlotSize sz
        (.byValStack st.outStackBytes slotSz, { st with outStackBytes := st.outStackBytes + slotSz })
  | .sse, _ =>
      if st.nextSse + 1 ≤ 8 && st.nextInt + 1 ≤ 6 then
        (.inTwoRegs (.xmm (xmmByIdx st.nextSse)) (.gpr (sysvGpr st.nextInt)),
          { st with nextInt := st.nextInt + 1, nextSse := st.nextSse + 1 })
      else
        let slotSz := stackSlotSize sz
        (.byValStack st.outStackBytes slotSz, { st with outStackBytes := st.outStackBytes + slotSz })
  | _, .sse =>
      if st.nextInt + 1 ≤ 6 && st.nextSse + 1 ≤ 8 then
        (.inTwoRegs (.gpr (sysvGpr st.nextInt)) (.xmm (xmmByIdx st.nextSse)),
          { st with nextInt := st.nextInt + 1, nextSse := st.nextSse + 1 })
      else
        let slotSz := stackSlotSize sz
        (.byValStack st.outStackBytes slotSz, { st with outStackBytes := st.outStackBytes + slotSz })
  | _, _ =>
      if st.nextInt + 2 ≤ 6 then
        (.inTwoRegs (.gpr (sysvGpr st.nextInt)) (.gpr (sysvGpr (st.nextInt + 1))),
          { st with nextInt := st.nextInt + 2 })
      else
        let slotSz := stackSlotSize sz
        (.byValStack st.outStackBytes slotSz, { st with outStackBytes := st.outStackBytes + slotSz })

/-- Helper classifying an AAPCS64 composite aggregate of byte size `sz`. -/
private def classifyAapcsComposite (st : AbiState) (sz : Nat) : ArgPassing × AbiState :=
  if sz == 0 then
    (.erased, st)
  else if sz > 16 then
    if st.nextInt < 8 then
      (.byPtrInAapcsReg (aapcsGpr st.nextInt), { st with nextInt := st.nextInt + 1 })
    else
      (.byPtrOnStack st.outStackBytes, { st with outStackBytes := st.outStackBytes + 8 })
  else if sz ≤ 8 then
    if st.nextInt < 8 then
      (.inAapcsReg (.x (aapcsGpr st.nextInt)), { st with nextInt := st.nextInt + 1 })
    else
      (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
  else
    if st.nextInt + 2 ≤ 8 then
      (.inAapcsRegs [.x (aapcsGpr st.nextInt), .x (aapcsGpr (st.nextInt + 1))],
        { st with nextInt := st.nextInt + 2 })
    else
      let slotSz := stackSlotSize sz
      (.byValStack st.outStackBytes slotSz, { st with outStackBytes := st.outStackBytes + slotSz })

/-- Classify a single argument and advance `AbiState`. -/
def classifyArg (target : TargetAbi) (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (ty : TypeLayout) : ArgPassing × AbiState :=
  match target with
  | .aapcs64 =>
      match ty with
      | .voidTy => (.erased, st)
      | .floatScalar sz =>
          if sz == 0 then (.erased, st)
          else if st.nextSse < 8 then
            (.inAapcsReg (.v (aapcsVec st.nextSse)), { st with nextSse := st.nextSse + 1 })
          else
            (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
      | .intScalar sz =>
          if sz == 0 then (.erased, st)
          else if st.nextInt < 8 then
            (.inAapcsReg (.x (aapcsGpr st.nextInt)), { st with nextInt := st.nextInt + 1 })
          else
            (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
      | .hfaAgg esz cnt =>
          if cnt == 0 || esz == 0 then (.erased, st)
          else if isHfa esz cnt then
            if st.nextSse + cnt ≤ 8 then
              (.inAapcsRegs ((List.range cnt).map (fun k => .v (aapcsVec (st.nextSse + k)))),
                { st with nextSse := st.nextSse + cnt })
            else
              let slotSz := stackSlotSize (esz * cnt)
              (.byValStack st.outStackBytes slotSz,
                { st with outStackBytes := st.outStackBytes + slotSz })
          else
            classifyAapcsComposite st (esz * cnt)
      | .arrayAgg sz _ =>
          match linkage with
          | .externC =>
              if st.nextInt < 8 then
                (.byPtrInAapcsReg (aapcsGpr st.nextInt), { st with nextInt := st.nextInt + 1 })
              else
                (.byPtrOnStack st.outStackBytes, { st with outStackBytes := st.outStackBytes + 8 })
          | .internalStatic =>
              classifyAapcsComposite st sz
      | .structAgg sz _ _ _ =>
          classifyAapcsComposite st sz
      | .sliceAgg =>
          if st.nextInt + 2 ≤ 8 then
            (.inAapcsRegs [.x (aapcsGpr st.nextInt), .x (aapcsGpr (st.nextInt + 1))],
              { st with nextInt := st.nextInt + 2 })
          else
            (.byValStack st.outStackBytes 16, { st with outStackBytes := st.outStackBytes + 16 })
  | .win64Msvc =>
      match ty with
      | .voidTy => (.erased, st)
      | .floatScalar _ =>
          if st.nextSlot < 4 then
            let x := xmmByIdx st.nextSlot
            let g := win64Gpr st.nextSlot
            let arg := if isVariadic then .inRegAndMirrorGpr x g else .inReg (.xmm x)
            (arg, { st with nextSlot := st.nextSlot + 1 })
          else
            (.byValStack st.outStackBytes 8,
              { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
      | .hfaAgg esz cnt =>
          if cnt == 0 || esz == 0 then (.erased, st)
          else if win64AggByValueSize (esz * cnt) then
            if st.nextSlot < 4 then
              (.inReg (.gpr (win64Gpr st.nextSlot)), { st with nextSlot := st.nextSlot + 1 })
            else
              (.byValStack st.outStackBytes 8,
                { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
          else
            if st.nextSlot < 4 then
              (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })
            else
              (.byPtrOnStack st.outStackBytes,
                { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
      | .structAgg sz _ _ _ =>
          if win64AggByValueSize sz then
            if st.nextSlot < 4 then
              (.inReg (.gpr (win64Gpr st.nextSlot)), { st with nextSlot := st.nextSlot + 1 })
            else
              (.byValStack st.outStackBytes 8,
                { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
          else
            if st.nextSlot < 4 then
              (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })
            else
              (.byPtrOnStack st.outStackBytes,
                { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
      | .arrayAgg sz _ =>
          match linkage with
          | .externC =>
              if st.nextSlot < 4 then
                (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })
              else
                (.byPtrOnStack st.outStackBytes,
                  { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
          | .internalStatic =>
              if sz == 0 then (.erased, st)
              else if st.nextSlot < 4 then
                (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })
              else
                (.byPtrOnStack st.outStackBytes,
                  { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
      | .sliceAgg =>
          if st.nextSlot < 4 then
            (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })
          else
            (.byPtrOnStack st.outStackBytes,
              { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
      | .intScalar sz =>
          if sz == 0 then (.erased, st)
          else if st.nextSlot < 4 then
            (.inReg (.gpr (win64Gpr st.nextSlot)), { st with nextSlot := st.nextSlot + 1 })
          else
            (.byValStack st.outStackBytes 8,
              { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })
  | .sysvAmd64 =>
      match ty with
      | .voidTy => (.erased, st)
      | .floatScalar sz =>
          if sz == 0 then (.erased, st)
          else if st.nextSse < 8 then
            (.inReg (.xmm (xmmByIdx st.nextSse)), { st with nextSse := st.nextSse + 1 })
          else
            (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
      | .hfaAgg esz cnt =>
          if cnt == 0 || esz == 0 then (.erased, st)
          else
            let sz := esz * cnt
            if sz > 16 then
              match linkage with
              | .externC =>
                  let slotSz := stackSlotSize sz
                  (.byValStack st.outStackBytes slotSz,
                    { st with outStackBytes := st.outStackBytes + slotSz })
              | .internalStatic =>
                  if st.nextInt < 6 then
                    (.byPtrInReg (sysvGpr st.nextInt), { st with nextInt := st.nextInt + 1 })
                  else
                    (.byPtrOnStack st.outStackBytes, { st with outStackBytes := st.outStackBytes + 8 })
            else if sz ≤ 8 then
              if st.nextSse < 8 then
                (.inReg (.xmm (xmmByIdx st.nextSse)), { st with nextSse := st.nextSse + 1 })
              else
                (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
            else
              classifySysvTwoEightbytes .sse .sse st sz
      | .structAgg sz _ eb0 eb1 =>
          if sz == 0 then (.erased, st)
          else if sz > 16 || eb0 == .memory || (sz > 8 && eb1 == .memory) then
            match linkage with
            | .externC =>
                -- SysV AMD64 MEMORY class: pass >16B extern/export "C" structs by value on stack.
                let slotSz := stackSlotSize sz
                (.byValStack st.outStackBytes slotSz,
                  { st with outStackBytes := st.outStackBytes + slotSz })
            | .internalStatic =>
                -- Fermix internal static function: pass >16B read-only structs by hidden pointer.
                if st.nextInt < 6 then
                  (.byPtrInReg (sysvGpr st.nextInt), { st with nextInt := st.nextInt + 1 })
                else
                  (.byPtrOnStack st.outStackBytes, { st with outStackBytes := st.outStackBytes + 8 })
          else if sz ≤ 8 then
            if eb0 == .sse then
              if st.nextSse < 8 then
                (.inReg (.xmm (xmmByIdx st.nextSse)), { st with nextSse := st.nextSse + 1 })
              else
                (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
            else
              if st.nextInt < 6 then
                (.inReg (.gpr (sysvGpr st.nextInt)), { st with nextInt := st.nextInt + 1 })
              else
                (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
          else
            classifySysvTwoEightbytes eb0 eb1 st sz
      | .arrayAgg sz _ =>
          match linkage with
          | .externC =>
              -- C ABI array-to-pointer decay across `extern "C"` / `export "C"` boundary.
              if st.nextInt < 6 then
                (.byPtrInReg (sysvGpr st.nextInt), { st with nextInt := st.nextInt + 1 })
              else
                (.byPtrOnStack st.outStackBytes, { st with outStackBytes := st.outStackBytes + 8 })
          | .internalStatic =>
              if sz == 0 then (.erased, st)
              else if sz > 16 then
                if st.nextInt < 6 then
                  (.byPtrInReg (sysvGpr st.nextInt), { st with nextInt := st.nextInt + 1 })
                else
                  (.byPtrOnStack st.outStackBytes, { st with outStackBytes := st.outStackBytes + 8 })
              else if sz ≤ 8 then
                if st.nextInt < 6 then
                  (.inReg (.gpr (sysvGpr st.nextInt)), { st with nextInt := st.nextInt + 1 })
                else
                  (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })
              else
                if st.nextInt + 2 ≤ 6 then
                  (.inTwoRegs (.gpr (sysvGpr st.nextInt)) (.gpr (sysvGpr (st.nextInt + 1))),
                    { st with nextInt := st.nextInt + 2 })
                else
                  let slotSz := stackSlotSize sz
                  (.byValStack st.outStackBytes slotSz,
                    { st with outStackBytes := st.outStackBytes + slotSz })
      | .sliceAgg =>
          if st.nextInt + 2 ≤ 6 then
            (.inTwoRegs (.gpr (sysvGpr st.nextInt)) (.gpr (sysvGpr (st.nextInt + 1))),
              { st with nextInt := st.nextInt + 2 })
          else
            (.byValStack st.outStackBytes 16, { st with outStackBytes := st.outStackBytes + 16 })
      | .intScalar sz =>
          if sz == 0 then (.erased, st)
          else if st.nextInt < 6 then
            (.inReg (.gpr (sysvGpr st.nextInt)), { st with nextInt := st.nextInt + 1 })
          else
            (.byValStack st.outStackBytes 8, { st with outStackBytes := st.outStackBytes + 8 })

/-- Classify a list of arguments left-to-right from state `st`. -/
def classifyArgs (target : TargetAbi) (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) : List TypeLayout → List ArgPassing × AbiState
  | [] => ([], st)
  | ty :: rest =>
      let (a, st1) := classifyArg target linkage isVariadic st ty
      let (as, stEnd) := classifyArgs target linkage isVariadic st1 rest
      (a :: as, stEnd)

/-- Top-level pure calling-convention classifier (`fermix#631` Phase 1 SSOT). -/
def classifyCall (target : TargetAbi) (linkage : LinkageKind) (isVariadic : Bool)
    (retTy : TypeLayout) (argTys : List TypeLayout) : CallPlan :=
  let ret := classifyReturn target retTy
  let st0 := initState target ret
  let (args, stEnd) := classifyArgs target linkage isVariadic st0 argTys
  let shadow := match target with
    | .win64Msvc => 32
    | .sysvAmd64 | .aapcs64 => 0
  let alCount :=
    match target, isVariadic with
    | .sysvAmd64, true => some stEnd.nextSse
    | _, _ => none
  { target := target
    linkage := linkage
    isVariadic := isVariadic
    ret := ret
    args := args
    shadowSpaceBytes := shadow
    outStackBytes := stEnd.outStackBytes
    sysvAlSseCount := alCount
    win64NeedsUnwindInfo := target == .win64Msvc }

/-- Call-site outgoing stack frame size rounded up to preserve 16-byte alignment (`RSP ≡ 0 mod 16`). -/
def callSiteFrameBytes (plan : CallPlan) : Nat :=
  alignUp16 plan.outStackBytes

/-! ## 4. Soundness Theorems -/

/-- Extract the physical x86-64 registers occupied by a single `ArgPassing`. -/
def argRegs : ArgPassing → List RegSlot
  | .inReg r => [r]
  | .inTwoRegs r0 r1 => [r0, r1]
  | .byPtrInReg g => [.gpr g]
  | .inRegAndMirrorGpr x g => [.xmm x, .gpr g]
  | .erased | .inAapcsReg _ | .inAapcsRegs _ | .byPtrInAapcsReg _
  | .byValStack _ _ | .byPtrOnStack _ => []

/-- Extract the physical AAPCS64 registers occupied by a single `ArgPassing`. -/
def argAapcsRegs : ArgPassing → List AapcsRegSlot
  | .inAapcsReg r => [r]
  | .inAapcsRegs rs => rs
  | .byPtrInAapcsReg g => [.x g]
  | _ => []

/-- Extract the hidden `sret` register (if any) from a `RetPassing` (x86-64). -/
def retSretRegs : RetPassing → List RegSlot
  | .retSret g => [.gpr g]
  | _ => []

/-- Extract the hidden `sret` register (if any) from a `RetPassing` (AAPCS64). -/
def retAapcsSretRegs : RetPassing → List AapcsRegSlot
  | .retAapcsSret g => [.x g]
  | _ => []

/-- Extract the stack `(offset, size)` interval (if any) of a single `ArgPassing`. -/
def argStackSpan : ArgPassing → Option (Nat × Nat)
  | .byValStack off sz => some (off, sz)
  | .byPtrOnStack off => some (off, 8)
  | _ => none

/-- Count XMM register slots consumed by a single `ArgPassing`. -/
def argXmmCount : ArgPassing → Nat
  | .inReg (.xmm _) => 1
  | .inTwoRegs (.xmm _) (.xmm _) => 2
  | .inTwoRegs (.xmm _) (.gpr _) => 1
  | .inTwoRegs (.gpr _) (.xmm _) => 1
  | .inRegAndMirrorGpr _ _ => 1
  | _ => 0

/-- Total XMM register slots across a list of classified arguments. -/
def argsXmmCount (args : List ArgPassing) : Nat :=
  args.foldr (fun a acc => argXmmCount a + acc) 0

/-! ### 4.1 SysV `extern "C"` >16B `MEMORY` Class vs Internal Static Distinction -/

/-- **PR #629 / Issue #631 core law**: On SysV AMD64 with `extern "C"` / `export "C"` linkage,
any `structAgg` with `size > 16` is ALWAYS passed by value on the stack (`byValStack`), never
by hidden pointer in a GPR. -/
theorem sysv_externC_large_struct_is_memory
    (isVariadic : Bool) (st : AbiState) (sz align : Nat) (eb0 eb1 : EightbyteClass)
    (hsz : sz > 16) :
    classifyArg .sysvAmd64 .externC isVariadic st (.structAgg sz align eb0 eb1) =
      (.byValStack st.outStackBytes (stackSlotSize sz),
        { st with outStackBytes := st.outStackBytes + stackSlotSize sz }) := by
  unfold classifyArg
  have hne0 : (sz == 0) = false := by
    cases sz with
    | zero => omega
    | succ _ => rfl
  have hcond : (decide (sz > 16) || eb0 == .memory || (decide (sz > 8) && eb1 == .memory)) = true := by
    simp [hsz]
  simp [hne0, hcond]

/-- On SysV AMD64 with `internalStatic` linkage, a `>16B` struct is passed by hidden pointer
(`byPtrInReg` while GPR slots `< 6`, else `byPtrOnStack`), matching Stage-1 Route A C23 lowering. -/
theorem sysv_internal_large_struct_by_ptr
    (isVariadic : Bool) (st : AbiState) (sz align : Nat) (eb0 eb1 : EightbyteClass)
    (hsz : sz > 16) :
    (st.nextInt < 6 →
      (classifyArg .sysvAmd64 .internalStatic isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrInReg (sysvGpr st.nextInt)) ∧
    (¬ st.nextInt < 6 →
      (classifyArg .sysvAmd64 .internalStatic isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrOnStack st.outStackBytes) := by
  unfold classifyArg
  have hne0 : (sz == 0) = false := by
    cases sz with
    | zero => omega
    | succ _ => rfl
  have hcond : (decide (sz > 16) || eb0 == .memory || (decide (sz > 8) && eb1 == .memory)) = true := by
    simp [hsz]
  constructor
  · intro hlt
    simp [hne0, hcond, hlt]
  · intro hge
    simp [hne0, hcond, hge]

/-! ### 4.2 Win64 Aggregate Value-Size Law -/

/-- On Win64/MSVC, a `structAgg` return uses `retSret .rcx` iff `size ∉ {1, 2, 4, 8}`. -/
theorem win64_struct_return_sret_iff (sz align : Nat) (eb0 eb1 : EightbyteClass) :
    classifyReturn .win64Msvc (.structAgg sz align eb0 eb1) = .retSret .rcx ↔
      ¬ (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8) := by
  unfold classifyReturn
  constructor
  · intro h hval
    have hb : win64AggByValueSize sz = true := (win64AggByValueSize_iff sz).2 hval
    simp [hb] at h
  · intro hnot
    have hb : win64AggByValueSize sz = false := by
      cases hv : win64AggByValueSize sz
      · rfl
      · exact False.elim (hnot ((win64AggByValueSize_iff sz).1 hv))
    simp [hb]

/-- On Win64/MSVC, any `structAgg` with `size ∉ {1, 2, 4, 8}` is passed by hidden pointer
(`byPtrInReg` in slots `0..3`, `byPtrOnStack` thereafter). -/
theorem win64_non_pow2_struct_by_ptr
    (linkage : LinkageKind) (isVariadic : Bool) (st : AbiState)
    (sz align : Nat) (eb0 eb1 : EightbyteClass)
    (hnot : ¬ (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)) :
    (st.nextSlot < 4 →
      (classifyArg .win64Msvc linkage isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrInReg (win64Gpr st.nextSlot)) ∧
    (¬ st.nextSlot < 4 →
      (classifyArg .win64Msvc linkage isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrOnStack st.outStackBytes) := by
  have hb : win64AggByValueSize sz = false := by
    cases hv : win64AggByValueSize sz
    · rfl
    · exact False.elim (hnot ((win64AggByValueSize_iff sz).1 hv))
  unfold classifyArg
  constructor
  · intro hlt
    simp [hb, hlt]
  · intro hge
    simp [hb, hge]

/-! ### 4.3 `sret` Slot Reservation -/

/-- Whenever `classifyReturn` produces `retSret`, `initState` reserves slot 0 (`nextInt = 1`
and `nextSlot = 1`), shifting all explicit arguments right by one slot. -/
theorem sret_reserves_first_slot (target : TargetAbi) (g : GprReg) :
    (initState target (.retSret g)).nextInt = 1 ∧
    (initState target (.retSret g)).nextSlot = 1 := by
  simp [initState, RetPassing.isSret]

/-! ### 4.4 State Monotonicity, Stack Alignment, and Win64 32B Shadow Space -/

/-- Well-formedness invariant maintained across `classifyArg` steps. -/
structure StateInv (target : TargetAbi) (st : AbiState) : Prop where
  intLe : st.nextInt ≤ if target = .aapcs64 then 8 else 6
  sseLe8 : st.nextSse ≤ 8
  stackMod8 : st.outStackBytes % 8 = 0
  win64Shadow : target = .win64Msvc → 32 ≤ st.outStackBytes

theorem initState_inv (target : TargetAbi) (ret : RetPassing) :
    StateInv target (initState target ret) := by
  cases target <;> cases ret <;> constructor <;> simp [initState, RetPassing.isSret]

/-- Step invariant predicate on `(arg, st')` produced from `st`. -/
def StepInv (target : TargetAbi) (st : AbiState) (res : ArgPassing × AbiState) : Prop :=
  StateInv target res.2 ∧
  st.nextInt ≤ res.2.nextInt ∧
  st.nextSse ≤ res.2.nextSse ∧
  st.nextSlot ≤ res.2.nextSlot ∧
  st.outStackBytes ≤ res.2.outStackBytes ∧
  (∀ off sz, argStackSpan res.1 = some (off, sz) →
    off = st.outStackBytes ∧ off % 8 = 0 ∧ 0 < sz ∧ off + sz ≤ res.2.outStackBytes)

private theorem stepInv_noStack {target : TargetAbi} {st : AbiState} {a : ArgPassing}
    {ni ns nl no : Nat}
    (hnone : argStackSpan a = none)
    (hi : ni ≤ if target = .aapcs64 then 8 else 6) (hs : ns ≤ 8) (hmod : no % 8 = 0)
    (hsh : target = .win64Msvc → 32 ≤ no)
    (hmi : st.nextInt ≤ ni) (hms : st.nextSse ≤ ns)
    (hml : st.nextSlot ≤ nl) (hmo : st.outStackBytes ≤ no) :
    StepInv target st (a, { nextInt := ni, nextSse := ns, nextSlot := nl, outStackBytes := no }) := by
  refine ⟨⟨hi, hs, hmod, hsh⟩, hmi, hms, hml, hmo, ?_⟩
  intro off sz hsp
  rw [hnone] at hsp
  cases hsp

private theorem stepInv_withStack {target : TargetAbi} {st : AbiState} {a : ArgPassing}
    {ni ns nl no sz : Nat}
    (hsome : argStackSpan a = some (st.outStackBytes, sz))
    (hpos : 0 < sz) (hszMod : sz % 8 = 0)
    (hinv : StateInv target st)
    (hi : ni ≤ if target = .aapcs64 then 8 else 6) (hs : ns ≤ 8)
    (hmi : st.nextInt ≤ ni) (hms : st.nextSse ≤ ns)
    (hml : st.nextSlot ≤ nl)
    (hout : no = st.outStackBytes + sz) :
    StepInv target st (a, { nextInt := ni, nextSse := ns, nextSlot := nl, outStackBytes := no }) := by
  obtain ⟨_, _, hmod, hsh⟩ := hinv
  refine ⟨⟨hi, hs, by dsimp only; omega, fun ht => by dsimp only; have := hsh ht; omega⟩,
    hmi, hms, hml, by dsimp only; omega, ?_⟩
  intro off sz' hsp
  dsimp only at hsp ⊢
  rw [hsome] at hsp
  injection hsp with hpair
  injection hpair with hoff hsz'
  subst hoff; subst hsz'
  exact ⟨rfl, hmod, hpos, by omega⟩

private theorem classifyAapcsComposite_step_inv (st : AbiState) (sz : Nat)
    (hinv : StateInv .aapcs64 st) :
    StepInv .aapcs64 st (classifyAapcsComposite st sz) := by
  obtain ⟨hi, hs, hmod, hsh⟩ := hinv
  dsimp only [classifyAapcsComposite]
  by_cases h0 : sz == 0
  · simp only [h0, ↓reduceIte]
    exact stepInv_noStack rfl hi hs hmod hsh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  · by_cases hgt : sz > 16
    · by_cases hlt : st.nextInt < 8
      · simp only [h0, hgt, hlt, Bool.false_eq_true, ↓reduceIte]
        exact stepInv_noStack rfl (by simp only [↓reduceIte]; omega) hs hmod hsh (by omega) (by omega) (by omega) (by omega)
      · simp only [h0, hgt, hlt, Bool.false_eq_true, ↓reduceIte]
        exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    · by_cases hle8 : sz ≤ 8
      · by_cases hlt : st.nextInt < 8
        · simp only [h0, hgt, hle8, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_noStack rfl (by simp only [↓reduceIte]; omega) hs hmod hsh (by omega) (by omega) (by omega) (by omega)
        · simp only [h0, hgt, hle8, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
      · by_cases hfit : st.nextInt + 2 ≤ 8
        · simp only [h0, hgt, hle8, hfit, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_noStack rfl (by simp only [↓reduceIte]; omega) hs hmod hsh (by omega) (by omega) (by omega) (by omega)
        · simp only [h0, hgt, hle8, hfit, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_withStack rfl (stackSlotSize_pos sz) (stackSlotSize_mod8 sz)
            ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl

private theorem classifySysvTwoEightbytes_step_inv (eb0 eb1 : EightbyteClass)
    (st : AbiState) (sz : Nat) (hinv : StateInv .sysvAmd64 st) :
    StepInv .sysvAmd64 st (classifySysvTwoEightbytes eb0 eb1 st sz) := by
  obtain ⟨hi, hs, hmod, _⟩ := hinv
  have hi6 : st.nextInt ≤ 6 := by simpa using hi
  have hpos := stackSlotSize_pos sz
  have hsm := stackSlotSize_mod8 sz
  cases eb0 <;> cases eb1 <;> dsimp only [classifySysvTwoEightbytes] <;> split
  all_goals
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    first
    | exact stepInv_withStack rfl hpos hsm ⟨hi, hs, hmod, fun h => by cases h⟩
        hi hs (by omega) (by omega) (by omega) rfl
    | exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) (by omega) hmod
        (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)

theorem classifyArg_step_inv (target : TargetAbi) (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (ty : TypeLayout) (hinv : StateInv target st) :
    StepInv target st (classifyArg target linkage isVariadic st ty) := by
  obtain ⟨hi, hs, hmod, hsh⟩ := hinv
  cases target with
  | aapcs64 =>
    cases ty with
    | voidTy =>
      dsimp only [classifyArg]
      exact stepInv_noStack rfl hi hs hmod hsh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    | floatScalar sz =>
      by_cases h0 : sz == 0
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod hsh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hlt : st.nextSse < 8
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_noStack rfl hi (by omega) hmod hsh (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | intScalar sz =>
      by_cases h0 : sz == 0
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod hsh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hlt : st.nextInt < 8
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_noStack rfl (by simp only [↓reduceIte]; omega) hs hmod hsh (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | hfaAgg esz cnt =>
      by_cases h0 : (cnt == 0 || esz == 0) = true
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod hsh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hhfa : isHfa esz cnt = true
        · by_cases hfit : st.nextSse + cnt ≤ 8
          · dsimp only [classifyArg]; simp only [h0, hhfa, hfit, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_noStack rfl hi (by omega) hmod hsh (by omega) (by omega) (by omega) (by omega)
          · dsimp only [classifyArg]; simp only [h0, hhfa, hfit, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_withStack rfl (stackSlotSize_pos (esz * cnt)) (stackSlotSize_mod8 (esz * cnt))
              ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
        · dsimp only [classifyArg]; simp only [h0, hhfa, Bool.false_eq_true, ↓reduceIte]
          exact classifyAapcsComposite_step_inv st (esz * cnt) ⟨hi, hs, hmod, hsh⟩
    | arrayAgg sz _ =>
      cases linkage with
      | externC =>
        by_cases hlt : st.nextInt < 8
        · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
          exact stepInv_noStack rfl (by simp only [↓reduceIte]; omega) hs hmod hsh (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
      | internalStatic =>
        dsimp only [classifyArg]
        exact classifyAapcsComposite_step_inv st sz ⟨hi, hs, hmod, hsh⟩
    | structAgg sz _ _ _ =>
      dsimp only [classifyArg]
      exact classifyAapcsComposite_step_inv st sz ⟨hi, hs, hmod, hsh⟩
    | sliceAgg =>
      by_cases hfit : st.nextInt + 2 ≤ 8
      · dsimp only [classifyArg]; simp only [hfit, ↓reduceIte]
        exact stepInv_noStack rfl (by simp only [↓reduceIte]; omega) hs hmod hsh (by omega) (by omega) (by omega) (by omega)
      · dsimp only [classifyArg]; simp only [hfit, ↓reduceIte]
        exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
  | win64Msvc =>
    have hsh32 : 32 ≤ st.outStackBytes := hsh rfl
    cases ty with
    | voidTy =>
      dsimp only [classifyArg]
      exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    | floatScalar _ =>
      by_cases hlt : st.nextSlot < 4
      · cases isVariadic <;> dsimp only [classifyArg] <;> simp only [hlt, ↓reduceIte]
        · exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
        · exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
      · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
        exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | hfaAgg esz cnt =>
      by_cases h0 : (cnt == 0 || esz == 0) = true
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hbv : win64AggByValueSize (esz * cnt) = true
        · by_cases hlt : st.nextSlot < 4
          · dsimp only [classifyArg]; simp only [h0, hbv, hlt, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
          · dsimp only [classifyArg]; simp only [h0, hbv, hlt, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
        · by_cases hlt : st.nextSlot < 4
          · dsimp only [classifyArg]; simp only [h0, hbv, hlt, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
          · dsimp only [classifyArg]; simp only [h0, hbv, hlt, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | structAgg sz align eb0 eb1 =>
      by_cases hbv : win64AggByValueSize sz = true
      · by_cases hlt : st.nextSlot < 4
        · dsimp only [classifyArg]; simp only [hbv, hlt, ↓reduceIte]
          exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [hbv, hlt, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
      · by_cases hlt : st.nextSlot < 4
        · dsimp only [classifyArg]; simp only [hbv, hlt, ↓reduceIte]
          exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [hbv, hlt, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | arrayAgg sz _ =>
      cases linkage with
      | externC =>
        by_cases hlt : st.nextSlot < 4
        · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
          exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
      | internalStatic =>
        by_cases h0 : sz == 0
        · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
          exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        · by_cases hlt : st.nextSlot < 4
          · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
          · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | sliceAgg =>
      by_cases hlt : st.nextSlot < 4
      · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
      · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
        exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | intScalar sz =>
      by_cases h0 : sz == 0
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hlt : st.nextSlot < 4
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_noStack rfl hi hs hmod (fun _ => hsh32) (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
  | sysvAmd64 =>
    cases ty with
    | voidTy =>
      dsimp only [classifyArg]
      exact stepInv_noStack rfl hi hs hmod (fun h => by cases h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    | floatScalar sz =>
      by_cases h0 : sz == 0
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod (fun h => by cases h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hlt : st.nextSse < 8
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_noStack rfl hi (by omega) hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | hfaAgg esz cnt =>
      by_cases h0 : (cnt == 0 || esz == 0) = true
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod (fun h => by cases h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hgt : esz * cnt > 16
        · cases linkage with
          | externC =>
            dsimp only [classifyArg]; simp only [h0, hgt, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_withStack rfl (stackSlotSize_pos (esz * cnt)) (stackSlotSize_mod8 (esz * cnt))
              ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
          | internalStatic =>
            by_cases hlt : st.nextInt < 6
            · dsimp only [classifyArg]; simp only [h0, hgt, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
            · dsimp only [classifyArg]; simp only [h0, hgt, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
        · by_cases hle8 : esz * cnt ≤ 8
          · by_cases hlt : st.nextSse < 8
            · dsimp only [classifyArg]; simp only [h0, hgt, hle8, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_noStack rfl hi (by omega) hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
            · dsimp only [classifyArg]; simp only [h0, hgt, hle8, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
          · dsimp only [classifyArg]; simp only [h0, hgt, hle8, Bool.false_eq_true, ↓reduceIte]
            exact classifySysvTwoEightbytes_step_inv .sse .sse st (esz * cnt) ⟨hi, hs, hmod, hsh⟩
    | structAgg sz align eb0 eb1 =>
      by_cases h0 : sz == 0
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod (fun h => by cases h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hmem : (decide (sz > 16) || eb0 == .memory || (decide (sz > 8) && eb1 == .memory)) = true
        · cases linkage with
          | externC =>
            dsimp only [classifyArg]; simp only [h0, hmem, Bool.false_eq_true, ↓reduceIte]
            exact stepInv_withStack rfl (stackSlotSize_pos sz) (stackSlotSize_mod8 sz)
              ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
          | internalStatic =>
            by_cases hlt : st.nextInt < 6
            · dsimp only [classifyArg]; simp only [h0, hmem, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
            · dsimp only [classifyArg]; simp only [h0, hmem, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
        · by_cases hle8 : sz ≤ 8
          · by_cases he0 : eb0 == .sse
            · by_cases hlt : st.nextSse < 8
              · dsimp only [classifyArg]; simp only [h0, hmem, hle8, he0, hlt, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_noStack rfl hi (by omega) hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
              · dsimp only [classifyArg]; simp only [h0, hmem, hle8, he0, hlt, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
            · by_cases hlt : st.nextInt < 6
              · dsimp only [classifyArg]; simp only [h0, hmem, hle8, he0, hlt, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
              · dsimp only [classifyArg]; simp only [h0, hmem, hle8, he0, hlt, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
          · dsimp only [classifyArg]; simp only [h0, hmem, hle8, Bool.false_eq_true, ↓reduceIte]
            exact classifySysvTwoEightbytes_step_inv eb0 eb1 st sz ⟨hi, hs, hmod, hsh⟩
    | arrayAgg sz align =>
      cases linkage with
      | externC =>
        by_cases hlt : st.nextInt < 6
        · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
          exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [hlt, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
      | internalStatic =>
        by_cases h0 : sz == 0
        · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
          exact stepInv_noStack rfl hi hs hmod (fun h => by cases h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        · by_cases hgt : sz > 16
          · by_cases hlt : st.nextInt < 6
            · dsimp only [classifyArg]; simp only [h0, hgt, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
            · dsimp only [classifyArg]; simp only [h0, hgt, hlt, Bool.false_eq_true, ↓reduceIte]
              exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
          · by_cases hle8 : sz ≤ 8
            · by_cases hlt : st.nextInt < 6
              · dsimp only [classifyArg]; simp only [h0, hgt, hle8, hlt, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
              · dsimp only [classifyArg]; simp only [h0, hgt, hle8, hlt, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
            · by_cases hfit : st.nextInt + 2 ≤ 6
              · dsimp only [classifyArg]; simp only [h0, hgt, hle8, hfit, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
              · dsimp only [classifyArg]; simp only [h0, hgt, hle8, hfit, Bool.false_eq_true, ↓reduceIte]
                exact stepInv_withStack rfl (stackSlotSize_pos sz) (stackSlotSize_mod8 sz)
                  ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | sliceAgg =>
      by_cases hfit : st.nextInt + 2 ≤ 6
      · dsimp only [classifyArg]; simp only [hfit, ↓reduceIte]
        exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
      · dsimp only [classifyArg]; simp only [hfit, ↓reduceIte]
        exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl
    | intScalar sz =>
      by_cases h0 : sz == 0
      · dsimp only [classifyArg]; simp only [h0, ↓reduceIte]
        exact stepInv_noStack rfl hi hs hmod (fun h => by cases h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · by_cases hlt : st.nextInt < 6
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_noStack rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hs hmod (fun h => by cases h) (by omega) (by omega) (by omega) (by omega)
        · dsimp only [classifyArg]; simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte]
          exact stepInv_withStack rfl (by decide) (by decide) ⟨hi, hs, hmod, hsh⟩ hi hs (by omega) (by omega) (by omega) rfl

theorem classifyArgs_inv (target : TargetAbi) (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (tys : List TypeLayout) (hinv : StateInv target st) :
    let (args, stEnd) := classifyArgs target linkage isVariadic st tys
    StateInv target stEnd ∧
    st.outStackBytes ≤ stEnd.outStackBytes ∧
    (∀ a ∈ args, ∀ off sz, argStackSpan a = some (off, sz) →
      st.outStackBytes ≤ off ∧ off % 8 = 0 ∧ 0 < sz ∧ off + sz ≤ stEnd.outStackBytes) := by
  induction tys generalizing st with
  | nil =>
    simp [classifyArgs]
    exact hinv
  | cons ty rest ih =>
    simp only [classifyArgs]
    have hstep := classifyArg_step_inv target linkage isVariadic st ty hinv
    rcases hca : classifyArg target linkage isVariadic st ty with ⟨a, st1⟩
    rw [hca] at hstep
    rcases hstep with ⟨hinv1, _, _, _, hle1, hspan1⟩
    have hrest := ih st1 hinv1
    rcases hcr : classifyArgs target linkage isVariadic st1 rest with ⟨as, stEnd⟩
    rw [hcr] at hrest
    rcases hrest with ⟨hinvEnd, hleEnd, hspanEnd⟩
    refine ⟨hinvEnd, Nat.le_trans hle1 hleEnd, ?_⟩
    intro x hx off sz hsp
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · obtain ⟨hoff, hmod, hpos, hbound⟩ := hspan1 off sz hsp
      exact ⟨by omega, hmod, hpos, Nat.le_trans hbound hleEnd⟩
    · obtain ⟨hoff, hmod, hpos, hbound⟩ := hspanEnd x hmem off sz hsp
      exact ⟨Nat.le_trans hle1 hoff, hmod, hpos, hbound⟩

/-- Every stack-passed argument in any `CallPlan` is 8-byte aligned and within `outStackBytes`. -/
theorem classifyCall_stack_aligned8 (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall target linkage isVariadic retTy argTys
    plan.outStackBytes % 8 = 0 ∧
    (∀ a ∈ plan.args, ∀ off sz, argStackSpan a = some (off, sz) →
      plan.shadowSpaceBytes ≤ off ∧ off % 8 = 0 ∧ 0 < sz ∧ off + sz ≤ plan.outStackBytes) := by
  have h0 := initState_inv target (classifyReturn target retTy)
  have hall := classifyArgs_inv target linkage isVariadic
    (initState target (classifyReturn target retTy)) argTys h0
  rcases hcr : classifyArgs target linkage isVariadic
      (initState target (classifyReturn target retTy)) argTys with ⟨args, stEnd⟩
  rw [hcr] at hall
  rcases hall with ⟨hinvEnd, _, hspan⟩
  dsimp only [classifyCall]
  rw [hcr]
  refine ⟨hinvEnd.stackMod8, ?_⟩
  intro a ha off sz hsp
  have h := hspan a ha off sz hsp
  cases target <;> simpa [initState] using h

/-- **Win64 32-byte shadow space preservation**: On Win64/MSVC, `shadowSpaceBytes = 32`,
`outStackBytes ≥ 32`, and every stack-passed argument begins at offset `≥ 32`. -/
theorem win64_shadow_space_preserved (linkage : LinkageKind) (isVariadic : Bool)
    (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall .win64Msvc linkage isVariadic retTy argTys
    plan.shadowSpaceBytes = 32 ∧
    32 ≤ plan.outStackBytes ∧
    plan.win64NeedsUnwindInfo = true ∧
    (∀ a ∈ plan.args, ∀ off sz, argStackSpan a = some (off, sz) → 32 ≤ off) := by
  have hstack := classifyCall_stack_aligned8 .win64Msvc linkage isVariadic retTy argTys
  have h0 := initState_inv .win64Msvc (classifyReturn .win64Msvc retTy)
  have hall := classifyArgs_inv .win64Msvc linkage isVariadic
    (initState .win64Msvc (classifyReturn .win64Msvc retTy)) argTys h0
  rcases hcr : classifyArgs .win64Msvc linkage isVariadic
      (initState .win64Msvc (classifyReturn .win64Msvc retTy)) argTys with ⟨args, stEnd⟩
  rw [hcr] at hall
  dsimp only [classifyCall] at hstack ⊢
  rw [hcr] at hstack ⊢
  refine ⟨rfl, hall.1.win64Shadow rfl, rfl, ?_⟩
  intro a ha off sz hsp
  exact (hstack.2 a ha off sz hsp).1

/-! ### 4.5 Variadic ABI Laws -/

private theorem classifySysvTwoEightbytes_xmm_delta (eb0 eb1 : EightbyteClass)
    (st : AbiState) (sz : Nat) :
    let (a, st') := classifySysvTwoEightbytes eb0 eb1 st sz
    st'.nextSse = st.nextSse + argXmmCount a := by
  cases eb0 <;> cases eb1 <;> dsimp only [classifySysvTwoEightbytes] <;> split <;> simp [argXmmCount]

/-- Exact XMM register count tracking on SysV AMD64. -/
theorem sysv_classifyArg_xmm_delta (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (ty : TypeLayout) :
    let (a, st') := classifyArg .sysvAmd64 linkage isVariadic st ty
    st'.nextSse = st.nextSse + argXmmCount a := by
  cases ty with
  | voidTy => simp [classifyArg, argXmmCount]
  | floatScalar sz =>
    by_cases h0 : sz == 0
    · simp [classifyArg, h0, argXmmCount]
    · by_cases hlt : st.nextSse < 8 <;> simp [classifyArg, h0, hlt, argXmmCount]
  | hfaAgg esz cnt =>
    by_cases h0 : (cnt == 0 || esz == 0) = true
    · simp [classifyArg, h0, argXmmCount]
    · by_cases hgt : esz * cnt > 16
      · cases linkage with
        | externC => simp [classifyArg, h0, hgt, argXmmCount]
        | internalStatic =>
          by_cases hlt : st.nextInt < 6 <;> simp [classifyArg, h0, hgt, hlt, argXmmCount]
      · by_cases hle8 : esz * cnt ≤ 8
        · by_cases hlt : st.nextSse < 8 <;> simp [classifyArg, h0, hgt, hle8, hlt, argXmmCount]
        · simp only [classifyArg, h0, hgt, hle8, ↓reduceIte, Bool.false_eq_true]
          exact classifySysvTwoEightbytes_xmm_delta .sse .sse st (esz * cnt)
  | structAgg sz align eb0 eb1 =>
    by_cases h0 : sz == 0
    · simp [classifyArg, h0, argXmmCount]
    · by_cases hmem : (decide (sz > 16) || eb0 == .memory || (decide (sz > 8) && eb1 == .memory)) = true
      · cases linkage with
        | externC => simp [classifyArg, h0, hmem, argXmmCount]
        | internalStatic =>
          by_cases hlt : st.nextInt < 6 <;> simp [classifyArg, h0, hmem, hlt, argXmmCount]
      · by_cases hle8 : sz ≤ 8
        · by_cases he0 : eb0 == .sse
          · by_cases hlt : st.nextSse < 8 <;> simp [classifyArg, h0, hmem, hle8, he0, hlt, argXmmCount]
          · by_cases hlt : st.nextInt < 6 <;> simp [classifyArg, h0, hmem, hle8, he0, hlt, argXmmCount]
        · simp only [classifyArg, h0, hmem, hle8, ↓reduceIte, Bool.false_eq_true]
          exact classifySysvTwoEightbytes_xmm_delta eb0 eb1 st sz
  | arrayAgg sz align =>
    cases linkage with
    | externC =>
      by_cases hlt : st.nextInt < 6 <;> simp [classifyArg, hlt, argXmmCount]
    | internalStatic =>
      by_cases h0 : sz == 0
      · simp [classifyArg, h0, argXmmCount]
      · by_cases hgt : sz > 16
        · by_cases hlt : st.nextInt < 6 <;> simp [classifyArg, h0, hgt, hlt, argXmmCount]
        · by_cases hle8 : sz ≤ 8
          · by_cases hlt : st.nextInt < 6 <;> simp [classifyArg, h0, hgt, hle8, hlt, argXmmCount]
          · by_cases hfit : st.nextInt + 2 ≤ 6 <;> simp [classifyArg, h0, hgt, hle8, hfit, argXmmCount]
  | sliceAgg =>
    by_cases hfit : st.nextInt + 2 ≤ 6 <;> simp [classifyArg, hfit, argXmmCount]
  | intScalar sz =>
    by_cases h0 : sz == 0
    · simp [classifyArg, h0, argXmmCount]
    · by_cases hlt : st.nextInt < 6 <;> simp [classifyArg, h0, hlt, argXmmCount]

theorem sysv_classifyArgs_xmm_total (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (tys : List TypeLayout) :
    let (args, stEnd) := classifyArgs .sysvAmd64 linkage isVariadic st tys
    stEnd.nextSse = st.nextSse + argsXmmCount args := by
  induction tys generalizing st with
  | nil => simp [classifyArgs, argsXmmCount]
  | cons ty rest ih =>
    simp only [classifyArgs]
    have hd := sysv_classifyArg_xmm_delta linkage isVariadic st ty
    rcases hca : classifyArg .sysvAmd64 linkage isVariadic st ty with ⟨a, st1⟩
    rw [hca] at hd
    have hrest := ih st1
    rcases hcr : classifyArgs .sysvAmd64 linkage isVariadic st1 rest with ⟨as, stEnd⟩
    rw [hcr] at hrest
    simp only [argsXmmCount, List.foldr_cons]
    change stEnd.nextSse = st.nextSse + (argXmmCount a + argsXmmCount as)
    omega

/-- **SysV AMD64 variadic `AL` law**: For every SysV variadic call, `sysvAlSseCount = some k`
where `k ≤ 8` and `k` equals the exact number of XMM registers assigned to arguments. -/
theorem sysv_vararg_al_exact_and_bounded (linkage : LinkageKind)
    (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall .sysvAmd64 linkage true retTy argTys
    ∃ k, plan.sysvAlSseCount = some k ∧ k ≤ 8 ∧ k = argsXmmCount plan.args := by
  have h0 := initState_inv .sysvAmd64 (classifyReturn .sysvAmd64 retTy)
  have hinv := classifyArgs_inv .sysvAmd64 linkage true
    (initState .sysvAmd64 (classifyReturn .sysvAmd64 retTy)) argTys h0
  have htot := sysv_classifyArgs_xmm_total linkage true
    (initState .sysvAmd64 (classifyReturn .sysvAmd64 retTy)) argTys
  rcases hcr : classifyArgs .sysvAmd64 linkage true
      (initState .sysvAmd64 (classifyReturn .sysvAmd64 retTy)) argTys with ⟨args, stEnd⟩
  rw [hcr] at hinv htot
  dsimp only [classifyCall]
  rw [hcr]
  refine ⟨stEnd.nextSse, rfl, hinv.1.sseLe8, ?_⟩
  simpa [initState] using htot

/-- **Win64 variadic float mirroring law**: On Win64/MSVC variadic calls, any `floatScalar`
in positional slot `s < 4` is passed in `XMM s` AND mirrored in `win64Gpr s`. -/
theorem win64_vararg_float_mirrored (linkage : LinkageKind) (st : AbiState) (sz : Nat)
    (hlt : st.nextSlot < 4) :
    classifyArg .win64Msvc linkage true st (.floatScalar sz) =
      (.inRegAndMirrorGpr (xmmByIdx st.nextSlot) (win64Gpr st.nextSlot),
        { st with nextSlot := st.nextSlot + 1 }) := by
  simp [classifyArg, hlt]

/-! ### 4.6 Call-Site 16-Byte Stack Alignment & Win64 SEH Frame Alignment -/

/-- The rounded outgoing call-site frame size is always 16-byte aligned and covers `outStackBytes`. -/
theorem callSiteFrameBytes_aligned16 (plan : CallPlan) :
    Aligned16 (callSiteFrameBytes plan) ∧ plan.outStackBytes ≤ callSiteFrameBytes plan :=
  ⟨alignUp16_mod plan.outStackBytes, alignUp16_ge plan.outStackBytes⟩

/-- On Win64/MSVC, the outgoing call frame is 16-byte aligned and at least 32 bytes (shadow space). -/
theorem win64_unwind_frame_aligned16 (linkage : LinkageKind) (isVariadic : Bool)
    (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall .win64Msvc linkage isVariadic retTy argTys
    Aligned16 (callSiteFrameBytes plan) ∧ 32 ≤ callSiteFrameBytes plan := by
  have hsh := win64_shadow_space_preserved linkage isVariadic retTy argTys
  have hal := callSiteFrameBytes_aligned16 (classifyCall .win64Msvc linkage isVariadic retTy argTys)
  exact ⟨hal.1, Nat.le_trans hsh.2.1 hal.2⟩

/-! ### 4.7 Disjointness of Assigned Physical Registers (No Collision with `sret` or Prior Args) -/

/-- A register slot lies strictly within the fresh index range `[lo, hi)` of `st`. -/
def RegInRange (target : TargetAbi) (stLo stHi : AbiState) : RegSlot → Prop
  | .gpr g =>
      match target with
      | .sysvAmd64 => ∃ i, stLo.nextInt ≤ i ∧ i < stHi.nextInt ∧ i < 6 ∧ g = sysvGpr i
      | .win64Msvc => ∃ s, stLo.nextSlot ≤ s ∧ s < stHi.nextSlot ∧ s < 4 ∧ g = win64Gpr s
      | .aapcs64 => False
  | .xmm x =>
      match target with
      | .sysvAmd64 => ∃ i, stLo.nextSse ≤ i ∧ i < stHi.nextSse ∧ i < 8 ∧ x = xmmByIdx i
      | .win64Msvc => ∃ s, stLo.nextSlot ≤ s ∧ s < stHi.nextSlot ∧ s < 4 ∧ x = xmmByIdx s
      | .aapcs64 => False

theorem regInRange_disjoint (target : TargetAbi) (st0 st1 st2 : AbiState) (r : RegSlot)
    (h1 : RegInRange target st0 st1 r) (h2 : RegInRange target st1 st2 r) : False := by
  cases r with
  | gpr g =>
    cases target with
    | sysvAmd64 =>
      rcases h1 with ⟨i, _, hi1, hi6, hgi⟩
      rcases h2 with ⟨j, hj1, _, hj6, hgj⟩
      have hij := sysvGpr_injective hi6 hj6 (hgi.symm.trans hgj)
      omega
    | win64Msvc =>
      rcases h1 with ⟨i, _, hi1, hi4, hgi⟩
      rcases h2 with ⟨j, hj1, _, hj4, hgj⟩
      have hij := win64Gpr_injective hi4 hj4 (hgi.symm.trans hgj)
      omega
    | aapcs64 => exact h1
  | xmm x =>
    cases target with
    | sysvAmd64 =>
      rcases h1 with ⟨i, _, hi1, hi8, hxi⟩
      rcases h2 with ⟨j, hj1, _, hj8, hxj⟩
      have hij := xmmByIdx_injective hi8 hj8 (hxi.symm.trans hxj)
      omega
    | win64Msvc =>
      rcases h1 with ⟨i, _, hi1, hi4, hxi⟩
      rcases h2 with ⟨j, hj1, _, hj4, hxj⟩
      have hij := xmmByIdx_injective (by omega) (by omega) (hxi.symm.trans hxj)
      omega
    | aapcs64 => exact h1

theorem regInRange_mono (target : TargetAbi) (stA stB stC stD : AbiState) (r : RegSlot)
    (hAB_i : stA.nextInt ≤ stB.nextInt) (hAB_s : stA.nextSse ≤ stB.nextSse)
    (hAB_l : stA.nextSlot ≤ stB.nextSlot)
    (hCD_i : stC.nextInt ≤ stD.nextInt) (hCD_s : stC.nextSse ≤ stD.nextSse)
    (hCD_l : stC.nextSlot ≤ stD.nextSlot)
    (h : RegInRange target stB stC r) : RegInRange target stA stD r := by
  cases r with
  | gpr g =>
    cases target with
    | sysvAmd64 =>
      rcases h with ⟨i, h1, h2, h3, h4⟩
      exact ⟨i, Nat.le_trans hAB_i h1, Nat.lt_of_lt_of_le h2 hCD_i, h3, h4⟩
    | win64Msvc =>
      rcases h with ⟨s, h1, h2, h3, h4⟩
      exact ⟨s, Nat.le_trans hAB_l h1, Nat.lt_of_lt_of_le h2 hCD_l, h3, h4⟩
    | aapcs64 => exact h
  | xmm x =>
    cases target with
    | sysvAmd64 =>
      rcases h with ⟨i, h1, h2, h3, h4⟩
      exact ⟨i, Nat.le_trans hAB_s h1, Nat.lt_of_lt_of_le h2 hCD_s, h3, h4⟩
    | win64Msvc =>
      rcases h with ⟨s, h1, h2, h3, h4⟩
      exact ⟨s, Nat.le_trans hAB_l h1, Nat.lt_of_lt_of_le h2 hCD_l, h3, h4⟩
    | aapcs64 => exact h

private theorem classifySysvTwoEightbytes_regs_nodup (eb0 eb1 : EightbyteClass)
    (st : AbiState) (sz : Nat) :
    let (a, st') := classifySysvTwoEightbytes eb0 eb1 st sz
    (argRegs a).Nodup ∧ ∀ r ∈ argRegs a, RegInRange .sysvAmd64 st st' r := by
  cases eb0 <;> cases eb1 <;> simp only [classifySysvTwoEightbytes] <;> split
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    simp [argRegs, RegInRange]
    try exact ⟨by
        intro heq
        have := xmmByIdx_injective (by omega) (by omega) heq
        omega,
      ⟨st.nextSse, Nat.le_refl _, by omega, by omega, rfl⟩,
      ⟨st.nextSse + 1, by omega, by omega, by omega, rfl⟩⟩
    try exact ⟨by
        intro heq
        have := sysvGpr_injective (by omega) (by omega) heq
        omega,
      ⟨st.nextInt, Nat.le_refl _, by omega, by omega, rfl⟩,
      ⟨st.nextInt + 1, by omega, by omega, by omega, rfl⟩⟩
    try exact ⟨⟨st.nextSse, Nat.le_refl _, by omega, by omega, rfl⟩,
      ⟨st.nextInt, Nat.le_refl _, by omega, by omega, rfl⟩⟩
    try exact ⟨⟨st.nextInt, Nat.le_refl _, by omega, by omega, rfl⟩,
      ⟨st.nextSse, Nat.le_refl _, by omega, by omega, rfl⟩⟩

private theorem classifyArg_aapcs_argRegs_empty (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (ty : TypeLayout) :
    argRegs (classifyArg .aapcs64 linkage isVariadic st ty).1 = [] := by
  have hcomp : ∀ s sz, argRegs (classifyAapcsComposite s sz).1 = [] := by
    intro s sz
    unfold classifyAapcsComposite
    by_cases h0 : (sz == 0) = true <;> simp only [h0, ↓reduceIte, Bool.false_eq_true]
    · rfl
    · by_cases hgt : sz > 16 <;> simp only [hgt, ↓reduceIte]
      · by_cases hlt : s.nextInt < 8 <;> simp [hlt, argRegs]
      · by_cases hle8 : sz ≤ 8 <;> simp only [hle8, ↓reduceIte]
        · by_cases hlt : s.nextInt < 8 <;> simp [hlt, argRegs]
        · by_cases hfit : s.nextInt + 2 ≤ 8 <;> simp [hfit, argRegs]
  cases ty with
  | voidTy => rfl
  | floatScalar sz =>
    unfold classifyArg
    dsimp only
    by_cases h0 : (sz == 0) = true <;> simp only [h0, ↓reduceIte, Bool.false_eq_true]
    · rfl
    · by_cases hlt : st.nextSse < 8 <;> simp [hlt, argRegs]
  | intScalar sz =>
    unfold classifyArg
    dsimp only
    by_cases h0 : (sz == 0) = true <;> simp only [h0, ↓reduceIte, Bool.false_eq_true]
    · rfl
    · by_cases hlt : st.nextInt < 8 <;> simp [hlt, argRegs]
  | sliceAgg =>
    unfold classifyArg
    dsimp only
    by_cases hfit : st.nextInt + 2 ≤ 8 <;> simp [hfit, argRegs]
  | hfaAgg esz cnt =>
    unfold classifyArg
    dsimp only
    by_cases h0 : (cnt == 0 || esz == 0) = true <;> simp only [h0, ↓reduceIte, Bool.false_eq_true]
    · rfl
    · by_cases hhfa : isHfa esz cnt = true <;> simp only [hhfa, ↓reduceIte, Bool.false_eq_true]
      · by_cases hfit : st.nextSse + cnt ≤ 8 <;> simp [hfit, argRegs]
      · exact hcomp st (esz * cnt)
  | arrayAgg sz _ =>
    cases linkage with
    | externC =>
      unfold classifyArg
      dsimp only
      by_cases hlt : st.nextInt < 8 <;> simp [hlt, argRegs]
    | internalStatic =>
      simpa [classifyArg] using hcomp st sz
  | structAgg sz _ _ _ =>
    simpa [classifyArg] using hcomp st sz

theorem classifyArg_regs_nodup_and_in_range (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (st : AbiState) (ty : TypeLayout) :
    let (a, st') := classifyArg target linkage isVariadic st ty
    (argRegs a).Nodup ∧ ∀ r ∈ argRegs a, RegInRange target st st' r := by
  cases target with
  | aapcs64 =>
    have h := classifyArg_aapcs_argRegs_empty linkage isVariadic st ty
    rcases hca : classifyArg .aapcs64 linkage isVariadic st ty with ⟨a, st'⟩
    rw [hca] at h
    dsimp only at h ⊢
    rw [h]
    exact ⟨List.nodup_nil, fun _ hm => nomatch hm⟩
  | win64Msvc =>
    cases ty with
    | voidTy => simp [classifyArg, argRegs]
    | floatScalar _ =>
      by_cases hlt : st.nextSlot < 4
      · cases isVariadic <;> simp [classifyArg, hlt, argRegs, RegInRange]
        · exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · exact ⟨⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩,
            ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩⟩
      · simp [classifyArg, hlt, argRegs]
    | hfaAgg esz cnt =>
      by_cases h0 : (cnt == 0 || esz == 0) = true
      · simp [classifyArg, h0, argRegs]
      · by_cases hbv : win64AggByValueSize (esz * cnt) = true
        · by_cases hlt : st.nextSlot < 4
          · simp [classifyArg, h0, hbv, hlt, argRegs, RegInRange]
            exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
          · simp [classifyArg, h0, hbv, hlt, argRegs]
        · by_cases hlt : st.nextSlot < 4
          · simp [classifyArg, h0, hbv, hlt, argRegs, RegInRange]
            exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
          · simp [classifyArg, h0, hbv, hlt, argRegs]
    | structAgg sz align eb0 eb1 =>
      by_cases hbv : win64AggByValueSize sz = true
      · by_cases hlt : st.nextSlot < 4
        · simp [classifyArg, hbv, hlt, argRegs, RegInRange]
          exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · simp [classifyArg, hbv, hlt, argRegs]
      · by_cases hlt : st.nextSlot < 4
        · simp [classifyArg, hbv, hlt, argRegs, RegInRange]
          exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · simp [classifyArg, hbv, hlt, argRegs]
    | arrayAgg sz _ =>
      cases linkage with
      | externC =>
        by_cases hlt : st.nextSlot < 4
        · simp [classifyArg, hlt, argRegs, RegInRange]
          exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · simp [classifyArg, hlt, argRegs]
      | internalStatic =>
        by_cases h0 : sz == 0
        · simp [classifyArg, h0, argRegs]
        · by_cases hlt : st.nextSlot < 4
          · simp [classifyArg, h0, hlt, argRegs, RegInRange]
            exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
          · simp [classifyArg, h0, hlt, argRegs]
    | sliceAgg =>
      by_cases hlt : st.nextSlot < 4
      · simp [classifyArg, hlt, argRegs, RegInRange]
        exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
      · simp [classifyArg, hlt, argRegs]
    | intScalar sz =>
      by_cases h0 : sz == 0
      · simp [classifyArg, h0, argRegs]
      · by_cases hlt : st.nextSlot < 4
        · simp [classifyArg, h0, hlt, argRegs, RegInRange]
          exact ⟨st.nextSlot, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · simp [classifyArg, h0, hlt, argRegs]
  | sysvAmd64 =>
    cases ty with
    | voidTy => simp [classifyArg, argRegs]
    | floatScalar sz =>
      by_cases h0 : sz == 0
      · simp [classifyArg, h0, argRegs]
      · by_cases hlt : st.nextSse < 8
        · simp [classifyArg, h0, hlt, argRegs, RegInRange]
          exact ⟨st.nextSse, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · simp [classifyArg, h0, hlt, argRegs]
    | hfaAgg esz cnt =>
      by_cases h0 : (cnt == 0 || esz == 0) = true
      · simp [classifyArg, h0, argRegs]
      · by_cases hgt : esz * cnt > 16
        · cases linkage with
          | externC => simp [classifyArg, h0, hgt, argRegs]
          | internalStatic =>
            by_cases hlt : st.nextInt < 6
            · simp [classifyArg, h0, hgt, hlt, argRegs, RegInRange]
              exact ⟨st.nextInt, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
            · simp [classifyArg, h0, hgt, hlt, argRegs]
        · by_cases hle8 : esz * cnt ≤ 8
          · by_cases hlt : st.nextSse < 8
            · simp [classifyArg, h0, hgt, hle8, hlt, argRegs, RegInRange]
              exact ⟨st.nextSse, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
            · simp [classifyArg, h0, hgt, hle8, hlt, argRegs]
          · simp only [classifyArg, h0, hgt, hle8, ↓reduceIte, Bool.false_eq_true]
            exact classifySysvTwoEightbytes_regs_nodup .sse .sse st (esz * cnt)
    | structAgg sz align eb0 eb1 =>
      by_cases h0 : sz == 0
      · simp [classifyArg, h0, argRegs]
      · by_cases hmem : (decide (sz > 16) || eb0 == .memory || (decide (sz > 8) && eb1 == .memory)) = true
        · cases linkage with
          | externC => simp [classifyArg, h0, hmem, argRegs]
          | internalStatic =>
            by_cases hlt : st.nextInt < 6
            · simp [classifyArg, h0, hmem, hlt, argRegs, RegInRange]
              exact ⟨st.nextInt, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
            · simp [classifyArg, h0, hmem, hlt, argRegs]
        · by_cases hle8 : sz ≤ 8
          · by_cases he0 : eb0 == .sse
            · by_cases hlt : st.nextSse < 8
              · simp [classifyArg, h0, hmem, hle8, he0, hlt, argRegs, RegInRange]
                exact ⟨st.nextSse, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
              · simp [classifyArg, h0, hmem, hle8, he0, hlt, argRegs]
            · by_cases hlt : st.nextInt < 6
              · simp [classifyArg, h0, hmem, hle8, he0, hlt, argRegs, RegInRange]
                exact ⟨st.nextInt, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
              · simp [classifyArg, h0, hmem, hle8, he0, hlt, argRegs]
          · simp only [classifyArg, h0, hmem, hle8, ↓reduceIte, Bool.false_eq_true]
            exact classifySysvTwoEightbytes_regs_nodup eb0 eb1 st sz
    | arrayAgg sz align =>
      cases linkage with
      | externC =>
        by_cases hlt : st.nextInt < 6
        · simp [classifyArg, hlt, argRegs, RegInRange]
          exact ⟨st.nextInt, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · simp [classifyArg, hlt, argRegs]
      | internalStatic =>
        by_cases h0 : sz == 0
        · simp [classifyArg, h0, argRegs]
        · by_cases hgt : sz > 16
          · by_cases hlt : st.nextInt < 6
            · simp [classifyArg, h0, hgt, hlt, argRegs, RegInRange]
              exact ⟨st.nextInt, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
            · simp [classifyArg, h0, hgt, hlt, argRegs]
          · by_cases hle8 : sz ≤ 8
            · by_cases hlt : st.nextInt < 6
              · simp [classifyArg, h0, hgt, hle8, hlt, argRegs, RegInRange]
                exact ⟨st.nextInt, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
              · simp [classifyArg, h0, hgt, hle8, hlt, argRegs]
            · by_cases hfit : st.nextInt + 2 ≤ 6
              · simp [classifyArg, h0, hgt, hle8, hfit, argRegs, RegInRange]
                exact ⟨by
                    intro heq
                    have := sysvGpr_injective (by omega) (by omega) heq
                    omega,
                  ⟨st.nextInt, Nat.le_refl _, by omega, by omega, rfl⟩,
                  ⟨st.nextInt + 1, by omega, by omega, by omega, rfl⟩⟩
              · simp [classifyArg, h0, hgt, hle8, hfit, argRegs]
    | sliceAgg =>
      by_cases hfit : st.nextInt + 2 ≤ 6
      · simp [classifyArg, hfit, argRegs, RegInRange]
        exact ⟨by
            intro heq
            have := sysvGpr_injective (by omega) (by omega) heq
            omega,
          ⟨st.nextInt, Nat.le_refl _, by omega, by omega, rfl⟩,
          ⟨st.nextInt + 1, by omega, by omega, by omega, rfl⟩⟩
      · simp [classifyArg, hfit, argRegs]
    | intScalar sz =>
      by_cases h0 : sz == 0
      · simp [classifyArg, h0, argRegs]
      · by_cases hlt : st.nextInt < 6
        · simp [classifyArg, h0, hlt, argRegs, RegInRange]
          exact ⟨st.nextInt, Nat.le_refl _, Nat.lt_succ_self _, hlt, rfl⟩
        · simp [classifyArg, h0, hlt, argRegs]

theorem classifyArgs_regs_nodup_and_in_range (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (st : AbiState) (tys : List TypeLayout) (hinv : StateInv target st) :
    let (args, stEnd) := classifyArgs target linkage isVariadic st tys
    st.nextInt ≤ stEnd.nextInt ∧
    st.nextSse ≤ stEnd.nextSse ∧
    st.nextSlot ≤ stEnd.nextSlot ∧
    (args.flatMap argRegs).Nodup ∧
    (∀ r ∈ args.flatMap argRegs, RegInRange target st stEnd r) := by
  induction tys generalizing st with
  | nil =>
    simp [classifyArgs]
  | cons ty rest ih =>
    simp only [classifyArgs]
    have hstep := classifyArg_step_inv target linkage isVariadic st ty hinv
    have hreg := classifyArg_regs_nodup_and_in_range target linkage isVariadic st ty
    rcases hca : classifyArg target linkage isVariadic st ty with ⟨a, st1⟩
    rw [hca] at hstep hreg
    rcases hstep with ⟨hinv1, hi1, hs1, hl1, _, _⟩
    rcases hreg with ⟨hnodupA, hinA⟩
    have hrest := ih st1 hinv1
    rcases hcr : classifyArgs target linkage isVariadic st1 rest with ⟨as, stEnd⟩
    rw [hcr] at hrest
    rcases hrest with ⟨hi2, hs2, hl2, hnodupAs, hinAs⟩
    refine ⟨Nat.le_trans hi1 hi2, Nat.le_trans hs1 hs2, Nat.le_trans hl1 hl2, ?_, ?_⟩
    · simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hnodupA, hnodupAs, ?_⟩
      intro r1 hrA r2 hrAs heq
      subst heq
      exact regInRange_disjoint target st st1 stEnd r1 (hinA r1 hrA) (hinAs r1 hrAs)
    · intro r hr
      simp only [List.flatMap_cons, List.mem_append] at hr
      rcases hr with hrA | hrAs
      · exact regInRange_mono target st st st1 stEnd r
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hi2 hs2 hl2 (hinA r hrA)
      · exact regInRange_mono target st st1 stEnd stEnd r
          hi1 hs1 hl1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (hinAs r hrAs)

/-- **Global register collision-freedom**: Across any `CallPlan`, the list of all assigned
physical registers (`retSretRegs plan.ret ++ plan.args.flatMap argRegs`) is duplicate-free.
In particular, no explicit parameter ever collides with the hidden `sret` pointer or with
another parameter's register. -/
private theorem classifyReturn_sret_reg (target : TargetAbi) (retTy : TypeLayout) (g : GprReg)
    (h : classifyReturn target retTy = .retSret g) :
    (target = .sysvAmd64 → g = .rdi) ∧
    (target = .win64Msvc → g = .rcx) ∧
    target ≠ .aapcs64 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ht; subst ht
    cases retTy with
    | voidTy | intScalar _ | floatScalar _ | sliceAgg => simp [classifyReturn] at h
    | hfaAgg esz cnt =>
      simp only [classifyReturn] at h
      by_cases h0 : (cnt == 0 || esz == 0) = true
      · simp [h0] at h
      · by_cases h1 : esz * cnt > 16
        · simp [h0, h1] at h; exact h.symm
        · by_cases h2 : esz * cnt ≤ 8 <;> simp [h0, h1, h2] at h
    | arrayAgg sz _ =>
      simp only [classifyReturn] at h
      by_cases h1 : sz > 16
      · simp [h1] at h; exact h.symm
      · by_cases h2 : sz ≤ 8 <;> simp [h1, h2] at h
    | structAgg sz _ eb0 eb1 =>
      simp only [classifyReturn] at h
      by_cases h1 : (decide (sz > 16) || eb0 == .memory || (decide (sz > 8) && eb1 == .memory)) = true
      · simp [h1] at h; exact h.symm
      · by_cases h2 : sz ≤ 8
        · simp [h1, h2] at h
        · cases eb0 <;> cases eb1 <;> simp [h1, h2] at h
  · intro ht; subst ht
    cases retTy with
    | voidTy | intScalar _ | floatScalar _ => simp [classifyReturn] at h
    | sliceAgg => simp [classifyReturn] at h; exact h.symm
    | hfaAgg esz cnt =>
      simp only [classifyReturn] at h
      by_cases h0 : (cnt == 0 || esz == 0) = true
      · simp [h0] at h
      · by_cases hb : win64AggByValueSize (esz * cnt) = true <;> simp [h0, hb] at h
        exact h.symm
    | arrayAgg sz _ =>
      simp only [classifyReturn] at h
      by_cases hb : win64AggByValueSize sz = true <;> simp [hb] at h
      exact h.symm
    | structAgg sz _ _ _ =>
      simp only [classifyReturn] at h
      by_cases hb : win64AggByValueSize sz = true <;> simp [hb] at h
      exact h.symm
  · intro ht; subst ht
    cases retTy with
    | voidTy | sliceAgg => simp [classifyReturn] at h
    | intScalar sz | floatScalar sz =>
      simp only [classifyReturn] at h; split at h <;> cases h
    | hfaAgg esz cnt =>
      simp only [classifyReturn] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h <;> cases h
    | arrayAgg sz _ | structAgg sz _ _ _ =>
      simp only [classifyReturn] at h
      split at h; · cases h
      split at h; · cases h
      split at h <;> cases h

theorem classifyCall_regs_nodup (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall target linkage isVariadic retTy argTys
    (retSretRegs plan.ret ++ plan.args.flatMap argRegs).Nodup := by
  have h0 := initState_inv target (classifyReturn target retTy)
  have hrest := classifyArgs_regs_nodup_and_in_range target linkage isVariadic
    (initState target (classifyReturn target retTy)) argTys h0
  rcases hcr : classifyArgs target linkage isVariadic
      (initState target (classifyReturn target retTy)) argTys with ⟨args, stEnd⟩
  rw [hcr] at hrest
  rcases hrest with ⟨_, _, _, hnodupArgs, hinArgs⟩
  dsimp only [classifyCall]
  rw [hcr]
  rw [List.nodup_append]
  refine ⟨?_, hnodupArgs, ?_⟩
  · cases classifyReturn target retTy <;> simp [retSretRegs]
  · intro r1 hrSret r2 hrArgs heq
    subst heq
    have hrange := hinArgs r1 hrArgs
    cases hret : classifyReturn target retTy with
    | retVoid | retInReg _ | retInTwoRegs _ _ | retAapcsReg _ | retAapcsRegs _ | retAapcsSret _ =>
      simp [hret, retSretRegs] at hrSret
    | retSret g =>
      simp only [hret, retSretRegs, List.mem_singleton] at hrSret
      subst hrSret
      have hst0 : (initState target (.retSret g)).nextInt = 1 ∧
          (initState target (.retSret g)).nextSlot = 1 :=
        sret_reserves_first_slot target g
      have hg := classifyReturn_sret_reg target retTy g hret
      rw [hret] at hrange
      cases target with
      | sysvAmd64 =>
        have hgrdi := hg.1 rfl
        rcases hrange with ⟨i, hi1, _, hi6, hgi⟩
        have h0i : sysvGpr 0 = sysvGpr i := by rw [← hgi, hgrdi]; rfl
        have := sysvGpr_injective (by decide) hi6 h0i
        omega
      | win64Msvc =>
        have hgrcx := hg.2.1 rfl
        rcases hrange with ⟨s, hs1, _, hs4, hgs⟩
        have h0s : win64Gpr 0 = win64Gpr s := by rw [← hgs, hgrcx]; rfl
        have := win64Gpr_injective (by decide) hs4 h0s
        omega
      | aapcs64 => exact hg.2.2 rfl

/-! ## 5. Concrete ABI 1.0 Anchor Witnesses (Aligned with `tests/test_abi_three_way_layout.py`) -/

/-- `PairVal { a: i64, b: i64 }` (16B, two integer eightbytes). -/
def tyPairVal : TypeLayout := .structAgg 16 8 .integer .integer

/-- `WideTriple { x: i64, y: i64, z: i64 }` (24B, `MEMORY` class on SysV, >8B on Win64). -/
def tyWideTriple : TypeLayout := .structAgg 24 8 .memory .memory

/-- `FmxClosure { fn, env }` (16B, two integer eightbytes). -/
def tyFmxClosure : TypeLayout := .structAgg 16 8 .integer .integer

/-- `BitSet[FlagDword, u32]` (4B backing integer). -/
def tyBitSetU32 : TypeLayout := .intScalar 4

/-- `c_sum24(w: WideTriple) -> i64` on SysV `extern "C"`: passes `WideTriple` by value on stack
at offset 0 (`MEMORY` class, 24 bytes), catching the `fermix#629` native-backend bug. -/
theorem witness_sysv_externC_c_sum24 :
    (classifyCall .sysvAmd64 .externC false (.intScalar 8) [tyWideTriple]).args =
      [.byValStack 0 24] := by
  decide

/-- `c_sum24` as an internal static Fermix function on SysV: passes `WideTriple` by hidden pointer
in `RDI` (Route A `const T * FMX_RESTRICT`). -/
theorem witness_sysv_internal_c_sum24 :
    (classifyCall .sysvAmd64 .internalStatic false (.intScalar 8) [tyWideTriple]).args =
      [.byPtrInReg .rdi] := by
  decide

/-- `c_mk24(a: i64, b: i64, c: i64) -> WideTriple` on SysV `extern "C"`: returns via `sret` in
`RDI` and shifts the 3 integer args to `RSI`, `RDX`, `RCX`. -/
theorem witness_sysv_c_mk24_sret_shift :
    let plan := classifyCall .sysvAmd64 .externC false tyWideTriple
      [.intScalar 8, .intScalar 8, .intScalar 8]
    plan.ret = .retSret .rdi ∧
    plan.args = [.inReg (.gpr .rsi), .inReg (.gpr .rdx), .inReg (.gpr .rcx)] := by
  decide

/-- `PairVal` (16B) on SysV vs Win64: SysV uses 2 GPRs (`RDI`/`RSI`, return `RAX`/`RDX`);
Win64 uses hidden pointer (`RDX` after `RCX` `sret`) and `sret` (`RCX`). -/
theorem witness_pairVal_sysv_vs_win64 :
    let sysv := classifyCall .sysvAmd64 .externC false tyPairVal [tyPairVal]
    let win64 := classifyCall .win64Msvc .externC false tyPairVal [tyPairVal]
    sysv.ret = .retInTwoRegs (.gpr .rax) (.gpr .rdx) ∧
    sysv.args = [.inTwoRegs (.gpr .rdi) (.gpr .rsi)] ∧
    win64.ret = .retSret .rcx ∧
    win64.args = [.byPtrInReg .rdx] := by
  decide

/-- Variadic `printf("%g\n", f64)`: SysV passes `RDI`, `XMM0` with `AL = 1`; Win64 passes `RCX`
and mirrors `XMM1` into `RDX` with 32B shadow space. -/
theorem witness_variadic_printf_f64 :
    let sysv := classifyCall .sysvAmd64 .externC true (.intScalar 4) [.intScalar 8, .floatScalar 8]
    let win64 := classifyCall .win64Msvc .externC true (.intScalar 4) [.intScalar 8, .floatScalar 8]
    sysv.sysvAlSseCount = some 1 ∧
    sysv.args = [.inReg (.gpr .rdi), .inReg (.xmm .xmm0)] ∧
    win64.shadowSpaceBytes = 32 ∧
    win64.args = [.inReg (.gpr .rcx), .inRegAndMirrorGpr .xmm1 .rdx] := by
  decide

/-- `BitSet[FlagDword, u32]` passes and returns by value in GPR0 (`RDI`/`RAX` on SysV,
`RCX`/`RAX` on Win64). -/
theorem witness_bitset_u32 :
    (classifyCall .sysvAmd64 .externC false tyBitSetU32 [tyBitSetU32]).args = [.inReg (.gpr .rdi)] ∧
    (classifyCall .win64Msvc .externC false tyBitSetU32 [tyBitSetU32]).args = [.inReg (.gpr .rcx)] := by
  decide

/-! ## 6. Tagged Union / Payload Enum ABI Layout & SysV/Win64 Classification -/

/-! ### 6.1 Optional Eightbyte Class Algebra (`none` = `NO_CLASS`) -/

/-- SysV eightbyte class merge where `none` represents `NO_CLASS` (identity element). -/
def mergeOptClass (a b : Option EightbyteClass) : Option EightbyteClass :=
  match a, b with
  | none, b => b
  | a, none => a
  | some c1, some c2 => some (mergeClass c1 c2)

theorem mergeOptClass_comm (a b : Option EightbyteClass) :
    mergeOptClass a b = mergeOptClass b a := by
  cases a with
  | none => cases b <;> rfl
  | some c1 =>
    cases b with
    | none => rfl
    | some c2 => simp [mergeOptClass, mergeClass_comm]

theorem mergeOptClass_assoc (a b c : Option EightbyteClass) :
    mergeOptClass (mergeOptClass a b) c = mergeOptClass a (mergeOptClass b c) := by
  cases a <;> cases b <;> cases c <;> simp [mergeOptClass, mergeClass_assoc]

theorem mergeOptClass_none_left (a : Option EightbyteClass) :
    mergeOptClass none a = a := rfl

theorem mergeOptClass_none_right (a : Option EightbyteClass) :
    mergeOptClass a none = a := by
  cases a <;> rfl

/-! ### 6.3 Payload Enum Layout Specifications -/

/-- A single payload field inside an enum variant, with arbitrary size, alignment,
and per-eightbyte SysV classification (`ebClasses`). `none` denotes `NO_CLASS`. -/
structure FieldSpec where
  name : String
  size : Nat
  align : Nat
  /-- Per-eightbyte classification relative to the start of the field (offset 0 within the field).
  Supports arbitrary nested structs, arrays, floats, integers, or `none` (`NO_CLASS`). -/
  ebClasses : List (Option EightbyteClass)
  deriving DecidableEq, Repr, BEq

/-- A single variant of a tagged union / payload enum. -/
structure VariantLayout where
  name : String
  tagValue : Nat
  fields : List FieldSpec
  deriving DecidableEq, Repr, BEq

/-- Specification of a tagged union / payload enum (`enum E { V0(T0...), V1(T1...), ... }`). -/
structure PayloadEnumSpec where
  name : String
  tagSize : Nat
  tagAlign : Nat
  variants : List VariantLayout
  deriving DecidableEq, Repr, BEq

/-- Computed ABI layout for a `PayloadEnumSpec`. -/
structure ComputedPayloadEnumLayout where
  tagSize : Nat
  tagAlign : Nat
  maxPayloadSize : Nat
  maxPayloadAlign : Nat
  payloadOffset : Nat
  totalAlign : Nat
  totalSize : Nat
  deriving DecidableEq, Repr, BEq

/-- Maximum alignment across a field list (at least `1`). -/
def fieldListAlign (fields : List FieldSpec) : Nat :=
  fields.foldr (fun f acc => max f.align acc) 1

/-- C-layout byte offset loop for a field list starting at `offset`. -/
def fieldListRawSize : Nat → List FieldSpec → Nat
  | offset, [] => offset
  | offset, f :: rest =>
      let fOff := alignUp offset f.align
      fieldListRawSize (fOff + f.size) rest

/-- Total C-layout size of a field list, tail-padded to `fieldListAlign`. -/
def fieldListSize (fields : List FieldSpec) : Nat :=
  alignUp (fieldListRawSize 0 fields) (fieldListAlign fields)

/-- Payload byte size of a single enum variant. -/
def variantPayloadSize (v : VariantLayout) : Nat :=
  fieldListSize v.fields

/-- Payload alignment requirement of a single enum variant. -/
def variantPayloadAlign (v : VariantLayout) : Nat :=
  fieldListAlign v.fields

/-- Compute the tagged union / payload enum layout across all variants. -/
def computePayloadEnumLayout (spec : PayloadEnumSpec) : ComputedPayloadEnumLayout :=
  let maxPayloadSize := spec.variants.foldr (fun v acc => max (variantPayloadSize v) acc) 0
  let maxPayloadAlign := spec.variants.foldr (fun v acc => max (variantPayloadAlign v) acc) 1
  let payloadOffset := alignUp spec.tagSize maxPayloadAlign
  let totalAlign := max spec.tagAlign maxPayloadAlign
  let totalSize := alignUp (payloadOffset + maxPayloadSize) totalAlign
  { tagSize := spec.tagSize
    tagAlign := spec.tagAlign
    maxPayloadSize := maxPayloadSize
    maxPayloadAlign := maxPayloadAlign
    payloadOffset := payloadOffset
    totalAlign := totalAlign
    totalSize := totalSize }

/-! ### 6.4 SysV Eightbyte Classification & Projection to `TypeLayout` -/

/-- Inner loop accumulating a field's per-eightbyte classes overlapping target eightbyte `ebIdx`. -/
def fieldEightbyteContribGo (fOff fEnd ebStart ebEnd : Nat) :
    Nat → Option EightbyteClass → List (Option EightbyteClass) → Option EightbyteClass
  | _, acc, [] => acc
  | i, acc, c :: rest =>
      let cStart := fOff + i * 8
      let cEnd := cStart + 8
      let effEnd := min cEnd fEnd
      let acc' := if cStart < ebEnd && ebStart < effEnd then mergeOptClass acc c else acc
      fieldEightbyteContribGo fOff fEnd ebStart ebEnd (i + 1) acc' rest

/-- Merge the eightbyte classes contributed by a single field placed at byte offset `fOff`
into target eightbyte `ebIdx` (covering bytes `[ebIdx * 8, (ebIdx + 1) * 8)`). -/
def fieldEightbyteContrib (f : FieldSpec) (fOff ebIdx : Nat) : Option EightbyteClass :=
  let ebStart := ebIdx * 8
  let ebEnd := ebStart + 8
  fieldEightbyteContribGo fOff (fOff + f.size) ebStart ebEnd 0 none f.ebClasses

/-- Inner loop walking a field list with C-aligned offsets and merging eightbyte `ebIdx`. -/
def fieldsEightbyteClassGo (ebIdx : Nat) :
    Nat → Option EightbyteClass → List FieldSpec → Option EightbyteClass
  | _, acc, [] => acc
  | offset, acc, f :: rest =>
      let fOff := alignUp offset f.align
      let acc' := mergeOptClass acc (fieldEightbyteContrib f fOff ebIdx)
      fieldsEightbyteClassGo ebIdx (fOff + f.size) acc' rest

/-- Compute the merged eightbyte class of a variant's field list at target eightbyte `ebIdx`,
starting at `startOffset` (typically `payloadOffset`). -/
def fieldsEightbyteClass (startOffset : Nat) (fields : List FieldSpec) (ebIdx : Nat) :
    Option EightbyteClass :=
  fieldsEightbyteClassGo ebIdx startOffset none fields

/-- Merge the tag eightbyte (`.integer` across `[0, tagSize)`) with every variant's eightbyte
contribution at `payloadOffset` for target eightbyte `ebIdx`. -/
def payloadEnumMergedEb (spec : PayloadEnumSpec) (layout : ComputedPayloadEnumLayout)
    (ebIdx : Nat) : Option EightbyteClass :=
  let ebStart := ebIdx * 8
  let ebEnd := ebStart + 8
  let tagClass : Option EightbyteClass :=
    if 0 < ebEnd && ebStart < spec.tagSize then some .integer else none
  spec.variants.foldr
    (fun v acc => mergeOptClass (fieldsEightbyteClass layout.payloadOffset v.fields ebIdx) acc)
    tagClass

/-- Classify a `PayloadEnumSpec`'s `(eb0, eb1)` pair for SysV AMD64.
When `totalSize > 16`, returns `(.memory, .memory)`. Otherwise merges the tag eightbyte
(`.integer` at `0..tagSize`) with every variant's eightbyte classes at `payloadOffset`. -/
def classifyPayloadEnumEightbytes (spec : PayloadEnumSpec) : EightbyteClass × EightbyteClass :=
  let layout := computePayloadEnumLayout spec
  if layout.totalSize > 16 then
    (.memory, .memory)
  else
    let eb0 := (payloadEnumMergedEb spec layout 0).getD .integer
    let eb1 := (payloadEnumMergedEb spec layout 1).getD .integer
    (eb0, eb1)

/-- Project a `PayloadEnumSpec` into `TypeLayout.structAgg` so `classifyReturn` and
`classifyCall` apply directly on both SysV AMD64 and Win64. -/
def payloadEnumToTypeLayout (spec : PayloadEnumSpec) : TypeLayout :=
  let layout := computePayloadEnumLayout spec
  let (eb0, eb1) := classifyPayloadEnumEightbytes spec
  .structAgg layout.totalSize layout.totalAlign eb0 eb1

/-! ### 6.5 Payload Enum Soundness Theorems -/

private theorem foldr_max_ge {α : Type} (f : α → Nat) (init : Nat) (xs : List α)
    (x : α) (hx : x ∈ xs) :
    f x ≤ xs.foldr (fun a acc => max (f a) acc) init := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldr_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- **Tag-payload disjointness**: The aligned payload always begins at or after `tagSize`. -/
theorem payloadEnum_payload_disjoint_from_tag (spec : PayloadEnumSpec) :
    spec.tagSize ≤ (computePayloadEnumLayout spec).payloadOffset :=
  alignUp_ge spec.tagSize _

/-- **Variant containment**: Every variant's payload fits completely inside `[payloadOffset, totalSize]`. -/
theorem payloadEnum_variant_fits_total_size (spec : PayloadEnumSpec)
    (v : VariantLayout) (hv : v ∈ spec.variants) :
    (computePayloadEnumLayout spec).payloadOffset + variantPayloadSize v ≤
      (computePayloadEnumLayout spec).totalSize := by
  unfold computePayloadEnumLayout
  dsimp only
  have hmax : variantPayloadSize v ≤
      spec.variants.foldr (fun v acc => max (variantPayloadSize v) acc) 0 :=
    foldr_max_ge variantPayloadSize 0 spec.variants v hv
  exact Nat.le_trans (Nat.add_le_add_left hmax _) (alignUp_ge _ _)

/-- **Total size alignment**: When `totalAlign > 0`, `totalSize` is an exact multiple of `totalAlign`. -/
theorem payloadEnum_total_size_aligned (spec : PayloadEnumSpec)
    (hpos : 0 < (computePayloadEnumLayout spec).totalAlign) :
    (computePayloadEnumLayout spec).totalSize % (computePayloadEnumLayout spec).totalAlign = 0 :=
  alignUp_mod _ _ hpos

private theorem foldr_merge_tag_integer_ne_sse (pOff : Nat) (vs : List VariantLayout) :
    vs.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 0) acc)
      (some .integer) ≠ some .sse := by
  induction vs with
  | nil => intro h; cases h
  | cons v rest ih =>
    simp only [List.foldr_cons]
    cases hacc : rest.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 0) acc)
        (some .integer) with
    | none =>
      have : (some .integer : Option EightbyteClass) ≠ some .sse := by decide
      cases rest with
      | nil => simp at hacc
      | cons w ws =>
        exfalso
        clear ih
        have hstep : ∀ (xs : List VariantLayout),
            xs.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 0) acc)
              (some .integer) ≠ none := by
          intro xs
          induction xs with
          | nil => intro h; cases h
          | cons a as iha =>
            simp only [List.foldr_cons]
            cases fieldsEightbyteClass pOff a.fields 0 <;>
            cases htail : as.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 0) acc)
              (some .integer) <;> simp [mergeOptClass]
            exact iha htail
        exact hstep (w :: ws) hacc
    | some c =>
      rw [hacc] at ih
      cases hv : fieldsEightbyteClass pOff v.fields 0 with
      | none => simpa [mergeOptClass] using ih
      | some cv =>
        cases cv <;> cases c <;> simp [mergeOptClass, mergeClass] at ih ⊢

private theorem foldr_merge_tag_integer_eq_integer (pOff : Nat) (vs : List VariantLayout)
    (hnomem : ∀ v ∈ vs, fieldsEightbyteClass pOff v.fields 0 ≠ some .memory) :
    vs.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 0) acc)
      (some .integer) = some .integer := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    have hv_nomem : fieldsEightbyteClass pOff v.fields 0 ≠ some .memory :=
      hnomem v (List.mem_cons_self ..)
    have hrest : rest.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 0) acc)
        (some .integer) = some .integer :=
      ih (fun w hw => hnomem w (List.mem_cons_of_mem v hw))
    simp only [List.foldr_cons, hrest]
    cases hv : fieldsEightbyteClass pOff v.fields 0 with
    | none => rfl
    | some c =>
      cases c with
      | integer => rfl
      | sse => rfl
      | memory => exact False.elim (hv_nomem hv)

/-- For any `size ≤ 16` payload enum with `tagSize > 0`, eightbyte 0 is NEVER `.sse`. -/
theorem payloadEnum_sysv_tag_eightbyte_never_sse (spec : PayloadEnumSpec)
    (hsz : (computePayloadEnumLayout spec).totalSize ≤ 16)
    (htag : 0 < spec.tagSize) :
    (classifyPayloadEnumEightbytes spec).1 ≠ .sse := by
  unfold classifyPayloadEnumEightbytes
  have hnotgt : ¬ (computePayloadEnumLayout spec).totalSize > 16 := by omega
  simp only [hnotgt, ↓reduceIte]
  unfold payloadEnumMergedEb
  have hcond : (0 < 0 * 8 + 8 && 0 * 8 < spec.tagSize) = true := by
    simp [htag]
  simp only [hcond, ↓reduceIte]
  have hne := foldr_merge_tag_integer_ne_sse (computePayloadEnumLayout spec).payloadOffset spec.variants
  cases hres : spec.variants.foldr
      (fun v acc => mergeOptClass (fieldsEightbyteClass (computePayloadEnumLayout spec).payloadOffset v.fields 0) acc)
      (some .integer) with
  | none => decide
  | some c =>
    rw [hres] at hne
    cases c with
    | integer => decide
    | memory => decide
    | sse => exact False.elim (hne rfl)

/-- **SysV tag eightbyte law**: If `totalSize ≤ 16`, `tagSize > 0`, and no variant contributes
`.memory` to eightbyte 0, then eightbyte 0 is always `.integer`. -/
theorem payloadEnum_sysv_tag_eightbyte_integer (spec : PayloadEnumSpec)
    (hsz : (computePayloadEnumLayout spec).totalSize ≤ 16)
    (htag : 0 < spec.tagSize)
    (hnomem : ∀ v ∈ spec.variants,
      fieldsEightbyteClass (computePayloadEnumLayout spec).payloadOffset v.fields 0 ≠ some .memory) :
    (classifyPayloadEnumEightbytes spec).1 = .integer := by
  unfold classifyPayloadEnumEightbytes
  have hnotgt : ¬ (computePayloadEnumLayout spec).totalSize > 16 := by omega
  simp only [hnotgt, ↓reduceIte]
  unfold payloadEnumMergedEb
  have hcond : (0 < 0 * 8 + 8 && 0 * 8 < spec.tagSize) = true := by
    simp [htag]
  simp only [hcond, ↓reduceIte]
  rw [foldr_merge_tag_integer_eq_integer _ _ hnomem]
  rfl

private theorem foldr_merge_sse_or_none (pOff : Nat) (vs : List VariantLayout)
    (hall : ∀ v ∈ vs,
      fieldsEightbyteClass pOff v.fields 1 = some .sse ∨
      fieldsEightbyteClass pOff v.fields 1 = none) :
    vs.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 1) acc) none = some .sse ∨
    vs.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 1) acc) none = none := by
  induction vs with
  | nil => right; rfl
  | cons v rest ih =>
    have hv := hall v (List.mem_cons_self ..)
    have hr := ih (fun w hw => hall w (List.mem_cons_of_mem v hw))
    simp only [List.foldr_cons]
    rcases hv with hvs | hvn <;> rcases hr with hrs | hrn
    · left; rw [hvs, hrs]; rfl
    · left; rw [hvs, hrn]; rfl
    · left; rw [hvn, hrs]; rfl
    · right; rw [hvn, hrn]; rfl

private theorem foldr_merge_sse_when_exists (pOff : Nat) (vs : List VariantLayout)
    (hall : ∀ v ∈ vs,
      fieldsEightbyteClass pOff v.fields 1 = some .sse ∨
      fieldsEightbyteClass pOff v.fields 1 = none)
    (hsome : ∃ v ∈ vs, fieldsEightbyteClass pOff v.fields 1 = some .sse) :
    vs.foldr (fun v acc => mergeOptClass (fieldsEightbyteClass pOff v.fields 1) acc) none = some .sse := by
  induction vs with
  | nil =>
    rcases hsome with ⟨_, hmem, _⟩
    cases hmem
  | cons v rest ih =>
    have hall_rest : ∀ w ∈ rest,
        fieldsEightbyteClass pOff w.fields 1 = some .sse ∨
        fieldsEightbyteClass pOff w.fields 1 = none :=
      fun w hw => hall w (List.mem_cons_of_mem v hw)
    rcases hsome with ⟨w, hw_mem, hw_sse⟩
    simp only [List.mem_cons] at hw_mem
    simp only [List.foldr_cons]
    rcases hw_mem with rfl | hmem_rest
    · rcases foldr_merge_sse_or_none pOff rest hall_rest with hrs | hrn
      · rw [hw_sse, hrs]; rfl
      · rw [hw_sse, hrn]; rfl
    · have hrest_sse := ih hall_rest ⟨w, hmem_rest, hw_sse⟩
      rcases hall v (List.mem_cons_self ..) with hvs | hvn
      · rw [hvs, hrest_sse]; rfl
      · rw [hvn, hrest_sse]; rfl

/-- **SysV float payload enum rule**: If `totalSize ≤ 16`, `payloadOffset = 8`, every variant's
eightbyte 1 is `.sse` or `NO_CLASS` (`none`), and at least one variant's eightbyte 1 is `.sse`,
then the merged eightbyte 1 classifies as `.sse`. -/
theorem payloadEnum_sysv_eb1_sse_when_all_variants_sse (spec : PayloadEnumSpec)
    (hsz : (computePayloadEnumLayout spec).totalSize ≤ 16)
    (hpOff : (computePayloadEnumLayout spec).payloadOffset = 8)
    (hall : ∀ v ∈ spec.variants,
      fieldsEightbyteClass (computePayloadEnumLayout spec).payloadOffset v.fields 1 = some .sse ∨
      fieldsEightbyteClass (computePayloadEnumLayout spec).payloadOffset v.fields 1 = none)
    (hsome : ∃ v ∈ spec.variants,
      fieldsEightbyteClass (computePayloadEnumLayout spec).payloadOffset v.fields 1 = some .sse) :
    (classifyPayloadEnumEightbytes spec).2 = .sse := by
  have htag_le8 : spec.tagSize ≤ 8 := by
    have hdisj := payloadEnum_payload_disjoint_from_tag spec
    omega
  unfold classifyPayloadEnumEightbytes
  have hnotgt : ¬ (computePayloadEnumLayout spec).totalSize > 16 := by omega
  simp only [hnotgt, ↓reduceIte]
  unfold payloadEnumMergedEb
  have hcond : (0 < 1 * 8 + 8 && 1 * 8 < spec.tagSize) = false := by
    simp; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [foldr_merge_sse_when_exists _ _ hall hsome]
  rfl

/-- **Large payload enum rule**: If `totalSize > 16`, SysV classifies the enum as
`(.memory, .memory)` with `sret` in `RDI`, and Win64 `classifyReturn` uses `sret` in `RCX`. -/
theorem payloadEnum_large_is_memory (spec : PayloadEnumSpec)
    (hsz : (computePayloadEnumLayout spec).totalSize > 16) :
    classifyPayloadEnumEightbytes spec = (.memory, .memory) ∧
    classifyReturn .sysvAmd64 (payloadEnumToTypeLayout spec) = .retSret .rdi ∧
    classifyReturn .win64Msvc (payloadEnumToTypeLayout spec) = .retSret .rcx := by
  have hcls : classifyPayloadEnumEightbytes spec = (.memory, .memory) := by
    unfold classifyPayloadEnumEightbytes
    simp [hsz]
  refine ⟨hcls, ?_, ?_⟩
  · unfold payloadEnumToTypeLayout
    rw [hcls]
    unfold classifyReturn
    simp [hsz]
  · unfold payloadEnumToTypeLayout
    rw [hcls]
    exact (win64_struct_return_sret_iff _ _ _ _).2 (by omega)

/-! ### 6.6 Concrete Payload Enum Golden Witnesses -/

/-- `enum ResultU64Err { Ok(u64), Err(u32) }` (16B: `tag: u32` at 0, payload at 8). -/
def enumResultU64Err : PayloadEnumSpec :=
  { name := "ResultU64Err"
    tagSize := 4
    tagAlign := 4
    variants :=
      [ { name := "Ok", tagValue := 0,
          fields := [{ name := "val", size := 8, align := 8, ebClasses := [some .integer] }] }
      , { name := "Err", tagValue := 1,
          fields := [{ name := "code", size := 4, align := 4, ebClasses := [some .integer] }] } ] }

/-- `enum FloatPayloadEnum { Empty, Val(f64) }` (16B: `tag: u32` at 0, `f64` at 8). -/
def enumFloatPayload : PayloadEnumSpec :=
  { name := "FloatPayloadEnum"
    tagSize := 4
    tagAlign := 4
    variants :=
      [ { name := "Empty", tagValue := 0, fields := [] }
      , { name := "Val", tagValue := 1,
          fields := [{ name := "x", size := 8, align := 8, ebClasses := [some .sse] }] } ] }

/-- `enum LargeShapeEnum { Empty, Point(f64, f64) }` (24B: `tag: u32` at 0, 16B payload at 8). -/
def enumLargeShape : PayloadEnumSpec :=
  { name := "LargeShapeEnum"
    tagSize := 4
    tagAlign := 4
    variants :=
      [ { name := "Empty", tagValue := 0, fields := [] }
      , { name := "Point", tagValue := 1,
          fields :=
            [ { name := "x", size := 8, align := 8, ebClasses := [some .sse] }
            , { name := "y", size := 8, align := 8, ebClasses := [some .sse] } ] } ] }

theorem witness_result_u64_err_layout_and_abi :
    let layout := computePayloadEnumLayout enumResultU64Err
    let ty := payloadEnumToTypeLayout enumResultU64Err
    layout.payloadOffset = 8 ∧
    layout.totalSize = 16 ∧
    layout.totalAlign = 8 ∧
    classifyPayloadEnumEightbytes enumResultU64Err = (.integer, .integer) ∧
    (classifyCall .sysvAmd64 .externC false ty [ty]).ret = .retInTwoRegs (.gpr .rax) (.gpr .rdx) ∧
    (classifyCall .sysvAmd64 .externC false ty [ty]).args = [.inTwoRegs (.gpr .rdi) (.gpr .rsi)] ∧
    (classifyCall .win64Msvc .externC false ty [ty]).ret = .retSret .rcx := by
  decide

theorem witness_float_payload_enum_layout_and_abi :
    let layout := computePayloadEnumLayout enumFloatPayload
    let ty := payloadEnumToTypeLayout enumFloatPayload
    layout.payloadOffset = 8 ∧
    layout.totalSize = 16 ∧
    layout.totalAlign = 8 ∧
    classifyPayloadEnumEightbytes enumFloatPayload = (.integer, .sse) ∧
    (classifyCall .sysvAmd64 .externC false ty [ty]).ret = .retInTwoRegs (.gpr .rax) (.xmm .xmm0) ∧
    (classifyCall .sysvAmd64 .externC false ty [ty]).args = [.inTwoRegs (.gpr .rdi) (.xmm .xmm0)] ∧
    (classifyCall .win64Msvc .externC false ty [ty]).ret = .retSret .rcx := by
  decide

theorem witness_large_shape_enum_layout_and_abi :
    let layout := computePayloadEnumLayout enumLargeShape
    let ty := payloadEnumToTypeLayout enumLargeShape
    layout.payloadOffset = 8 ∧
    layout.totalSize = 24 ∧
    layout.totalAlign = 8 ∧
    classifyPayloadEnumEightbytes enumLargeShape = (.memory, .memory) ∧
    (classifyCall .sysvAmd64 .externC false ty [ty]).ret = .retSret .rdi ∧
    (classifyCall .sysvAmd64 .externC false ty [ty]).args = [.byValStack 0 24] ∧
    (classifyCall .win64Msvc .externC false ty [ty]).ret = .retSret .rcx := by
  decide

/-! ## 7. Recursive Structural Layout AST & Eightbyte Classifier

Replaces pre-supplied `(eb0 eb1 : EightbyteClass)` annotations on `TypeLayout.structAgg`
with a pure, structurally recursive SysV AMD64 eightbyte classifier over arbitrary layouts:
primitive scalars (`i8..i64`, `u8..u64`, `f32`, `f64`, `ptr`), zero-length members,
nested structs (natural or packed), fixed-size arrays, explicit-offset/unaligned
cross-8B-boundary fields, and tagged payload enums (`tag + padding + variants`).

Uses `Option EightbyteClass` for the four SysV AMD64 classes:
`none` = `NO_CLASS`, `some .sse` = `SSE`, `some .integer` = `INTEGER`, `some .memory` = `MEMORY`.
-/

/-- Additional four-class algebra laws for `mergeOptClass` (complementing `mergeOptClass_comm`,
`mergeOptClass_assoc`, `mergeOptClass_none_left`, `mergeOptClass_none_right`). -/
theorem mergeOptClass_idem (a : Option EightbyteClass) :
    mergeOptClass a a = a := by
  cases a with
  | none => rfl
  | some c => simp [mergeOptClass, mergeClass_idem]

theorem mergeOptClass_memory_left (a : Option EightbyteClass) :
    mergeOptClass (some .memory) a = some .memory := by
  cases a <;> simp [mergeOptClass, mergeClass_memory_left]

theorem mergeOptClass_memory_right (a : Option EightbyteClass) :
    mergeOptClass a (some .memory) = some .memory := by
  cases a <;> simp [mergeOptClass, mergeClass_memory_right]

theorem mergeOptClass_integer_dominates_sse :
    mergeOptClass (some .integer) (some .sse) = some .integer ∧
    mergeOptClass (some .sse) (some .integer) = some .integer :=
  ⟨rfl, rfl⟩

/-- Primitive ABI leaf types for recursive SysV AMD64 eightbyte classification. -/
inductive AbiPrim where
  | i8 | i16 | i32 | i64
  | u8 | u16 | u32 | u64
  | f32 | f64
  | ptr
  deriving DecidableEq, Repr, BEq

def AbiPrim.size : AbiPrim → Nat
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 | .f32 => 4
  | .i64 | .u64 | .f64 | .ptr => 8

def AbiPrim.align : AbiPrim → Nat := AbiPrim.size

def AbiPrim.ebClass : AbiPrim → EightbyteClass
  | .f32 | .f64 => .sse
  | _ => .integer

/-- Recursive structural layout AST covering primitives, zero-length members, nested structs,
fixed arrays, explicit-offset (including unaligned / cross-8B-boundary) structs, and tagged
payload enums (`tag + padding + variants`). -/
inductive StructuralLayout where
  | zeroSized
  | prim (p : AbiPrim)
  | fixedArray (elem : StructuralLayout) (len : Nat)
  | structFields (fields : List StructuralLayout) (packed : Bool := false)
  | placedStruct (totalSize totalAlign : Nat) (fields : List (Nat × StructuralLayout))
  | taggedEnum (tag : AbiPrim) (variants : List (List StructuralLayout))
  deriving Repr

mutual
  /-- Alignment of a `StructuralLayout` in bytes (always `≥ 1`). -/
  def StructuralLayout.layoutAlign : StructuralLayout → Nat
    | .zeroSized => 1
    | .prim p => p.align
    | .fixedArray elem _ => elem.layoutAlign
    | .structFields _ true => 1
    | .structFields fields false => layoutListAlign fields
    | .placedStruct _ al _ => max al 1
    | .taggedEnum tag variants => max tag.align (layoutVariantsAlign variants)

  def layoutListAlign : List StructuralLayout → Nat
    | [] => 1
    | f :: rest => max f.layoutAlign (layoutListAlign rest)

  def layoutVariantsAlign : List (List StructuralLayout) → Nat
    | [] => 1
    | v :: rest => max (layoutListAlign v) (layoutVariantsAlign rest)
end

mutual
  /-- Byte size of a `StructuralLayout` including internal and trailing alignment padding. -/
  def StructuralLayout.layoutSize : StructuralLayout → Nat
    | .zeroSized => 0
    | .prim p => p.size
    | .fixedArray elem len =>
        if len == 0 then 0
        else len * alignUp elem.layoutSize elem.layoutAlign
    | .structFields fields packed =>
        let al := if packed then 1 else layoutListAlign fields
        alignUp (layoutListRawSize packed 0 fields) al
    | .placedStruct totalSize totalAlign _ =>
        alignUp totalSize (max totalAlign 1)
    | .taggedEnum tag variants =>
        let maxPAlign := layoutVariantsAlign variants
        let maxPSize := layoutVariantsMaxSize variants
        let pOff := alignUp tag.size maxPAlign
        let totalAlign := max tag.align maxPAlign
        alignUp (pOff + maxPSize) totalAlign

  def layoutListRawSize (packed : Bool) : Nat → List StructuralLayout → Nat
    | off, [] => off
    | off, f :: rest =>
        let fOff := if packed then off else alignUp off f.layoutAlign
        layoutListRawSize packed (fOff + f.layoutSize) rest

  def layoutVariantsMaxSize : List (List StructuralLayout) → Nat
    | [] => 0
    | v :: rest =>
        let vAl := layoutListAlign v
        let vSz := alignUp (layoutListRawSize false 0 v) vAl
        max vSz (layoutVariantsMaxSize rest)
end

/-- Fold `n` repetitions of an array element starting at `baseOff` with stride `stride`. -/
def mergeArrayCopies (ebIdx : Nat) (f : Nat → Option EightbyteClass)
    (baseOff stride : Nat) : Nat → Option EightbyteClass → Option EightbyteClass
  | 0, acc => acc
  | n + 1, acc =>
      let acc' := mergeOptClass acc (f (baseOff + n * stride))
      mergeArrayCopies ebIdx f baseOff stride n acc'

mutual
  /-- Compute the merged SysV eightbyte class (`Option EightbyteClass`, with `none = NO_CLASS`)
  contributed by layout `l` placed at byte offset `baseOff` into target eightbyte `ebIdx`
  covering `[ebIdx * 8, ebIdx * 8 + 8)`.
  Unaligned or cross-8B-boundary fields overlap both adjacent eightbytes and are automatically
  merged into both. Zero-length members always yield `none` (`NO_CLASS`). -/
  def StructuralLayout.classifyEbAt (ebIdx : Nat) :
      StructuralLayout → Nat → Option EightbyteClass
    | .zeroSized, _ => none
    | .prim p, baseOff =>
        let ebStart := ebIdx * 8
        let ebEnd := ebStart + 8
        if baseOff < ebEnd && ebStart < baseOff + p.size then some p.ebClass else none
    | .fixedArray elem len, baseOff =>
        let stride := alignUp elem.layoutSize elem.layoutAlign
        let f : Nat → Option EightbyteClass := fun off => elem.classifyEbAt ebIdx off
        mergeArrayCopies ebIdx f baseOff stride len none
    | .structFields fields packed, baseOff =>
        classifyListEbAt ebIdx packed baseOff 0 none fields
    | .placedStruct _ _ fields, baseOff =>
        classifyPlacedEbAt ebIdx baseOff none fields
    | .taggedEnum tag variants, baseOff =>
        let ebStart := ebIdx * 8
        let ebEnd := ebStart + 8
        let tagCls : Option EightbyteClass :=
          if baseOff < ebEnd && ebStart < baseOff + tag.size then some tag.ebClass else none
        let pOff := alignUp (baseOff + tag.size) (layoutVariantsAlign variants)
        classifyVariantsEbAt ebIdx pOff tagCls variants

  def classifyListEbAt (ebIdx : Nat) (packed : Bool) (baseOff : Nat) :
      Nat → Option EightbyteClass → List StructuralLayout → Option EightbyteClass
    | _, acc, [] => acc
    | relOff, acc, f :: rest =>
        let fOff := if packed then relOff else alignUp relOff f.layoutAlign
        let acc' := mergeOptClass acc (f.classifyEbAt ebIdx (baseOff + fOff))
        classifyListEbAt ebIdx packed baseOff (fOff + f.layoutSize) acc' rest

  def classifyPlacedEbAt (ebIdx : Nat) (baseOff : Nat) :
      Option EightbyteClass → List (Nat × StructuralLayout) → Option EightbyteClass
    | acc, [] => acc
    | acc, (relOff, f) :: rest =>
        let acc' := mergeOptClass acc (f.classifyEbAt ebIdx (baseOff + relOff))
        classifyPlacedEbAt ebIdx baseOff acc' rest

  def classifyVariantsEbAt (ebIdx : Nat) (pOff : Nat) :
      Option EightbyteClass → List (List StructuralLayout) → Option EightbyteClass
    | acc, [] => acc
    | acc, v :: rest =>
        let vCls := classifyListEbAt ebIdx false pOff 0 none v
        let acc' := mergeOptClass acc vCls
        classifyVariantsEbAt ebIdx pOff acc' rest
end

/-- Recursive SysV AMD64 classifier preserving `NO_CLASS` (`none`).
Aggregates with `layoutSize > 16` immediately classify as `(some .memory, some .memory)`. -/
def classifyLayoutEightbytesOpt (l : StructuralLayout) :
    Option EightbyteClass × Option EightbyteClass :=
  if l.layoutSize > 16 then
    (some .memory, some .memory)
  else
    (l.classifyEbAt 0 0, l.classifyEbAt 1 0)

/-- Recursive SysV AMD64 `(eb0, eb1)` classifier defaulting any empty (`NO_CLASS`) slot
to `.integer` for projection into `TypeLayout.structAgg`. -/
def classifyLayoutEightbytes (l : StructuralLayout) : EightbyteClass × EightbyteClass :=
  let (eb0, eb1) := classifyLayoutEightbytesOpt l
  (eb0.getD .integer, eb1.getD .integer)

/-- Project a `StructuralLayout` into `TypeLayout` using its recursively computed `(eb0, eb1)`. -/
def structuralToTypeLayout (l : StructuralLayout) : TypeLayout :=
  let sz := l.layoutSize
  let al := l.layoutAlign
  if sz == 0 then .voidTy
  else
    let (eb0, eb1) := classifyLayoutEightbytes l
    .structAgg sz al eb0 eb1

/-! ### 7.1 Core Properties of the Recursive Classifier -/

/-- Any `StructuralLayout` larger than 16 bytes classifies as `(.memory, .memory)`. -/
theorem classifyLayout_gt16_is_memory (l : StructuralLayout) (hsz : l.layoutSize > 16) :
    classifyLayoutEightbytesOpt l = (some .memory, some .memory) ∧
    classifyLayoutEightbytes l = (.memory, .memory) := by
  have hopt : classifyLayoutEightbytesOpt l = (some .memory, some .memory) := by
    unfold classifyLayoutEightbytesOpt
    simp [hsz]
  refine ⟨hopt, ?_⟩
  unfold classifyLayoutEightbytes
  rw [hopt]
  rfl

/-- Zero-length members always yield `NO_CLASS` (`none`) in every eightbyte. -/
theorem zeroSized_class_is_noClass (ebIdx baseOff : Nat) :
    StructuralLayout.zeroSized.classifyEbAt ebIdx baseOff = none := rfl

/-- Zero-length members are neutral when prepended to a struct field list. -/
theorem zeroSized_head_neutral (ebIdx : Nat) (packed : Bool) (baseOff relOff : Nat)
    (acc : Option EightbyteClass) (rest : List StructuralLayout) :
    classifyListEbAt ebIdx packed baseOff relOff acc (.zeroSized :: rest) =
      classifyListEbAt ebIdx packed baseOff (if packed then relOff else alignUp relOff 1) acc rest := by
  simp only [classifyListEbAt, StructuralLayout.layoutAlign, StructuralLayout.layoutSize,
    StructuralLayout.classifyEbAt, mergeOptClass_none_right, Nat.add_zero]

/-- Zero-length members are strictly neutral in `packed` structs at any position. -/
theorem zeroSized_head_neutral_packed (ebIdx baseOff relOff : Nat)
    (acc : Option EightbyteClass) (rest : List StructuralLayout) :
    classifyListEbAt ebIdx true baseOff relOff acc (.zeroSized :: rest) =
      classifyListEbAt ebIdx true baseOff relOff acc rest := by
  simpa using zeroSized_head_neutral ebIdx true baseOff relOff acc rest

/-- Zero-length members are neutral in `placedStruct` at any offset. -/
theorem zeroSized_head_neutral_placed (ebIdx baseOff relOff : Nat)
    (acc : Option EightbyteClass) (rest : List (Nat × StructuralLayout)) :
    classifyPlacedEbAt ebIdx baseOff acc ((relOff, .zeroSized) :: rest) =
      classifyPlacedEbAt ebIdx baseOff acc rest := by
  simp only [classifyPlacedEbAt, StructuralLayout.classifyEbAt, mergeOptClass_none_right]

private theorem classifyVariantsEbAt_preserves_not_sse (ebIdx pOff : Nat)
    (acc : Option EightbyteClass) (vs : List (List StructuralLayout))
    (h : acc = some .integer ∨ acc = some .memory) :
    classifyVariantsEbAt ebIdx pOff acc vs = some .integer ∨
    classifyVariantsEbAt ebIdx pOff acc vs = some .memory := by
  induction vs generalizing acc with
  | nil => exact h
  | cons v rest ih =>
    simp only [classifyVariantsEbAt]
    apply ih
    rcases h with rfl | rfl
    · cases classifyListEbAt ebIdx false pOff 0 none v with
      | none => left; rfl
      | some cv => cases cv <;> simp [mergeOptClass, mergeClass]
    · cases classifyListEbAt ebIdx false pOff 0 none v with
      | none => right; rfl
      | some cv => cases cv <;> simp [mergeOptClass, mergeClass]

/-- **Recursive tag eightbyte non-SSE theorem**: For any `≤ 16B` tagged payload enum with an
integer tag (`tag.ebClass = .integer`), eightbyte 0 is NEVER `.sse`. -/
theorem taggedEnum_eb0_never_sse (tag : AbiPrim) (variants : List (List StructuralLayout))
    (htagInt : tag.ebClass = .integer)
    (hsz : (StructuralLayout.taggedEnum tag variants).layoutSize ≤ 16) :
    (classifyLayoutEightbytes (.taggedEnum tag variants)).1 ≠ .sse := by
  unfold classifyLayoutEightbytes classifyLayoutEightbytesOpt
  have hnotgt : ¬ (StructuralLayout.taggedEnum tag variants).layoutSize > 16 := by omega
  have htagPos : 0 < tag.size := by cases tag <;> decide
  have hcond : (decide (0 < 0 * 8 + 8) && decide (0 * 8 < tag.size)) = true := by
    simp [htagPos]
  simp only [hnotgt, ↓reduceIte, StructuralLayout.classifyEbAt, htagInt, Nat.zero_add, hcond]
  rcases classifyVariantsEbAt_preserves_not_sse 0
      (alignUp tag.size (layoutVariantsAlign variants))
      (some .integer) variants (Or.inl rfl) with h | h <;> rw [h] <;> decide

private theorem classifyVariantsEbAt_preserves_integer (ebIdx pOff : Nat)
    (vs : List (List StructuralLayout))
    (hnomem : ∀ v ∈ vs, classifyListEbAt ebIdx false pOff 0 none v ≠ some .memory) :
    classifyVariantsEbAt ebIdx pOff (some .integer) vs = some .integer := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    have hv := hnomem v (List.mem_cons_self ..)
    have hstep : mergeOptClass (some .integer) (classifyListEbAt ebIdx false pOff 0 none v) =
        some .integer := by
      cases hvc : classifyListEbAt ebIdx false pOff 0 none v with
      | none => rfl
      | some c =>
        cases c with
        | integer => rfl
        | sse => rfl
        | memory => exact False.elim (hv hvc)
    simp only [classifyVariantsEbAt, hstep]
    exact ih (fun w hw => hnomem w (List.mem_cons_of_mem v hw))

/-- **Recursive tag eightbyte theorem**: For any `≤ 16B` tagged payload enum with an integer
tag (`tag.ebClass = .integer`) and no variant contributing `some .memory` to eightbyte 0,
eightbyte 0 is ALWAYS `.integer`. -/
theorem taggedEnum_eb0_always_integer (tag : AbiPrim) (variants : List (List StructuralLayout))
    (htagInt : tag.ebClass = .integer)
    (hsz : (StructuralLayout.taggedEnum tag variants).layoutSize ≤ 16)
    (hnomem : ∀ v ∈ variants,
      classifyListEbAt 0 false (alignUp tag.size (layoutVariantsAlign variants)) 0 none v ≠
        some .memory) :
    (classifyLayoutEightbytes (.taggedEnum tag variants)).1 = .integer := by
  unfold classifyLayoutEightbytes classifyLayoutEightbytesOpt
  have hnotgt : ¬ (StructuralLayout.taggedEnum tag variants).layoutSize > 16 := by omega
  have htagPos : 0 < tag.size := by cases tag <;> decide
  have hcond : (decide (0 < 0 * 8 + 8) && decide (0 * 8 < tag.size)) = true := by
    simp [htagPos]
  simp only [hnotgt, ↓reduceIte, StructuralLayout.classifyEbAt, htagInt, hcond, Nat.zero_add]
  rw [classifyVariantsEbAt_preserves_integer 0 _ variants hnomem]
  rfl

/-! ### 7.2 Golden Vectors & Exact Agreement with `PayloadEnumSpec` -/

/-- Recursive AST form of `enum ResultU64Err { Ok(u64), Err(u32) }`. -/
def layoutResultU64Err : StructuralLayout :=
  .taggedEnum .u32 [[.prim .u64], [.prim .u32]]

/-- Recursive AST form of `enum FloatPayloadEnum { Empty, Val(f64) }`. -/
def layoutFloatPayload : StructuralLayout :=
  .taggedEnum .u32 [[], [.prim .f64]]

/-- Recursive AST form of `enum LargeShapeEnum { Empty, Point(f64, f64) }`. -/
def layoutLargeShape : StructuralLayout :=
  .taggedEnum .u32 [[], [.prim .f64, .prim .f64]]

/-- Nested struct with `integer` dominating `sse` in eightbyte 1:
`Outer { a: f64, inner: { b: f32, c: i32 } }` (16B → `(.sse, .integer)`). -/
def layoutNestedMixed : StructuralLayout :=
  .structFields [.prim .f64, .structFields [.prim .f32, .prim .i32]]

/-- Nested all-float struct: `OuterSse { a: { x: f32, y: f32 }, b: f64 }` (16B → `(.sse, .sse)`). -/
def layoutNestedSse : StructuralLayout :=
  .structFields [.structFields [.prim .f32, .prim .f32], .prim .f64]

/-- Unaligned cross-8B-boundary field: `u32` starting at byte 6 spans `[6, 10)` across
eightbytes 0 (`[0, 8)`) and 1 (`[8, 16)`), merging into BOTH eightbytes! -/
def layoutCross8BUnaligned : StructuralLayout :=
  .placedStruct 10 1 [(6, .prim .u32)]

theorem witness_recursive_matches_result_u64_err :
    layoutResultU64Err.layoutSize = (computePayloadEnumLayout enumResultU64Err).totalSize ∧
    layoutResultU64Err.layoutAlign = (computePayloadEnumLayout enumResultU64Err).totalAlign ∧
    classifyLayoutEightbytes layoutResultU64Err = classifyPayloadEnumEightbytes enumResultU64Err ∧
    structuralToTypeLayout layoutResultU64Err = payloadEnumToTypeLayout enumResultU64Err := by
  decide

theorem witness_recursive_matches_float_payload :
    layoutFloatPayload.layoutSize = (computePayloadEnumLayout enumFloatPayload).totalSize ∧
    layoutFloatPayload.layoutAlign = (computePayloadEnumLayout enumFloatPayload).totalAlign ∧
    classifyLayoutEightbytes layoutFloatPayload = classifyPayloadEnumEightbytes enumFloatPayload ∧
    structuralToTypeLayout layoutFloatPayload = payloadEnumToTypeLayout enumFloatPayload := by
  decide

theorem witness_recursive_matches_large_shape :
    layoutLargeShape.layoutSize = (computePayloadEnumLayout enumLargeShape).totalSize ∧
    layoutLargeShape.layoutAlign = (computePayloadEnumLayout enumLargeShape).totalAlign ∧
    classifyLayoutEightbytes layoutLargeShape = classifyPayloadEnumEightbytes enumLargeShape ∧
    structuralToTypeLayout layoutLargeShape = payloadEnumToTypeLayout enumLargeShape := by
  decide

theorem witness_recursive_nested_structs_and_cross8b :
    classifyLayoutEightbytes layoutNestedMixed = (.sse, .integer) ∧
    (classifyCall .sysvAmd64 .externC false (structuralToTypeLayout layoutNestedMixed)
      [structuralToTypeLayout layoutNestedMixed]).ret =
      .retInTwoRegs (.xmm .xmm0) (.gpr .rax) ∧
    classifyLayoutEightbytes layoutNestedSse = (.sse, .sse) ∧
    (classifyCall .sysvAmd64 .externC false (structuralToTypeLayout layoutNestedSse)
      [structuralToTypeLayout layoutNestedSse]).ret =
      .retInTwoRegs (.xmm .xmm0) (.xmm .xmm1) ∧
    classifyLayoutEightbytes layoutCross8BUnaligned = (.integer, .integer) := by
  decide

theorem witness_recursive_zero_sized_neutral :
    classifyLayoutEightbytesOpt .zeroSized = (none, none) ∧
    classifyLayoutEightbytes (.structFields [.zeroSized, .prim .f64, .zeroSized, .prim .f32]) =
      (.sse, .sse) := by
  decide

/-! ## 8. AAPCS64, C Array-to-Pointer Decay, & `void`/ZST Parameter Erasure -/

/-- **Theorem (`aapcs64_sret_uses_x8_no_arg_shift`)**: On AAPCS64, returning a `>16B` struct
uses dedicated `x8` for the indirect result pointer and does NOT shift `x0..x7`. -/
theorem aapcs64_sret_uses_x8_no_arg_shift (sz align : Nat) (eb0 eb1 : EightbyteClass)
    (hsz : sz > 16) :
    classifyReturn .aapcs64 (.structAgg sz align eb0 eb1) = .retAapcsSret .x8 ∧
    (initState .aapcs64 (.retAapcsSret .x8)).nextInt = 0 ∧
    (initState .aapcs64 (.retAapcsSret .x8)).nextSse = 0 := by
  have hne0 : (sz == 0) = false := by
    cases sz with
    | zero => omega
    | succ _ => rfl
  refine ⟨?_, rfl, rfl⟩
  simp [classifyReturn, hne0, hsz]

/-- **Theorem (`aapcs64_hfa_in_vec_regs`)**: On AAPCS64, an HFA (`elemSize ∈ {4, 8}`,
`1 ≤ count ≤ 4`) is passed in consecutive `v` registers when `st.nextSse + count ≤ 8`. -/
theorem aapcs64_hfa_in_vec_regs (linkage : LinkageKind) (isVariadic : Bool) (st : AbiState)
    (esz cnt : Nat) (hhfa : isHfa esz cnt = true) (hfit : st.nextSse + cnt ≤ 8) :
    classifyArg .aapcs64 linkage isVariadic st (.hfaAgg esz cnt) =
      (.inAapcsRegs ((List.range cnt).map (fun k => .v (aapcsVec (st.nextSse + k)))),
        { st with nextSse := st.nextSse + cnt }) := by
  have hpos : (cnt == 0 || esz == 0) = false := by
    unfold isHfa at hhfa
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hhfa
    rcases hhfa with ⟨⟨hesz, hge1⟩, _⟩
    have hc0 : (cnt == 0) = false := by
      cases cnt with
      | zero => omega
      | succ _ => rfl
    have he0 : (esz == 0) = false := by
      rcases hesz with rfl | rfl <;> rfl
    simp [hc0, he0]
  simp [classifyArg, hpos, hhfa, hfit]

/-- **Theorem (`void_param_erased_all_targets`)**: Across SysV AMD64, Win64/MSVC, and AAPCS64,
a `void` parameter is erased and consumes zero registers and zero stack bytes. -/
theorem void_param_erased_all_targets (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (st : AbiState) :
    classifyArg target linkage isVariadic st .voidTy = (.erased, st) := by
  cases target <;> rfl

/-- **Theorem (`externC_array_decays_to_ptr`)**: Across all three ABI targets, a fixed-size
array `[T; N]` crossing an `extern "C"` boundary decays to a single pointer (`byPtrInReg`,
`byPtrInAapcsReg`, or `byPtrOnStack`) and is never copied by value. -/
theorem externC_array_decays_to_ptr (target : TargetAbi) (isVariadic : Bool) (st : AbiState)
    (sz align : Nat) :
    match (classifyArg target .externC isVariadic st (.arrayAgg sz align)).1 with
    | .byPtrInReg _ | .byPtrInAapcsReg _ | .byPtrOnStack _ => True
    | _ => False := by
  cases target with
  | sysvAmd64 =>
    by_cases h : st.nextInt < 6 <;> simp [classifyArg, h]
  | win64Msvc =>
    by_cases h : st.nextSlot < 4 <;> simp [classifyArg, h]
  | aapcs64 =>
    by_cases h : st.nextInt < 8 <;> simp [classifyArg, h]

/-- Concrete AAPCS64 witness: `mk24(a, b, c) -> WideTriple` returns via `x8` with NO shift
on `x0, x1, x2`, and a 4-float HFA (`Vec4f = {f32; 4}`) passes/returns in `v0..v3`. -/
theorem witness_aapcs64_hfa4_and_sret_x8 :
    let mk24 := classifyCall .aapcs64 .externC false tyWideTriple
      [.intScalar 8, .intScalar 8, .intScalar 8]
    let hfa4 : TypeLayout := .hfaAgg 4 4
    let hfaCall := classifyCall .aapcs64 .externC false hfa4 [hfa4]
    mk24.ret = .retAapcsSret .x8 ∧
    mk24.args = [.inAapcsReg (.x .x0), .inAapcsReg (.x .x1), .inAapcsReg (.x .x2)] ∧
    hfaCall.ret = .retAapcsRegs [.v .v0, .v .v1, .v .v2, .v .v3] ∧
    hfaCall.args = [.inAapcsRegs [.v .v0, .v .v1, .v .v2, .v .v3]] := by
  decide

/-- Concrete AAPCS64 witness: 9 integer args use `x0..x7` then spill arg 8 to stack offset `0`;
9 float args use `v0..v7` then spill arg 8 to stack offset `8`; HFA of 5 `f32` (>4) degrades to
composite pointer passing. -/
theorem witness_aapcs64_8_gpr_8_vec_and_spill :
    let ints := List.replicate 9 (.intScalar 8)
    let callInt := classifyCall .aapcs64 .externC false (.intScalar 8) ints
    let floats := List.replicate 9 (.floatScalar 8)
    let callFlt := classifyCall .aapcs64 .externC false (.floatScalar 8) floats
    let hfa5 := classifyCall .aapcs64 .externC false (.intScalar 8) [.hfaAgg 4 5]
    callInt.args.getLast? = some (.byValStack 0 8) ∧
    callFlt.args.getLast? = some (.byValStack 0 8) ∧
    hfa5.args = [.byPtrInAapcsReg .x0] ∧
    callInt.shadowSpaceBytes = 0 ∧
    callInt.win64NeedsUnwindInfo = false := by
  decide

/-- Concrete witness: `[T; N]` (`arrayAgg 8 4` and `arrayAgg 24 8`) decays to pointer across
`extern "C"` on SysV AMD64, Win64/MSVC, and AAPCS64. -/
theorem witness_externC_array_decay_all_targets :
    (classifyCall .sysvAmd64 .externC false (.intScalar 8) [.arrayAgg 8 4, .arrayAgg 24 8]).args =
      [.byPtrInReg .rdi, .byPtrInReg .rsi] ∧
    (classifyCall .win64Msvc .externC false (.intScalar 8) [.arrayAgg 8 4, .arrayAgg 24 8]).args =
      [.byPtrInReg .rcx, .byPtrInReg .rdx] ∧
    (classifyCall .aapcs64 .externC false (.intScalar 8) [.arrayAgg 8 4, .arrayAgg 24 8]).args =
      [.byPtrInAapcsReg .x0, .byPtrInAapcsReg .x1] := by
  decide

/-- Concrete witness: `void` and zero-sized struct parameters are erased without shifting
subsequent register indices on SysV AMD64 and AAPCS64. -/
theorem witness_void_and_zst_erased :
    (classifyCall .sysvAmd64 .externC false .voidTy
      [.voidTy, .structAgg 0 1 .integer .integer, .intScalar 8]).args =
      [.erased, .erased, .inReg (.gpr .rdi)] ∧
    (classifyCall .aapcs64 .externC false .voidTy
      [.voidTy, .structAgg 0 1 .integer .integer, .intScalar 8]).args =
      [.erased, .erased, .inAapcsReg (.x .x0)] ∧
    (classifyCall .win64Msvc .externC false .voidTy
      [.voidTy, .intScalar 8]).args =
      [.erased, .inReg (.gpr .rcx)] := by
  decide

/-! ## 9. `AbiLayoutCore` Bridge, `LayoutEquiv` Homomorphisms & Boundary Totality (`sysvAmd64` & `win64Msvc`) -/

/-! ### 9.1 Forgetful Projection into `AbiLayoutCore` -/

/-- Project `AbiClassifier.TypeLayout` into the ISA-agnostic `AbiLayoutCore.TypeLayout`,
forgetting SysV eightbyte annotations. -/
def TypeLayout.toCore : TypeLayout → AbiLayoutCore.TypeLayout
  | .voidTy => .voidTy
  | .intScalar sz => .intScalar sz
  | .floatScalar sz => .floatScalar sz
  | .structAgg sz al _ _ => .structAgg sz al
  | .arrayAgg sz al => .arrayAgg sz al
  | .sliceAgg => .sliceAgg
  | .hfaAgg esz cnt => .hfaAgg esz cnt

/-- Project an x86-64 `ArgPassing` decision into the ISA-agnostic `PhysLoc RegSlot`. -/
def ArgPassing.toX86PhysLoc : ArgPassing → PhysLoc RegSlot
  | .erased => .erased
  | .inReg r => .reg r
  | .inTwoRegs r0 r1 => .regs [r0, r1]
  | .byPtrInReg g => .byPtrReg (.gpr g)
  | .byPtrOnStack off => .byPtrStack off
  | .byValStack off sz => .byValStack off sz
  | .inRegAndMirrorGpr x g => .regMirror (.xmm x) (.gpr g)
  | .inAapcsReg _ | .inAapcsRegs _ | .byPtrInAapcsReg _ => .erased

/-- Project an x86-64 `RetPassing` decision into the ISA-agnostic `AbstractRetLoc RegSlot`. -/
def RetPassing.toX86AbstractRetLoc : RetPassing → AbstractRetLoc RegSlot
  | .retVoid => .void
  | .retInReg r => .reg r
  | .retInTwoRegs r0 r1 => .regs [r0, r1]
  | .retSret g => .sret (.gpr g)
  | .retAapcsReg _ | .retAapcsRegs _ | .retAapcsSret _ => .void

/-- Lift a `CallPlan` into the ISA-agnostic `AbstractCallPlan TargetAbi RegSlot` boundary. -/
def CallPlan.toX86AbstractCallPlan (plan : CallPlan) : AbstractCallPlan TargetAbi RegSlot where
  target := plan.target
  linkage := plan.linkage
  isVariadic := plan.isVariadic
  ret := plan.ret.toX86AbstractRetLoc
  args := plan.args.map ArgPassing.toX86PhysLoc
  shadowSpaceBytes := plan.shadowSpaceBytes
  outStackBytes := plan.outStackBytes

theorem toX86PhysLoc_regsUsed (a : ArgPassing) :
    a.toX86PhysLoc.regsUsed = argRegs a := by
  cases a <;> rfl

theorem toX86AbstractRetLoc_sretRegs (r : RetPassing) :
    r.toX86AbstractRetLoc.sretRegs = retSretRegs r := by
  cases r <;> rfl

/-- Exact agreement between `AbstractCallPlan.allRegsUsed` and `classifyCall_regs_nodup`
on x86-64 targets (`sysvAmd64` and `win64Msvc`). -/
theorem classifyCall_x86_abstract_plan_nodup (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (retTy : TypeLayout) (argTys : List TypeLayout) :
    (classifyCall target linkage isVariadic retTy argTys).toX86AbstractCallPlan.allRegsUsed.Nodup := by
  have h := classifyCall_regs_nodup target linkage isVariadic retTy argTys
  unfold AbiLayoutCore.AbstractCallPlan.allRegsUsed CallPlan.toX86AbstractCallPlan
  dsimp only
  rw [toX86AbstractRetLoc_sretRegs, List.flatMap_map]
  have hmap :
      (classifyCall target linkage isVariadic retTy argTys).args.flatMap
        (fun x => x.toX86PhysLoc.regsUsed) =
      (classifyCall target linkage isVariadic retTy argTys).args.flatMap argRegs := by
    congr 1
    funext x
    exact toX86PhysLoc_regsUsed x
  rw [hmap]
  exact h

/-! ### 9.2 `LayoutEquiv` & Classification Homomorphism Theorems (`sysvAmd64` & `win64Msvc`) -/

/-- Classification-preserving layout equivalence on `AbiClassifier.TypeLayout`:
lifts `AbiLayoutCore.LayoutEquiv` and additionally equates SysV eightbyte classes on `structAgg`. -/
def AbiLayoutEquiv (a b : TypeLayout) : Prop :=
  AbiLayoutCore.LayoutEquiv a.toCore b.toCore ∧
  match a, b with
  | .structAgg _ _ e0 e1, .structAgg _ _ e0' e1' => e0 = e0' ∧ e1 = e1'
  | _, _ => True

/-- Coarser Win64/MSVC layout equivalence: ignores both `align` and SysV eightbyte classes
`(eb0, eb1)` because Win64 aggregate passing depends strictly on byte size ∈ `{1, 2, 4, 8}`. -/
def Win64LayoutEquiv (a b : TypeLayout) : Prop :=
  AbiLayoutCore.LayoutEquiv a.toCore b.toCore

theorem abiLayoutEquiv_refl (a : TypeLayout) : AbiLayoutEquiv a a := by
  refine ⟨AbiLayoutCore.layoutEquiv_refl a.toCore, ?_⟩
  cases a <;> simp

theorem abiLayoutEquiv_symm {a b : TypeLayout} (h : AbiLayoutEquiv a b) : AbiLayoutEquiv b a := by
  refine ⟨AbiLayoutCore.layoutEquiv_symm h.1, ?_⟩
  cases a <;> cases b <;> simp only [AbiLayoutEquiv, TypeLayout.toCore, AbiLayoutCore.LayoutEquiv] at h ⊢
  exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem abiLayoutEquiv_trans {a b c : TypeLayout}
    (hab : AbiLayoutEquiv a b) (hbc : AbiLayoutEquiv b c) : AbiLayoutEquiv a c := by
  refine ⟨AbiLayoutCore.layoutEquiv_trans hab.1 hbc.1, ?_⟩
  cases a <;> cases b <;> cases c <;>
    simp only [AbiLayoutEquiv, TypeLayout.toCore, AbiLayoutCore.LayoutEquiv] at hab hbc ⊢
  all_goals first
    | exact hab.1.elim
    | exact hbc.1.elim
    | exact ⟨hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩
    | trivial

theorem abiLayoutEquiv_toCore {a b : TypeLayout} (h : AbiLayoutEquiv a b) :
    AbiLayoutCore.LayoutEquiv a.toCore b.toCore :=
  h.1

theorem abiLayoutEquiv_toWin64 {a b : TypeLayout} (h : AbiLayoutEquiv a b) :
    Win64LayoutEquiv a b :=
  h.1

theorem win64LayoutEquiv_refl (a : TypeLayout) : Win64LayoutEquiv a a :=
  AbiLayoutCore.layoutEquiv_refl a.toCore

theorem win64LayoutEquiv_symm {a b : TypeLayout} (h : Win64LayoutEquiv a b) :
    Win64LayoutEquiv b a :=
  AbiLayoutCore.layoutEquiv_symm h

theorem win64LayoutEquiv_trans {a b c : TypeLayout}
    (hab : Win64LayoutEquiv a b) (hbc : Win64LayoutEquiv b c) : Win64LayoutEquiv a c :=
  AbiLayoutCore.layoutEquiv_trans hab hbc

/-- Helper: `hfaAgg` zero-size collapse preserves `cnt == 0 || esz == 0`. -/
private theorem hfa_zero_eq_of_mul_zero {e1 c1 e2 c2 : Nat}
    (h1 : e1 * c1 = 0) (h2 : e2 * c2 = 0) :
    (c1 == 0 || e1 == 0) = true ∧ (c2 == 0 || e2 == 0) = true := by
  constructor
  · rcases Nat.mul_eq_zero.mp h1 with he | hc
    · simp [he]
    · simp [hc]
  · rcases Nat.mul_eq_zero.mp h2 with he | hc
    · simp [he]
    · simp [hc]

/-- **SysV AMD64 return homomorphism** under `AbiLayoutEquiv`. -/
theorem classifyReturn_sysv_layoutEquiv {a b : TypeLayout} (h : AbiLayoutEquiv a b) :
    classifyReturn .sysvAmd64 a = classifyReturn .sysvAmd64 b := by
  rcases h with ⟨hcore, heb⟩
  cases a <;> cases b <;>
    simp only [TypeLayout.toCore, AbiLayoutCore.LayoutEquiv] at hcore heb
  · subst hcore; rfl
  · subst hcore; rfl
  · rcases heb with ⟨rfl, rfl⟩; subst hcore; rfl
  · subst hcore; rfl
  · rfl
  · rcases hcore with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hz1, hz2⟩ := hfa_zero_eq_of_mul_zero h1 h2
      simp [classifyReturn, hz1, hz2]
    · rfl
  · rfl

/-- **SysV AMD64 argument homomorphism** under `AbiLayoutEquiv`. -/
theorem classifyArg_sysv_layoutEquiv (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) {a b : TypeLayout} (h : AbiLayoutEquiv a b) :
    classifyArg .sysvAmd64 linkage isVariadic st a =
      classifyArg .sysvAmd64 linkage isVariadic st b := by
  rcases h with ⟨hcore, heb⟩
  cases a <;> cases b <;>
    simp only [TypeLayout.toCore, AbiLayoutCore.LayoutEquiv] at hcore heb
  · subst hcore; rfl
  · subst hcore; rfl
  · rcases heb with ⟨rfl, rfl⟩; subst hcore; rfl
  · subst hcore; rfl
  · rfl
  · rcases hcore with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hz1, hz2⟩ := hfa_zero_eq_of_mul_zero h1 h2
      simp [classifyArg, hz1, hz2]
    · rfl
  · rfl

/-- **Win64/MSVC return homomorphism** under coarse `Win64LayoutEquiv`. -/
theorem classifyReturn_win64_coarse_layoutEquiv {a b : TypeLayout} (h : Win64LayoutEquiv a b) :
    classifyReturn .win64Msvc a = classifyReturn .win64Msvc b := by
  cases a <;> cases b <;>
    simp only [Win64LayoutEquiv, TypeLayout.toCore, AbiLayoutCore.LayoutEquiv] at h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · rfl
  · rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hz1, hz2⟩ := hfa_zero_eq_of_mul_zero h1 h2
      simp [classifyReturn, hz1, hz2]
    · rfl
  · rfl

/-- **Win64/MSVC argument homomorphism** under coarse `Win64LayoutEquiv`. -/
theorem classifyArg_win64_coarse_layoutEquiv (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) {a b : TypeLayout} (h : Win64LayoutEquiv a b) :
    classifyArg .win64Msvc linkage isVariadic st a =
      classifyArg .win64Msvc linkage isVariadic st b := by
  cases a <;> cases b <;>
    simp only [Win64LayoutEquiv, TypeLayout.toCore, AbiLayoutCore.LayoutEquiv] at h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · rfl
  · rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hz1, hz2⟩ := hfa_zero_eq_of_mul_zero h1 h2
      simp [classifyArg, hz1, hz2]
    · rfl
  · rfl

/-- Pointwise relation lift over argument lists (zero external dependencies). -/
inductive ListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : ListRel R [] []
  | cons {a b : α} {xs ys : List α} : R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)

private theorem listRel_imp {α : Type} {R S : α → α → Prop}
    (h : ∀ {a b}, R a b → S a b) {xs ys : List α} (hrel : ListRel R xs ys) :
    ListRel S xs ys := by
  induction hrel with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons (h hxy) ih

private theorem classifyArgs_sysv_layoutEquiv (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) {xs ys : List TypeLayout} (h : ListRel AbiLayoutEquiv xs ys) :
    classifyArgs .sysvAmd64 linkage isVariadic st xs =
      classifyArgs .sysvAmd64 linkage isVariadic st ys := by
  induction h generalizing st with
  | nil => rfl
  | cons hxy _ ih =>
    simp only [classifyArgs]
    rw [classifyArg_sysv_layoutEquiv linkage isVariadic st hxy]
    rcases classifyArg .sysvAmd64 linkage isVariadic st _ with ⟨a, st1⟩
    rw [ih st1]

private theorem classifyArgs_win64_coarse_layoutEquiv (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) {xs ys : List TypeLayout} (h : ListRel Win64LayoutEquiv xs ys) :
    classifyArgs .win64Msvc linkage isVariadic st xs =
      classifyArgs .win64Msvc linkage isVariadic st ys := by
  induction h generalizing st with
  | nil => rfl
  | cons hxy _ ih =>
    simp only [classifyArgs]
    rw [classifyArg_win64_coarse_layoutEquiv linkage isVariadic st hxy]
    rcases classifyArg .win64Msvc linkage isVariadic st _ with ⟨a, st1⟩
    rw [ih st1]

/-- **SysV AMD64 full call-plan homomorphism** under `AbiLayoutEquiv`. -/
theorem classifyCall_sysv_layoutEquiv (linkage : LinkageKind) (isVariadic : Bool)
    {ret1 ret2 : TypeLayout} {args1 args2 : List TypeLayout}
    (hret : AbiLayoutEquiv ret1 ret2) (hargs : ListRel AbiLayoutEquiv args1 args2) :
    classifyCall .sysvAmd64 linkage isVariadic ret1 args1 =
      classifyCall .sysvAmd64 linkage isVariadic ret2 args2 := by
  unfold classifyCall
  dsimp only
  rw [classifyReturn_sysv_layoutEquiv hret,
    classifyArgs_sysv_layoutEquiv linkage isVariadic _ hargs]

/-- **Win64/MSVC full call-plan homomorphism** under coarse `Win64LayoutEquiv`. -/
theorem classifyCall_win64_coarse_layoutEquiv (linkage : LinkageKind) (isVariadic : Bool)
    {ret1 ret2 : TypeLayout} {args1 args2 : List TypeLayout}
    (hret : Win64LayoutEquiv ret1 ret2) (hargs : ListRel Win64LayoutEquiv args1 args2) :
    classifyCall .win64Msvc linkage isVariadic ret1 args1 =
      classifyCall .win64Msvc linkage isVariadic ret2 args2 := by
  unfold classifyCall
  dsimp only
  rw [classifyReturn_win64_coarse_layoutEquiv hret,
    classifyArgs_win64_coarse_layoutEquiv linkage isVariadic _ hargs]

/-- **Win64/MSVC full call-plan homomorphism** under `AbiLayoutEquiv`. -/
theorem classifyCall_win64_layoutEquiv (linkage : LinkageKind) (isVariadic : Bool)
    {ret1 ret2 : TypeLayout} {args1 args2 : List TypeLayout}
    (hret : AbiLayoutEquiv ret1 ret2) (hargs : ListRel AbiLayoutEquiv args1 args2) :
    classifyCall .win64Msvc linkage isVariadic ret1 args1 =
      classifyCall .win64Msvc linkage isVariadic ret2 args2 :=
  classifyCall_win64_coarse_layoutEquiv linkage isVariadic (abiLayoutEquiv_toWin64 hret)
    (listRel_imp abiLayoutEquiv_toWin64 hargs)

/-! ### 9.3 Boundary Totality & Branch-Completeness (`sysvAmd64` & `win64Msvc`) -/

/-- Canonical `i128` ABI type layout (16B, 16-byte aligned, two integer eightbytes). -/
def tyI128 : TypeLayout := .structAgg 16 16 .integer .integer

/-- Canonical `u128` ABI type layout (16B, 16-byte aligned, two integer eightbytes). -/
def tyU128 : TypeLayout := .structAgg 16 16 .integer .integer

/-- **ZST (`size = 0`) struct arg on SysV AMD64**: always erased, zero state change. -/
theorem sysv_zst_struct_arg_erased (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (align : Nat) (eb0 eb1 : EightbyteClass) :
    classifyArg .sysvAmd64 linkage isVariadic st (.structAgg 0 align eb0 eb1) = (.erased, st) := by
  rfl

/-- **ZST (`size = 0`) struct return totality on SysV AMD64**: exact exhaustive branch split. -/
theorem sysv_zst_struct_return_total (align : Nat) (eb0 eb1 : EightbyteClass) :
    (eb0 = .memory →
      classifyReturn .sysvAmd64 (.structAgg 0 align eb0 eb1) = .retSret .rdi) ∧
    (eb0 = .sse →
      classifyReturn .sysvAmd64 (.structAgg 0 align eb0 eb1) = .retInReg (.xmm .xmm0)) ∧
    (eb0 = .integer →
      classifyReturn .sysvAmd64 (.structAgg 0 align eb0 eb1) = .retInReg (.gpr .rax)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> rfl

/-- **ZST (`size = 0`) struct arg totality on Win64/MSVC**: `win64AggByValueSize 0 = false`,
so every branch deterministically passes by hidden pointer (`byPtrInReg` or `byPtrOnStack`). -/
theorem win64_zst_struct_arg_total (linkage : LinkageKind) (isVariadic : Bool)
    (st : AbiState) (align : Nat) (eb0 eb1 : EightbyteClass) :
    (st.nextSlot < 4 →
      classifyArg .win64Msvc linkage isVariadic st (.structAgg 0 align eb0 eb1) =
        (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })) ∧
    (¬ st.nextSlot < 4 →
      classifyArg .win64Msvc linkage isVariadic st (.structAgg 0 align eb0 eb1) =
        (.byPtrOnStack st.outStackBytes,
          { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })) := by
  constructor
  · intro hlt; simp [classifyArg, win64AggByValueSize, hlt]
  · intro hge; simp [classifyArg, win64AggByValueSize, hge]

/-- **ZST (`size = 0`) struct return on Win64/MSVC**: always `retSret .rcx`. -/
theorem win64_zst_struct_return_sret (align : Nat) (eb0 eb1 : EightbyteClass) :
    classifyReturn .win64Msvc (.structAgg 0 align eb0 eb1) = .retSret .rcx := rfl

/-- **Empty array `[T; 0]` structural layout**: always size `0` and `NO_CLASS` in every eightbyte. -/
theorem fixedArray_zero_is_zst_and_noClass (elem : StructuralLayout) (ebIdx baseOff : Nat) :
    (StructuralLayout.fixedArray elem 0).layoutSize = 0 ∧
    (StructuralLayout.fixedArray elem 0).classifyEbAt ebIdx baseOff = none :=
  ⟨rfl, rfl⟩

/-- **Empty array `[T; 0]` arg totality on SysV AMD64**:
erased under `internalStatic`; decays to pointer under `externC`. -/
theorem sysv_empty_array_arg_total (isVariadic : Bool) (st : AbiState) (align : Nat) :
    classifyArg .sysvAmd64 .internalStatic isVariadic st (.arrayAgg 0 align) = (.erased, st) ∧
    (st.nextInt < 6 →
      classifyArg .sysvAmd64 .externC isVariadic st (.arrayAgg 0 align) =
        (.byPtrInReg (sysvGpr st.nextInt), { st with nextInt := st.nextInt + 1 })) ∧
    (¬ st.nextInt < 6 →
      classifyArg .sysvAmd64 .externC isVariadic st (.arrayAgg 0 align) =
        (.byPtrOnStack st.outStackBytes, { st with outStackBytes := st.outStackBytes + 8 })) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hlt; simp [classifyArg, hlt]
  · intro hge; simp [classifyArg, hge]

/-- **Empty array `[T; 0]` arg totality on Win64/MSVC**:
erased under `internalStatic`; decays to pointer under `externC`. -/
theorem win64_empty_array_arg_total (isVariadic : Bool) (st : AbiState) (align : Nat) :
    classifyArg .win64Msvc .internalStatic isVariadic st (.arrayAgg 0 align) = (.erased, st) ∧
    (st.nextSlot < 4 →
      classifyArg .win64Msvc .externC isVariadic st (.arrayAgg 0 align) =
        (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })) ∧
    (¬ st.nextSlot < 4 →
      classifyArg .win64Msvc .externC isVariadic st (.arrayAgg 0 align) =
        (.byPtrOnStack st.outStackBytes,
          { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hlt; simp [classifyArg, hlt]
  · intro hge; simp [classifyArg, hge]

/-- **Empty array `[T; 0]` return totality** on SysV AMD64 (`RAX`) and Win64/MSVC (`sret` `RCX`). -/
theorem empty_array_return_total (align : Nat) :
    classifyReturn .sysvAmd64 (.arrayAgg 0 align) = .retInReg (.gpr .rax) ∧
    classifyReturn .win64Msvc (.arrayAgg 0 align) = .retSret .rcx :=
  ⟨rfl, rfl⟩

/-- **General packed cross-8B-boundary primitive theorem**:
any primitive `p` placed at `baseOff < 8` with `8 < baseOff + p.size` contributes `some p.ebClass`
to BOTH eightbyte 0 (`[0, 8)`) and eightbyte 1 (`[8, 16)`). -/
theorem prim_cross_8b_both_eightbytes (p : AbiPrim) (baseOff : Nat)
    (hlo : baseOff < 8) (hhi : 8 < baseOff + p.size) :
    (StructuralLayout.prim p).classifyEbAt 0 baseOff = some p.ebClass ∧
    (StructuralLayout.prim p).classifyEbAt 1 baseOff = some p.ebClass := by
  unfold StructuralLayout.classifyEbAt
  constructor
  · have hc : (decide (baseOff < 0 * 8 + 8) && decide (0 * 8 < baseOff + p.size)) = true := by
      simp; omega
    simp [hc]
  · have hc : (decide (baseOff < 1 * 8 + 8) && decide (1 * 8 < baseOff + p.size)) = true := by
      simp; omega
    simp [hc]

/-- **General packed cross-8B-boundary struct theorem**:
a single-field `placedStruct` whose primitive crosses byte 8 (and fits within `16B`)
classifies as `(p.ebClass, p.ebClass)` on SysV AMD64. -/
theorem placed_cross_8b_eightbytes (p : AbiPrim) (baseOff : Nat)
    (hlo : baseOff < 8) (hhi : 8 < baseOff + p.size) (hle16 : baseOff + p.size ≤ 16) :
    classifyLayoutEightbytes (.placedStruct (baseOff + p.size) 1 [(baseOff, .prim p)]) =
      (p.ebClass, p.ebClass) := by
  have hsz :
      (StructuralLayout.placedStruct (baseOff + p.size) 1 [(baseOff, .prim p)]).layoutSize =
        baseOff + p.size := by
    simp [StructuralLayout.layoutSize, alignUp]
  have hnotgt :
      ¬ (StructuralLayout.placedStruct (baseOff + p.size) 1 [(baseOff, .prim p)]).layoutSize > 16 := by
    omega
  have hc0 : (decide (baseOff < 0 * 8 + 8) && decide (0 * 8 < baseOff + p.size)) = true := by
    simp; omega
  have hc1 : (decide (baseOff < 1 * 8 + 8) && decide (1 * 8 < baseOff + p.size)) = true := by
    simp; omega
  unfold classifyLayoutEightbytes classifyLayoutEightbytesOpt
  simp only [hnotgt, ↓reduceIte, StructuralLayout.classifyEbAt, classifyPlacedEbAt, Nat.zero_add,
    hc0, hc1]
  rfl

/-- Concrete witness suite for packed fields crossing an 8-byte boundary
(`u16@7`, `u32@6`, `f32@6`, `f64@4`, `u64@1`) under both `sysvAmd64` and `win64Msvc`. -/
theorem witness_packed_cross_8b_suite :
    let sU16 := StructuralLayout.placedStruct 9 1 [(7, .prim .u16)]
    let sU32 := StructuralLayout.placedStruct 10 1 [(6, .prim .u32)]
    let sF32 := StructuralLayout.placedStruct 10 1 [(6, .prim .f32)]
    let sF64 := StructuralLayout.placedStruct 12 1 [(4, .prim .f64)]
    let sU64 := StructuralLayout.placedStruct 9 1 [(1, .prim .u64)]
    classifyLayoutEightbytes sU16 = (.integer, .integer) ∧
    classifyLayoutEightbytes sU32 = (.integer, .integer) ∧
    classifyLayoutEightbytes sF32 = (.sse, .sse) ∧
    classifyLayoutEightbytes sF64 = (.sse, .sse) ∧
    classifyLayoutEightbytes sU64 = (.integer, .integer) ∧
    (classifyCall .sysvAmd64 .externC false (structuralToTypeLayout sF64)
      [structuralToTypeLayout sF64]).args = [.inTwoRegs (.xmm .xmm0) (.xmm .xmm1)] ∧
    (classifyCall .win64Msvc .externC false (structuralToTypeLayout sF64)
      [structuralToTypeLayout sF64]).ret = .retSret .rcx ∧
    (classifyCall .sysvAmd64 .externC false (structuralToTypeLayout sU32)
      [structuralToTypeLayout sU32]).args = [.inTwoRegs (.gpr .rdi) (.gpr .rsi)] ∧
    (classifyCall .win64Msvc .externC false (structuralToTypeLayout sU32)
      [structuralToTypeLayout sU32]).ret = .retSret .rcx := by
  decide

/-- **`i128` / `u128` totality on SysV AMD64**:
always passed in two GPRs when `st.nextInt + 2 ≤ 6`, else spilled atomically as 16B on stack. -/
theorem sysv_i128_arg_total (linkage : LinkageKind) (isVariadic : Bool) (st : AbiState) :
    (st.nextInt + 2 ≤ 6 →
      classifyArg .sysvAmd64 linkage isVariadic st tyI128 =
        (.inTwoRegs (.gpr (sysvGpr st.nextInt)) (.gpr (sysvGpr (st.nextInt + 1))),
          { st with nextInt := st.nextInt + 2 })) ∧
    (¬ st.nextInt + 2 ≤ 6 →
      classifyArg .sysvAmd64 linkage isVariadic st tyI128 =
        (.byValStack st.outStackBytes 16, { st with outStackBytes := st.outStackBytes + 16 })) := by
  have hne : (FermixFormal.NativeX86Lowering.EightbyteClass.integer ==
      FermixFormal.NativeX86Lowering.EightbyteClass.memory) = false := rfl
  constructor
  · intro hfit; simp [classifyArg, tyI128, classifySysvTwoEightbytes, hfit, hne]
  · intro hno; simp [classifyArg, tyI128, classifySysvTwoEightbytes, hno, hne, stackSlotSize]

/-- **`i128` / `u128` return on SysV AMD64**: always `RAX:RDX`. -/
theorem sysv_i128_return :
    classifyReturn .sysvAmd64 tyI128 = .retInTwoRegs (.gpr .rax) (.gpr .rdx) ∧
    classifyReturn .sysvAmd64 tyU128 = .retInTwoRegs (.gpr .rax) (.gpr .rdx) :=
  ⟨rfl, rfl⟩

/-- **`i128` / `u128` totality on Win64/MSVC**:
always passed by hidden pointer (`byPtrInReg` or `byPtrOnStack`) and returned via `sret` `RCX`. -/
theorem win64_i128_arg_and_return_total (linkage : LinkageKind) (isVariadic : Bool) (st : AbiState) :
    classifyReturn .win64Msvc tyI128 = .retSret .rcx ∧
    (st.nextSlot < 4 →
      classifyArg .win64Msvc linkage isVariadic st tyI128 =
        (.byPtrInReg (win64Gpr st.nextSlot), { st with nextSlot := st.nextSlot + 1 })) ∧
    (¬ st.nextSlot < 4 →
      classifyArg .win64Msvc linkage isVariadic st tyI128 =
        (.byPtrOnStack st.outStackBytes,
          { st with nextSlot := st.nextSlot + 1, outStackBytes := st.outStackBytes + 8 })) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hlt; simp [classifyArg, tyI128, win64AggByValueSize, hlt]
  · intro hge; simp [classifyArg, tyI128, win64AggByValueSize, hge]

/-- `tyI128` and `tyU128` are `AbiLayoutEquiv` to `tyPairVal` (16B, align 8 vs align 16)
and therefore classify identically on both SysV AMD64 and Win64/MSVC. -/
theorem i128_u128_layoutEquiv_pairVal :
    AbiLayoutEquiv tyI128 tyPairVal ∧
    AbiLayoutEquiv tyU128 tyPairVal ∧
    classifyCall .sysvAmd64 .externC false tyI128 [tyU128] =
      classifyCall .sysvAmd64 .externC false tyPairVal [tyPairVal] ∧
    classifyCall .win64Msvc .externC false tyI128 [tyU128] =
      classifyCall .win64Msvc .externC false tyPairVal [tyPairVal] := by
  have hi : AbiLayoutEquiv tyI128 tyPairVal := ⟨rfl, ⟨rfl, rfl⟩⟩
  have hu : AbiLayoutEquiv tyU128 tyPairVal := ⟨rfl, ⟨rfl, rfl⟩⟩
  refine ⟨hi, hu, ?_, ?_⟩
  · exact classifyCall_sysv_layoutEquiv .externC false hi (ListRel.cons hu .nil)
  · exact classifyCall_win64_layoutEquiv .externC false hi (ListRel.cons hu .nil)

/-- Concrete `i128` / `u128` witness under SysV AMD64 and Win64/MSVC (including SysV atomic spill
when only 1 GPR slot remains: `5` `i64`s followed by `i128` spills whole 16B to stack offset 0). -/
theorem witness_i128_u128_sysv_vs_win64 :
    (classifyCall .sysvAmd64 .externC false tyI128 [tyI128, tyU128]).args =
      [.inTwoRegs (.gpr .rdi) (.gpr .rsi), .inTwoRegs (.gpr .rdx) (.gpr .rcx)] ∧
    (classifyCall .sysvAmd64 .externC false (.intScalar 8)
      (List.replicate 5 (.intScalar 8) ++ [tyI128])).args.getLast? =
      some (.byValStack 0 16) ∧
    (classifyCall .win64Msvc .externC false tyI128 [tyU128]).ret = .retSret .rcx ∧
    (classifyCall .win64Msvc .externC false tyI128 [tyU128]).args = [.byPtrInReg .rdx] := by
  decide

/-! ## Canonical Primitive Type SSOT (`ABI_PRIM_*` ↔ `FC2_PRIM_*`, codes `0..16`)

Formalizes the canonical 17-code primitive tag table shared by `fcore_v2.fmx` and `abi_ir.fmx`
(`fermix-lang/fermix#1227`, `fermix-lang/fermix#1268`), ensuring exact round-trip bijection,
fail-closed out-of-range guards, signed/unsigned and int/float disjointness, and partition laws.
-/

/-- Canonical primitive type tags shared across `ABI_PRIM_*` and `FC2_PRIM_*` (codes `0..16`). -/
inductive CanonicalPrimTag where
  | void  -- 0
  | bool  -- 1
  | i8    -- 2
  | i16   -- 3
  | i32   -- 4
  | i64   -- 5
  | u8    -- 6
  | u16   -- 7
  | u32   -- 8
  | u64     -- 9
  | isize   -- 10
  | usize   -- 11
  | f32     -- 12
  | f64     -- 13
  | str     -- 14
  | closure -- 15
  | cstr    -- 16
  deriving DecidableEq, Repr, BEq

namespace CanonicalPrimTag

/-- Canonical integer code (`0..16`) matching `FC2_PRIM_VOID=0 .. FC2_PRIM_CSTR=16`. -/
def toCode : CanonicalPrimTag → Int
  | .void    => 0
  | .bool    => 1
  | .i8      => 2
  | .i16     => 3
  | .i32     => 4
  | .i64     => 5
  | .u8      => 6
  | .u16     => 7
  | .u32     => 8
  | .u64     => 9
  | .isize   => 10
  | .usize   => 11
  | .f32     => 12
  | .f64     => 13
  | .str     => 14
  | .closure => 15
  | .cstr    => 16

/-- Fail-closed partial decoder from canonical integer code (`0..16`) to `CanonicalPrimTag`. -/
def ofCode (c : Int) : Option CanonicalPrimTag :=
  match c with
  | 0  => some .void
  | 1  => some .bool
  | 2  => some .i8
  | 3  => some .i16
  | 4  => some .i32
  | 5  => some .i64
  | 6  => some .u8
  | 7  => some .u16
  | 8  => some .u32
  | 9  => some .u64
  | 10 => some .isize
  | 11 => some .usize
  | 12 => some .f32
  | 13 => some .f64
  | 14 => some .str
  | 15 => some .closure
  | 16 => some .cstr
  | _  => none

/-- All 17 canonical primitive tags in ascending code order (`0..16`). -/
def allTags : List CanonicalPrimTag :=
  [.void, .bool, .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64,
   .isize, .usize, .f32, .f64, .str, .closure, .cstr]

end CanonicalPrimTag

/-- Signed integer primitive predicate (`i8`, `i16`, `i32`, `i64`, `isize`, i.e. codes `{2, 3, 4, 5, 10}`). -/
def fc2PrimIsSigned (c : Int) : Bool :=
  (c >= 2 && c <= 5) || c == 10

/-- Unsigned integer primitive predicate (`u8`, `u16`, `u32`, `u64`, `usize`, i.e. codes `{6, 7, 8, 9, 11}`). -/
def fc2PrimIsUnsigned (c : Int) : Bool :=
  (c >= 6 && c <= 9) || c == 11

/-- Integer primitive predicate (`i8..i64`, `u8..u64`, `isize`, `usize`, i.e. codes `2..11`). -/
def fc2PrimIsInt (c : Int) : Bool :=
  c >= 2 && c <= 11

/-- Floating-point primitive predicate (`f32`, `f64`, i.e. codes `12..13`). -/
def fc2PrimIsFloat (c : Int) : Bool :=
  c == 12 || c == 13

/-- Numeric primitive predicate (integers and floats, i.e. codes `2..13`). -/
def fc2PrimIsNumeric (c : Int) : Bool :=
  c >= 2 && c <= 13

/-- Valid canonical primitive code predicate (`0..16`). -/
def fc2PrimIsValid (c : Int) : Bool :=
  c >= 0 && c <= 16

/-- Canonical bit-width for primitive codes (`isize`/`usize` modeled as 64-bit on LP64/LLP64/AAPCS64;
`void`/`str`/`closure`/`cstr` and OOB codes return `0`). -/
def fc2PrimBitWidth (c : Int) : Nat :=
  match c with
  | 1  => 1
  | 2  => 8
  | 3  => 16
  | 4  => 32
  | 5  => 64
  | 6  => 8
  | 7  => 16
  | 8  => 32
  | 9  => 64
  | 10 => 64
  | 11 => 64
  | 12 => 32
  | 13 => 64
  | _  => 0

/-! ### Round-Trip Bijection Theorems -/

/-- Encoding then decoding any `CanonicalPrimTag` recovers the exact tag. -/
theorem canonicalPrim_ofCode_toCode (t : CanonicalPrimTag) :
    CanonicalPrimTag.ofCode t.toCode = some t := by
  cases t <;> rfl

/-- Decoding a code `c` to `t` implies `t.toCode = c`. -/
theorem canonicalPrim_toCode_ofCode {c : Int} {t : CanonicalPrimTag}
    (h : CanonicalPrimTag.ofCode c = some t) :
    t.toCode = c := by
  unfold CanonicalPrimTag.ofCode at h
  split at h <;> cases h <;> rfl

/-- `toCode` is strictly injective across all 17 canonical tags. -/
theorem canonicalPrim_toCode_injective {a b : CanonicalPrimTag}
    (h : a.toCode = b.toCode) : a = b := by
  have ha := canonicalPrim_ofCode_toCode a
  have hb := canonicalPrim_ofCode_toCode b
  rw [h] at ha
  rw [ha] at hb
  cases hb
  rfl

/-- `toCode` always lies within the canonical closed interval `[0, 16]`. -/
theorem canonicalPrim_toCode_bounds (t : CanonicalPrimTag) :
    0 ≤ t.toCode ∧ t.toCode ≤ 16 := by
  cases t <;> decide

/-! ### Fail-Closed Out-of-Range Guards -/

/-- Any integer code outside `[0, 16]` fails closed to `none`. -/
theorem canonicalPrim_ofCode_oob {c : Int} (h : c < 0 ∨ c > 16) :
    CanonicalPrimTag.ofCode c = none := by
  unfold CanonicalPrimTag.ofCode
  split <;> try rfl
  all_goals omega

/-- Every classification predicate returns `false` on any out-of-range code (`c < 0 ∨ c > 16`). -/
theorem fc2Prim_predicates_oob {c : Int} (h : c < 0 ∨ c > 16) :
    fc2PrimIsSigned c = false ∧
    fc2PrimIsUnsigned c = false ∧
    fc2PrimIsInt c = false ∧
    fc2PrimIsFloat c = false ∧
    fc2PrimIsNumeric c = false ∧
    fc2PrimIsValid c = false := by
  unfold fc2PrimIsSigned fc2PrimIsUnsigned fc2PrimIsInt fc2PrimIsFloat
    fc2PrimIsNumeric fc2PrimIsValid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- `fc2PrimBitWidth` returns `0` on any out-of-range code (`c < 0 ∨ c > 16`). -/
theorem fc2PrimBitWidth_oob {c : Int} (h : c < 0 ∨ c > 16) :
    fc2PrimBitWidth c = 0 := by
  unfold fc2PrimBitWidth
  split <;> try rfl
  all_goals omega

/-! ### Disjointness & Partition Laws -/

/-- Signed and unsigned primitive predicates are strictly disjoint. -/
theorem fc2Prim_signed_unsigned_disjoint (c : Int) (h : fc2PrimIsSigned c = true) :
    fc2PrimIsUnsigned c = false := by
  unfold fc2PrimIsSigned at h
  unfold fc2PrimIsUnsigned
  simp at h ⊢
  omega

/-- `fc2PrimIsInt` partitions exactly into signed or unsigned primitive tags. -/
theorem fc2Prim_int_eq_signed_or_unsigned (c : Int) :
    fc2PrimIsInt c = (fc2PrimIsSigned c || fc2PrimIsUnsigned c) := by
  unfold fc2PrimIsInt fc2PrimIsSigned fc2PrimIsUnsigned
  apply Bool.eq_iff_iff.mpr
  simp
  omega

/-- Integer and floating-point primitive predicates are strictly disjoint. -/
theorem fc2Prim_int_float_disjoint (c : Int) (h : fc2PrimIsInt c = true) :
    fc2PrimIsFloat c = false := by
  unfold fc2PrimIsInt at h
  unfold fc2PrimIsFloat
  simp at h ⊢
  omega

/-- `fc2PrimIsNumeric` partitions exactly into integer or floating-point primitive tags. -/
theorem fc2Prim_numeric_eq_int_or_float (c : Int) :
    fc2PrimIsNumeric c = (fc2PrimIsInt c || fc2PrimIsFloat c) := by
  unfold fc2PrimIsNumeric fc2PrimIsInt fc2PrimIsFloat
  apply Bool.eq_iff_iff.mpr
  simp
  omega

/-- `fc2PrimIsValid` holds iff `0 ≤ c ≤ 16`. -/
theorem fc2Prim_valid_iff_range (c : Int) :
    fc2PrimIsValid c = true ↔ 0 ≤ c ∧ c ≤ 16 := by
  unfold fc2PrimIsValid
  simp

/-- Every canonical `CanonicalPrimTag` encodes to a valid code (`fc2PrimIsValid = true`). -/
theorem fc2Prim_valid_of_toCode (t : CanonicalPrimTag) :
    fc2PrimIsValid t.toCode = true := by
  cases t <;> rfl

/-- Every numeric code is a valid canonical primitive code. -/
theorem fc2Prim_valid_of_numeric (c : Int) (h : fc2PrimIsNumeric c = true) :
    fc2PrimIsValid c = true := by
  unfold fc2PrimIsNumeric at h
  unfold fc2PrimIsValid
  simp at h ⊢
  omega

/-- Every valid code decodes to some `CanonicalPrimTag` (`isSome = true`). -/
theorem canonicalPrim_ofCode_isSome_of_valid {c : Int} (h : fc2PrimIsValid c = true) :
    (CanonicalPrimTag.ofCode c).isSome = true := by
  rw [fc2Prim_valid_iff_range] at h
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨
      c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### Kernel-Checked `decide` Witnesses (`0..16` and OOB Sentinels `-1`, `17`, `99`) -/

/-- Exact 17-entry code table and round-trip witness across all canonical primitives `0..16`. -/
theorem witness_canonicalPrim_all17_roundtrip :
    CanonicalPrimTag.allTags.length = 17 ∧
    CanonicalPrimTag.allTags.map CanonicalPrimTag.toCode =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ∧
    CanonicalPrimTag.allTags.all (fun t => CanonicalPrimTag.ofCode t.toCode == some t) = true ∧
    CanonicalPrimTag.allTags.all (fun t => fc2PrimIsValid t.toCode) = true := by
  decide

/-- Classification witness covering all 17 canonical codes (`0..16`). -/
theorem witness_fc2Prim_classifications_0_to_16 :
    ((List.range 17).map Int.ofNat).filter fc2PrimIsSigned = [2, 3, 4, 5, 10] ∧
    ((List.range 17).map Int.ofNat).filter fc2PrimIsUnsigned = [6, 7, 8, 9, 11] ∧
    ((List.range 17).map Int.ofNat).filter fc2PrimIsInt = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ∧
    ((List.range 17).map Int.ofNat).filter fc2PrimIsFloat = [12, 13] ∧
    ((List.range 17).map Int.ofNat).filter fc2PrimIsNumeric =
      [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ∧
    ((List.range 17).map Int.ofNat).map fc2PrimBitWidth =
      [0, 1, 8, 16, 32, 64, 8, 16, 32, 64, 64, 64, 32, 64, 0, 0, 0] := by
  decide

/-- Out-of-range sentinel witness (`-1`, `17`, `99`): fail-closed to `none`, all predicates `false`,
bit-width `0`. -/
theorem witness_fc2Prim_oob_sentinels :
    let sentinels : List Int := [-1, 17, 99]
    sentinels.all (fun c =>
      CanonicalPrimTag.ofCode c == none &&
      !fc2PrimIsSigned c &&
      !fc2PrimIsUnsigned c &&
      !fc2PrimIsInt c &&
      !fc2PrimIsFloat c &&
      !fc2PrimIsNumeric c &&
      !fc2PrimIsValid c &&
      fc2PrimBitWidth c == 0) = true := by
  decide

/-! ## Read-Only ABI IR Projection Views & Fail-Closed OOB Soundness

Pure-kernel Lean 4 formalization of the five read-only ABI IR projection views from
`bootstrap/stage1/src/abi_ir.fmx` (`AbiDeclView`, `AbiFnView`, `AbiParamView`,
`AbiStructView`, `AbiEnumView`), promoting them from Tier 2 structural tracking to
Tier 1 Lean-proved views in `scripts/ir_contract_snapshot.json`:
1. Exact field-for-field and sentinel-for-sentinel correspondence with `abi_ir.fmx`.
2. Bounds-checked projection soundness: `view.valid = true ↔ idx < table.length`.
3. In-bounds projections match `idx` and every underlying table entry field verbatim.
4. Out-of-bounds handles fail closed with `valid = false` and exact Stage-1 sentinels.
5. Kernel-checked `decide` witnesses for valid projections and OOB fail-closed behavior.

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

/-- Underlying declaration-table entry stored in `abi_ir.fmx` (`decls`). -/
structure AbiDeclEntry where
  kind : Int
  a : Int
  b : Int
  c : Int
  deriving Repr, DecidableEq

/-- Underlying function-table entry stored in `abi_ir.fmx` (`fns`). -/
structure AbiFnEntry where
  flags : Int
  name_pos : Int
  first_param : Int
  param_count : Int
  has_ret : Int
  ret_tid : Int
  ret_ok_pos : Int
  ret_err_pos : Int
  deriving Repr, DecidableEq

/-- Underlying parameter-table entry stored in `abi_ir.fmx` (`params`). -/
structure AbiParamEntry where
  is_inout : Int
  name_pos : Int
  tid : Int
  mode : Int
  deriving Repr, DecidableEq

/-- Underlying struct-table entry stored in `abi_ir.fmx` (`structs`). -/
structure AbiStructEntry where
  flags : Int
  name_pos : Int
  first_field : Int
  field_count : Int
  deriving Repr, DecidableEq

/-- Underlying enum-table entry stored in `abi_ir.fmx` (`enums`). -/
structure AbiEnumEntry where
  flags : Int
  name_pos : Int
  first_variant : Int
  variant_count : Int
  deriving Repr, DecidableEq

/-- Read-only projected view over an `AbiDeclEntry` (`abi_ir.fmx` `AbiDeclView`). -/
structure AbiDeclView where
  valid : Bool
  idx : Int
  kind : Int
  a : Int
  b : Int
  c : Int
  deriving Repr, DecidableEq

/-- Read-only projected view over an `AbiFnEntry` (`abi_ir.fmx` `AbiFnView`). -/
structure AbiFnView where
  valid : Bool
  idx : Int
  flags : Int
  name_pos : Int
  first_param : Int
  param_count : Int
  has_ret : Int
  ret_tid : Int
  ret_ok_pos : Int
  ret_err_pos : Int
  deriving Repr, DecidableEq

/-- Read-only projected view over an `AbiParamEntry` (`abi_ir.fmx` `AbiParamView`). -/
structure AbiParamView where
  valid : Bool
  idx : Int
  is_inout : Int
  name_pos : Int
  tid : Int
  mode : Int
  deriving Repr, DecidableEq

/-- Read-only projected view over an `AbiStructEntry` (`abi_ir.fmx` `AbiStructView`). -/
structure AbiStructView where
  valid : Bool
  idx : Int
  flags : Int
  name_pos : Int
  first_field : Int
  field_count : Int
  deriving Repr, DecidableEq

/-- Read-only projected view over an `AbiEnumEntry` (`abi_ir.fmx` `AbiEnumView`). -/
structure AbiEnumView where
  valid : Bool
  idx : Int
  flags : Int
  name_pos : Int
  first_variant : Int
  variant_count : Int
  deriving Repr, DecidableEq

/-- Fail-closed sentinel `AbiDeclView` returned for out-of-bounds declaration handles. -/
def abiDeclViewOob : AbiDeclView :=
  { valid := false
    idx := -1
    kind := -1
    a := -1
    b := -1
    c := -1 }

/-- Fail-closed sentinel `AbiFnView` returned for out-of-bounds function handles. -/
def abiFnViewOob : AbiFnView :=
  { valid := false
    idx := -1
    flags := 0
    name_pos := -1
    first_param := -1
    param_count := 0
    has_ret := 0
    ret_tid := -1
    ret_ok_pos := -1
    ret_err_pos := -1 }

/-- Fail-closed sentinel `AbiParamView` returned for out-of-bounds parameter handles. -/
def abiParamViewOob : AbiParamView :=
  { valid := false
    idx := -1
    is_inout := 0
    name_pos := -1
    tid := -1
    mode := 0 }

/-- Fail-closed sentinel `AbiStructView` returned for out-of-bounds struct handles. -/
def abiStructViewOob : AbiStructView :=
  { valid := false
    idx := -1
    flags := 0
    name_pos := -1
    first_field := -1
    field_count := 0 }

/-- Fail-closed sentinel `AbiEnumView` returned for out-of-bounds enum handles. -/
def abiEnumViewOob : AbiEnumView :=
  { valid := false
    idx := -1
    flags := 0
    name_pos := -1
    first_variant := -1
    variant_count := 0 }

/-- Abstract ABI IR arena storing the five read-only tables projected by `Abi*View`. -/
structure AbiIrArena where
  decls : List AbiDeclEntry
  fns : List AbiFnEntry
  params : List AbiParamEntry
  structs : List AbiStructEntry
  enums : List AbiEnumEntry
  deriving Repr, DecidableEq

/-- Bounds-checked read-only projection into the `decls` table (`abi_decl_view`). -/
def projectAbiDeclView (arena : AbiIrArena) (idx : Nat) : AbiDeclView :=
  if h : idx < arena.decls.length then
    let e := arena.decls[idx]
    { valid := true
      idx := Int.ofNat idx
      kind := e.kind
      a := e.a
      b := e.b
      c := e.c }
  else
    abiDeclViewOob

/-- Bounds-checked read-only projection into the `fns` table (`abi_fn_view`). -/
def projectAbiFnView (arena : AbiIrArena) (idx : Nat) : AbiFnView :=
  if h : idx < arena.fns.length then
    let e := arena.fns[idx]
    { valid := true
      idx := Int.ofNat idx
      flags := e.flags
      name_pos := e.name_pos
      first_param := e.first_param
      param_count := e.param_count
      has_ret := e.has_ret
      ret_tid := e.ret_tid
      ret_ok_pos := e.ret_ok_pos
      ret_err_pos := e.ret_err_pos }
  else
    abiFnViewOob

/-- Bounds-checked read-only projection into the `params` table (`abi_param_view`). -/
def projectAbiParamView (arena : AbiIrArena) (idx : Nat) : AbiParamView :=
  if h : idx < arena.params.length then
    let e := arena.params[idx]
    { valid := true
      idx := Int.ofNat idx
      is_inout := e.is_inout
      name_pos := e.name_pos
      tid := e.tid
      mode := e.mode }
  else
    abiParamViewOob

/-- Bounds-checked read-only projection into the `structs` table (`abi_struct_view`). -/
def projectAbiStructView (arena : AbiIrArena) (idx : Nat) : AbiStructView :=
  if h : idx < arena.structs.length then
    let e := arena.structs[idx]
    { valid := true
      idx := Int.ofNat idx
      flags := e.flags
      name_pos := e.name_pos
      first_field := e.first_field
      field_count := e.field_count }
  else
    abiStructViewOob

/-- Bounds-checked read-only projection into the `enums` table (`abi_enum_view`). -/
def projectAbiEnumView (arena : AbiIrArena) (idx : Nat) : AbiEnumView :=
  if h : idx < arena.enums.length then
    let e := arena.enums[idx]
    { valid := true
      idx := Int.ofNat idx
      flags := e.flags
      name_pos := e.name_pos
      first_variant := e.first_variant
      variant_count := e.variant_count }
  else
    abiEnumViewOob

/-! ### Bounds-Checked Projection Soundness Theorems (`Abi*View`) -/

/-- `projectAbiDeclView` is valid iff `idx < arena.decls.length`. -/
theorem projectAbiDeclView_valid_iff (arena : AbiIrArena) (idx : Nat) :
    (projectAbiDeclView arena idx).valid = true ↔ idx < arena.decls.length := by
  unfold projectAbiDeclView
  by_cases h : idx < arena.decls.length
  · simp [h]
  · simp [h, abiDeclViewOob]

/-- `projectAbiFnView` is valid iff `idx < arena.fns.length`. -/
theorem projectAbiFnView_valid_iff (arena : AbiIrArena) (idx : Nat) :
    (projectAbiFnView arena idx).valid = true ↔ idx < arena.fns.length := by
  unfold projectAbiFnView
  by_cases h : idx < arena.fns.length
  · simp [h]
  · simp [h, abiFnViewOob]

/-- `projectAbiParamView` is valid iff `idx < arena.params.length`. -/
theorem projectAbiParamView_valid_iff (arena : AbiIrArena) (idx : Nat) :
    (projectAbiParamView arena idx).valid = true ↔ idx < arena.params.length := by
  unfold projectAbiParamView
  by_cases h : idx < arena.params.length
  · simp [h]
  · simp [h, abiParamViewOob]

/-- `projectAbiStructView` is valid iff `idx < arena.structs.length`. -/
theorem projectAbiStructView_valid_iff (arena : AbiIrArena) (idx : Nat) :
    (projectAbiStructView arena idx).valid = true ↔ idx < arena.structs.length := by
  unfold projectAbiStructView
  by_cases h : idx < arena.structs.length
  · simp [h]
  · simp [h, abiStructViewOob]

/-- `projectAbiEnumView` is valid iff `idx < arena.enums.length`. -/
theorem projectAbiEnumView_valid_iff (arena : AbiIrArena) (idx : Nat) :
    (projectAbiEnumView arena idx).valid = true ↔ idx < arena.enums.length := by
  unfold projectAbiEnumView
  by_cases h : idx < arena.enums.length
  · simp [h]
  · simp [h, abiEnumViewOob]

/-- In-bounds `projectAbiDeclView` matches `idx` and every field of `arena.decls[idx]`. -/
theorem abiDeclView_in_bounds_valid (arena : AbiIrArena) (idx : Nat)
    (h : idx < arena.decls.length) :
    let v := projectAbiDeclView arena idx
    let e := arena.decls[idx]
    v.valid = true ∧
    v.idx = Int.ofNat idx ∧
    v.kind = e.kind ∧
    v.a = e.a ∧
    v.b = e.b ∧
    v.c = e.c := by
  simp [projectAbiDeclView, h]

/-- In-bounds `projectAbiFnView` matches `idx` and every field of `arena.fns[idx]`. -/
theorem abiFnView_in_bounds_valid (arena : AbiIrArena) (idx : Nat)
    (h : idx < arena.fns.length) :
    let v := projectAbiFnView arena idx
    let e := arena.fns[idx]
    v.valid = true ∧
    v.idx = Int.ofNat idx ∧
    v.flags = e.flags ∧
    v.name_pos = e.name_pos ∧
    v.first_param = e.first_param ∧
    v.param_count = e.param_count ∧
    v.has_ret = e.has_ret ∧
    v.ret_tid = e.ret_tid ∧
    v.ret_ok_pos = e.ret_ok_pos ∧
    v.ret_err_pos = e.ret_err_pos := by
  simp [projectAbiFnView, h]

/-- In-bounds `projectAbiParamView` matches `idx` and every field of `arena.params[idx]`. -/
theorem abiParamView_in_bounds_valid (arena : AbiIrArena) (idx : Nat)
    (h : idx < arena.params.length) :
    let v := projectAbiParamView arena idx
    let e := arena.params[idx]
    v.valid = true ∧
    v.idx = Int.ofNat idx ∧
    v.is_inout = e.is_inout ∧
    v.name_pos = e.name_pos ∧
    v.tid = e.tid ∧
    v.mode = e.mode := by
  simp [projectAbiParamView, h]

/-- In-bounds `projectAbiStructView` matches `idx` and every field of `arena.structs[idx]`. -/
theorem abiStructView_in_bounds_valid (arena : AbiIrArena) (idx : Nat)
    (h : idx < arena.structs.length) :
    let v := projectAbiStructView arena idx
    let e := arena.structs[idx]
    v.valid = true ∧
    v.idx = Int.ofNat idx ∧
    v.flags = e.flags ∧
    v.name_pos = e.name_pos ∧
    v.first_field = e.first_field ∧
    v.field_count = e.field_count := by
  simp [projectAbiStructView, h]

/-- In-bounds `projectAbiEnumView` matches `idx` and every field of `arena.enums[idx]`. -/
theorem abiEnumView_in_bounds_valid (arena : AbiIrArena) (idx : Nat)
    (h : idx < arena.enums.length) :
    let v := projectAbiEnumView arena idx
    let e := arena.enums[idx]
    v.valid = true ∧
    v.idx = Int.ofNat idx ∧
    v.flags = e.flags ∧
    v.name_pos = e.name_pos ∧
    v.first_variant = e.first_variant ∧
    v.variant_count = e.variant_count := by
  simp [projectAbiEnumView, h]

/-- Out-of-bounds `projectAbiDeclView` fails closed with `abiDeclViewOob`. -/
theorem abiDeclView_oob_fail_closed (arena : AbiIrArena) (idx : Nat)
    (h : ¬ idx < arena.decls.length) :
    projectAbiDeclView arena idx = abiDeclViewOob := by
  simp [projectAbiDeclView, h]

/-- Out-of-bounds `projectAbiFnView` fails closed with `abiFnViewOob`. -/
theorem abiFnView_oob_fail_closed (arena : AbiIrArena) (idx : Nat)
    (h : ¬ idx < arena.fns.length) :
    projectAbiFnView arena idx = abiFnViewOob := by
  simp [projectAbiFnView, h]

/-- Out-of-bounds `projectAbiParamView` fails closed with `abiParamViewOob`. -/
theorem abiParamView_oob_fail_closed (arena : AbiIrArena) (idx : Nat)
    (h : ¬ idx < arena.params.length) :
    projectAbiParamView arena idx = abiParamViewOob := by
  simp [projectAbiParamView, h]

/-- Out-of-bounds `projectAbiStructView` fails closed with `abiStructViewOob`. -/
theorem abiStructView_oob_fail_closed (arena : AbiIrArena) (idx : Nat)
    (h : ¬ idx < arena.structs.length) :
    projectAbiStructView arena idx = abiStructViewOob := by
  simp [projectAbiStructView, h]

/-- Out-of-bounds `projectAbiEnumView` fails closed with `abiEnumViewOob`. -/
theorem abiEnumView_oob_fail_closed (arena : AbiIrArena) (idx : Nat)
    (h : ¬ idx < arena.enums.length) :
    projectAbiEnumView arena idx = abiEnumViewOob := by
  simp [projectAbiEnumView, h]

/-! ### Kernel-Checked `decide` Witnesses (`Abi*View`) -/

private def sampleAbiArena : AbiIrArena :=
  { decls := [{ kind := 1, a := 10, b := 20, c := 30 }]
    fns := [{ flags := 2
              name_pos := 4
              first_param := 0
              param_count := 1
              has_ret := 1
              ret_tid := 5
              ret_ok_pos := 12
              ret_err_pos := -1 }]
    params := [{ is_inout := 0, name_pos := 8, tid := 5, mode := 1 }]
    structs := [{ flags := 1, name_pos := 16, first_field := 0, field_count := 2 }]
    enums := [{ flags := 0, name_pos := 24, first_variant := 0, variant_count := 3 }] }

/-- Witness: all 5 `Abi*View` in-bounds projections return `valid = true` and exact entry fields. -/
theorem witness_abi_views_in_bounds_valid :
    projectAbiDeclView sampleAbiArena 0 =
      { valid := true, idx := 0, kind := 1, a := 10, b := 20, c := 30 } ∧
    projectAbiFnView sampleAbiArena 0 =
      { valid := true
        idx := 0
        flags := 2
        name_pos := 4
        first_param := 0
        param_count := 1
        has_ret := 1
        ret_tid := 5
        ret_ok_pos := 12
        ret_err_pos := -1 } ∧
    projectAbiParamView sampleAbiArena 0 =
      { valid := true, idx := 0, is_inout := 0, name_pos := 8, tid := 5, mode := 1 } ∧
    projectAbiStructView sampleAbiArena 0 =
      { valid := true, idx := 0, flags := 1, name_pos := 16, first_field := 0, field_count := 2 } ∧
    projectAbiEnumView sampleAbiArena 0 =
      { valid := true, idx := 0, flags := 0, name_pos := 24, first_variant := 0, variant_count := 3 } := by
  decide

/-- Witness: all 5 `Abi*View` out-of-bounds projections fail closed to their exact Stage-1 sentinels. -/
theorem witness_abi_views_oob_fail_closed :
    projectAbiDeclView sampleAbiArena 1 = abiDeclViewOob ∧
    projectAbiFnView sampleAbiArena 1 = abiFnViewOob ∧
    projectAbiParamView sampleAbiArena 1 = abiParamViewOob ∧
    projectAbiStructView sampleAbiArena 1 = abiStructViewOob ∧
    projectAbiEnumView sampleAbiArena 1 = abiEnumViewOob := by
  decide

end FermixFormal.AbiClassifier
