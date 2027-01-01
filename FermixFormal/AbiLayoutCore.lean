/-!
# `FermixFormal.AbiLayoutCore` — Thin ISA-Agnostic ABI Layout & Call-Plan Core

Pure-kernel, zero-import, zero-axiom, strictly ISA-agnostic foundation for Fermix ABI 1.0
calling-convention classifiers.

Deliberately contains **no** architecture-specific register types (`GprReg`, `XmmReg`,
`AapcsGpr`, `AapcsVec`, etc.) and **no** SysV eightbyte classification annotations.
Target backends (`FermixFormal.AbiClassifier` for SysV AMD64 / Win64, and future independent
`AbiAapcs64` / `AbiRv64` / `AbiWasm32` modules) import and specialize this core.

Provides:
1. `LinkageKind`: `internalStatic` vs `externC` calling boundary linkage.
2. `alignUp`, `alignedStride`, `stackSlotSize` and their arithmetic laws.
3. `TypeLayout`: minimal ISA-agnostic type-layout algebra (`voidTy`, `intScalar`,
   `floatScalar`, `structAgg`, `arrayAgg`, `sliceAgg`, `hfaAgg`), `byteSize`, and `isZst`.
4. `LayoutEquiv`: alignment-insensitive ABI layout equivalence relation with
   `refl`, `symm`, `trans`, and preservation of `byteSize`, `isZst`, and `stackSlotSize`.
5. Parameterized abstract call-plan boundary: `PhysLoc Reg`, `AbstractRetLoc Reg`,
   `AbstractCallPlan Target Reg`, and `AbiContract Target Reg`.
-/

namespace FermixFormal.AbiLayoutCore

/-! ## 1. Calling Boundary Linkage -/

/-- Calling boundary linkage: internal static Fermix function vs C ABI (`extern "C"` / `export "C"`). -/
inductive LinkageKind where
  | internalStatic
  | externC
  deriving DecidableEq, Repr, BEq

/-! ## 2. Alignment, Stride, and Stack-Slot Rounding -/

/-- Round `offset` up to the next multiple of `align` (returns `offset` when `align = 0`). -/
def alignUp (offset align : Nat) : Nat :=
  if align == 0 then offset
  else ((offset + align - 1) / align) * align

/-- ABI element stride for a type of byte size `size` and alignment `align`. -/
def alignedStride (size align : Nat) : Nat :=
  alignUp size align

/-- Round a stack slot size up to a positive multiple of 8 bytes. -/
def stackSlotSize (sz : Nat) : Nat :=
  if sz == 0 then 8 else ((sz + 7) / 8) * 8

theorem alignUp_ge (offset align : Nat) : offset ≤ alignUp offset align := by
  unfold alignUp
  by_cases h0 : align = 0
  · simp [h0]
  · have hpos : 0 < align := Nat.pos_of_ne_zero h0
    have hbeq : (align == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hdiv := Nat.div_add_mod (offset + align - 1) align
    have hmod := Nat.mod_lt (offset + align - 1) hpos
    have hcomm : ((offset + align - 1) / align) * align = align * ((offset + align - 1) / align) :=
      Nat.mul_comm _ _
    omega

theorem alignUp_mod (offset align : Nat) (h : 0 < align) :
    alignUp offset align % align = 0 := by
  unfold alignUp
  have hbeq : (align == 0) = false := beq_false_of_ne (Nat.ne_of_gt h)
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mul_mod_left ((offset + align - 1) / align) align

theorem alignUp_dvd (offset align : Nat) (h : 0 < align) :
    align ∣ alignUp offset align :=
  Nat.dvd_of_mod_eq_zero (alignUp_mod offset align h)

theorem alignUp_lt (offset align : Nat) (h : 0 < align) :
    alignUp offset align < offset + align := by
  unfold alignUp
  have hbeq : (align == 0) = false := beq_false_of_ne (Nat.ne_of_gt h)
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  have hdiv := Nat.div_add_mod (offset + align - 1) align
  have hcomm : ((offset + align - 1) / align) * align = align * ((offset + align - 1) / align) :=
    Nat.mul_comm _ _
  omega

theorem alignUp_zero_left (align : Nat) : alignUp 0 align = 0 := by
  unfold alignUp
  by_cases h0 : align = 0
  · simp [h0]
  · have hpos : 0 < align := Nat.pos_of_ne_zero h0
    have hbeq : (align == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hlt : align - 1 < align := by omega
    rw [Nat.zero_add, Nat.div_eq_of_lt hlt, Nat.zero_mul]

theorem alignUp_idem (offset align : Nat) (h : 0 < align) :
    alignUp (alignUp offset align) align = alignUp offset align := by
  have hge := alignUp_ge (alignUp offset align) align
  have hlt := alignUp_lt (alignUp offset align) align h
  have hdvd1 := alignUp_dvd offset align h
  have hdvd2 := alignUp_dvd (alignUp offset align) align h
  obtain ⟨k1, hk1⟩ := hdvd1
  obtain ⟨k2, hk2⟩ := hdvd2
  rw [hk2, hk1] at hge hlt
  have hle : k1 ≤ k2 := Nat.le_of_mul_le_mul_left hge h
  have hlt' : k2 < k1 + 1 := by
    have : align * k2 < align * (k1 + 1) := by
      calc align * k2 < align * k1 + align := hlt
        _ = align * (k1 + 1) := by rw [Nat.mul_succ]
    exact Nat.lt_of_mul_lt_mul_left this
  have heq : k2 = k1 := by omega
  rw [hk2, hk1, heq]

theorem alignedStride_spec (size align : Nat) (h : 0 < align) :
    size ≤ alignedStride size align ∧
    alignedStride size align < size + align ∧
    align ∣ alignedStride size align :=
  ⟨alignUp_ge size align, alignUp_lt size align h, alignUp_dvd size align h⟩

theorem stackSlotSize_pos (sz : Nat) : 0 < stackSlotSize sz := by
  unfold stackSlotSize
  split
  · decide
  · next h =>
    have hne : sz ≠ 0 := by
      intro h0
      subst h0
      simp at h
    omega

theorem stackSlotSize_ge (sz : Nat) : sz ≤ stackSlotSize sz := by
  unfold stackSlotSize
  split
  · next h =>
    have h0 : sz = 0 := by simpa using h
    omega
  · omega

theorem stackSlotSize_mod8 (sz : Nat) : stackSlotSize sz % 8 = 0 := by
  unfold stackSlotSize
  split
  · decide
  · exact Nat.mul_mod_left ((sz + 7) / 8) 8

/-! ## 3. ISA-Agnostic Type Layout Algebra & `LayoutEquiv` -/

/-- Target data-model parameters governing pointer size, pointer alignment, and `u64` alignment. -/
structure TargetDataModel where
  ptrSize : Nat
  ptrAlign : Nat
  u64Align : Nat
  deriving DecidableEq, Repr, BEq

/-- Canonical LP64 / LLP64 data model (x86_64 SysV, Win64, AAPCS64): 8-byte pointers, 8-byte `u64`. -/
def TargetDataModel.lp64 : TargetDataModel :=
  { ptrSize := 8, ptrAlign := 8, u64Align := 8 }

/-- Canonical wasm32 data model: 4-byte pointers, 8-byte `u64` alignment. -/
def TargetDataModel.wasm32 : TargetDataModel :=
  { ptrSize := 4, ptrAlign := 4, u64Align := 8 }

/-- Canonical x86-32 SysV (ILP32) data model: 4-byte pointers, 4-byte `u64` alignment. -/
def TargetDataModel.x86_32SysV : TargetDataModel :=
  { ptrSize := 4, ptrAlign := 4, u64Align := 4 }

/-- Minimal ISA-agnostic ABI type layout covering scalars, aggregates, arrays, slices,
HFAs, and zero-sized `void`. Carries no target register or eightbyte-class annotations. -/
inductive TypeLayout where
  | voidTy
  | intScalar (size : Nat)
  | floatScalar (size : Nat)
  | structAgg (size align : Nat)
  | arrayAgg (size align : Nat)
  | sliceAgg
  | hfaAgg (elemSize count : Nat)
  deriving DecidableEq, Repr, BEq

/-- Logical byte size of an ISA-agnostic `TypeLayout` parameterized by `TargetDataModel`. -/
def TypeLayout.byteSizeFor (dm : TargetDataModel) : TypeLayout → Nat
  | .voidTy => 0
  | .intScalar sz => sz
  | .floatScalar sz => sz
  | .structAgg sz _ => sz
  | .arrayAgg sz _ => sz
  | .sliceAgg => 2 * dm.ptrSize
  | .hfaAgg esz cnt => esz * cnt

/-- Logical byte size of an ISA-agnostic `TypeLayout` (defaulting to LP64 64-bit pointer/len). -/
def TypeLayout.byteSize (ty : TypeLayout) : Nat :=
  ty.byteSizeFor TargetDataModel.lp64

/-- Parameterized fat-slice layout `{ ptr, len }` under target data model `dm`
(`size = 2 * dm.ptrSize`, `align = dm.ptrAlign`). -/
def sliceAggFor (dm : TargetDataModel) : TypeLayout :=
  .structAgg (2 * dm.ptrSize) dm.ptrAlign

/-- Compute `(totalSize, aggAlign)` for `struct { ptr; u64 }` under target data model `dm`. -/
def ptrU64Layout (dm : TargetDataModel) : Nat × Nat :=
  let offU64 := alignUp dm.ptrSize dm.u64Align
  let aggAlign := max dm.ptrAlign dm.u64Align
  let totalSize := alignUp (offU64 + 8) aggAlign
  (totalSize, aggAlign)

/-- `TypeLayout` representation of `struct { ptr; u64 }` under target data model `dm`. -/
def ptrU64StructFor (dm : TargetDataModel) : TypeLayout :=
  let (sz, al) := ptrU64Layout dm
  .structAgg sz al

theorem sliceAggFor_byteSize (dm : TargetDataModel) :
    (sliceAggFor dm).byteSize = 2 * dm.ptrSize := rfl

theorem sliceAggFor_byteSizeFor (dm dm' : TargetDataModel) :
    (sliceAggFor dm).byteSizeFor dm' = 2 * dm.ptrSize := rfl

theorem sliceAgg_byteSize_lp64 :
    TypeLayout.byteSize .sliceAgg = 16 := rfl

theorem sliceAgg_byteSizeFor_eq_sliceAggFor (dm : TargetDataModel) :
    TypeLayout.byteSizeFor dm .sliceAgg = (sliceAggFor dm).byteSizeFor dm := rfl

theorem ptrU64_x86_32SysV_size :
    (ptrU64Layout TargetDataModel.x86_32SysV).1 = 12 := by decide

theorem ptrU64_wasm32_size :
    (ptrU64Layout TargetDataModel.wasm32).1 = 16 := by decide

theorem ptrU64_lp64_size :
    (ptrU64Layout TargetDataModel.lp64).1 = 16 := by decide

theorem ptrU64_data_model_sizes :
    (ptrU64Layout TargetDataModel.x86_32SysV).1 = 12 ∧
    (ptrU64Layout TargetDataModel.wasm32).1 = 16 ∧
    (ptrU64Layout TargetDataModel.lp64).1 = 16 ∧
    (ptrU64StructFor TargetDataModel.x86_32SysV).byteSize = 12 ∧
    (ptrU64StructFor TargetDataModel.wasm32).byteSize = 16 ∧
    (ptrU64StructFor TargetDataModel.lp64).byteSize = 16 := by
  decide

/-- True iff the logical byte size of `ty` is zero (ZST). -/
def TypeLayout.isZst (ty : TypeLayout) : Bool :=
  ty.byteSize == 0

/-- Canonical `i128` / `u128` ISA-agnostic layout (16 bytes, 16-byte aligned integer aggregate). -/
def tyI128Core : TypeLayout := .structAgg 16 16

/-- Canonical empty fixed-size array `[T; 0]` ISA-agnostic layout (0 bytes). -/
def tyEmptyArrayCore (align : Nat) : TypeLayout := .arrayAgg 0 align

/-- Alignment-insensitive ISA-agnostic ABI layout equivalence:
preserves layout kind and exact byte size (collapsing zero-size HFAs `esz * cnt = 0`),
while abstracting over incidental aggregate/array alignment metadata. -/
def LayoutEquiv : TypeLayout → TypeLayout → Prop
  | .voidTy, .voidTy => True
  | .intScalar s1, .intScalar s2 => s1 = s2
  | .floatScalar s1, .floatScalar s2 => s1 = s2
  | .structAgg s1 _, .structAgg s2 _ => s1 = s2
  | .arrayAgg s1 _, .arrayAgg s2 _ => s1 = s2
  | .sliceAgg, .sliceAgg => True
  | .hfaAgg e1 c1, .hfaAgg e2 c2 =>
      (e1 * c1 = 0 ∧ e2 * c2 = 0) ∨ (e1 = e2 ∧ c1 = c2)
  | _, _ => False

theorem layoutEquiv_refl (a : TypeLayout) : LayoutEquiv a a := by
  cases a with
  | voidTy | sliceAgg => trivial
  | intScalar _ | floatScalar _ | structAgg _ _ | arrayAgg _ _ => rfl
  | hfaAgg e c => exact Or.inr ⟨rfl, rfl⟩

theorem layoutEquiv_symm {a b : TypeLayout} (h : LayoutEquiv a b) : LayoutEquiv b a := by
  cases a <;> cases b <;> simp only [LayoutEquiv] at h ⊢
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · rcases h with ⟨h1, h2⟩ | ⟨he, hc⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨he.symm, hc.symm⟩

theorem layoutEquiv_trans {a b c : TypeLayout}
    (hab : LayoutEquiv a b) (hbc : LayoutEquiv b c) : LayoutEquiv a c := by
  cases a <;> cases b <;> cases c <;> simp only [LayoutEquiv] at hab hbc ⊢
  · exact hab.trans hbc
  · exact hab.trans hbc
  · exact hab.trans hbc
  · exact hab.trans hbc
  · rcases hab with ⟨h1, h2⟩ | ⟨he1, hc1⟩ <;> rcases hbc with ⟨h3, h4⟩ | ⟨he2, hc2⟩
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inl ⟨h1, by rw [← he2, ← hc2]; exact h2⟩
    · exact Or.inl ⟨by rw [he1, hc1]; exact h3, h4⟩
    · exact Or.inr ⟨he1.trans he2, hc1.trans hc2⟩

theorem byteSize_eq_of_layoutEquiv {a b : TypeLayout} (h : LayoutEquiv a b) :
    a.byteSize = b.byteSize := by
  cases a <;> cases b <;>
    simp only [LayoutEquiv, TypeLayout.byteSize, TypeLayout.byteSizeFor] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h
  · rcases h with ⟨h1, h2⟩ | ⟨he, hc⟩
    · rw [h1, h2]
    · rw [he, hc]

theorem isZst_eq_of_layoutEquiv {a b : TypeLayout} (h : LayoutEquiv a b) :
    a.isZst = b.isZst := by
  simp [TypeLayout.isZst, byteSize_eq_of_layoutEquiv h]

theorem stackSlotSize_eq_of_layoutEquiv {a b : TypeLayout} (h : LayoutEquiv a b) :
    stackSlotSize a.byteSize = stackSlotSize b.byteSize := by
  rw [byteSize_eq_of_layoutEquiv h]

/-! ## 4. Parameterized Abstract Physical Location & Call-Plan Contract -/

/-- ISA-agnostic parameter location parameterized by target register type `Reg`. -/
inductive PhysLoc (Reg : Type) where
  | erased
  | reg (r : Reg)
  | regs (rs : List Reg)
  | regMirror (primary secondary : Reg)
  | byPtrReg (r : Reg)
  | byPtrStack (offset : Nat)
  | byValStack (offset slotBytes : Nat)
  deriving DecidableEq, Repr, BEq

/-- ISA-agnostic return location parameterized by target register type `Reg`. -/
inductive AbstractRetLoc (Reg : Type) where
  | void
  | reg (r : Reg)
  | regs (rs : List Reg)
  | sret (ptrReg : Reg)
  deriving DecidableEq, Repr, BEq

/-- ISA-agnostic call plan parameterized by `Target` and register type `Reg`. -/
structure AbstractCallPlan (Target Reg : Type) where
  target : Target
  linkage : LinkageKind
  isVariadic : Bool
  ret : AbstractRetLoc Reg
  args : List (PhysLoc Reg)
  shadowSpaceBytes : Nat
  outStackBytes : Nat
  deriving DecidableEq, Repr, BEq

/-- Physical registers occupied by an abstract parameter location. -/
def PhysLoc.regsUsed {Reg : Type} : PhysLoc Reg → List Reg
  | .erased | .byPtrStack _ | .byValStack _ _ => []
  | .reg r | .byPtrReg r => [r]
  | .regs rs => rs
  | .regMirror p s => [p, s]

/-- Hidden `sret` register occupied by an abstract return location, if any. -/
def AbstractRetLoc.sretRegs {Reg : Type} : AbstractRetLoc Reg → List Reg
  | .sret r => [r]
  | _ => []

/-- All physical argument + hidden `sret` registers occupied by an abstract call plan. -/
def AbstractCallPlan.allRegsUsed {Target Reg : Type} (p : AbstractCallPlan Target Reg) :
    List Reg :=
  p.ret.sretRegs ++ p.args.flatMap PhysLoc.regsUsed

/-- Stack `(offset, size)` interval occupied by an abstract parameter location, if any. -/
def PhysLoc.stackSpan {Reg : Type} (ptrSize : Nat) : PhysLoc Reg → Option (Nat × Nat)
  | .byValStack off sz => some (off, sz)
  | .byPtrStack off => some (off, ptrSize)
  | _ => none

/-- Abstract contract satisfied by any target ABI backend instantiating `AbiLayoutCore`. -/
structure AbiContract (Target Reg : Type) where
  ptrSize : Nat
  stackAlign : Nat
  classify : Target → LinkageKind → Bool → TypeLayout → List TypeLayout →
    AbstractCallPlan Target Reg
  regs_nodup : ∀ t l v ret args, (classify t l v ret args).allRegsUsed.Nodup
  stack_aligned : ∀ t l v ret args,
    (classify t l v ret args).outStackBytes % stackAlign = 0

end FermixFormal.AbiLayoutCore
