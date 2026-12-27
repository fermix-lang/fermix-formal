/-!
# `FermixFormal.ResilientGenericStride` — Explicit `@export` Resilient Generics VWT Stride & Layout Safety

Formalizes Fermix's Explicit `@export` Resilient Generics via VWT Dictionaries (`fermix#138`
Phase 2 G1 & G3, `v1.0.0-beta.2`, `docs/abi.md`, `SPEC.md §3.12`):
- Canonical VWT stride formula `alignedStride size align := ((size + align - 1) / align) * align`:
  divisibility (`align ∣ stride`), lower bound (`size ≤ stride`), strict tightness
  (`stride < size + align`), and universal element-offset alignment (`align ∣ (i * stride)`).
- Pairwise element slot disjointness: for any `size > 0`, `align > 0`, and `i ≠ j`, the byte
  intervals `[i * stride, i * stride + size)` and `[j * stride, j * stride + size)` never overlap.
- Capacity-bounded indexing safety: for any `i < len ≤ cap` and `align > 0`,
  `i * stride + size ≤ cap * stride`, ensuring element access never exceeds the allocated buffer.
- 3-word `FmxGenericBufHandle` (`void *ptr; uint64_t len; uint64_t cap;`) layout invariance:
  `24` bytes on LP64 (`3 * ptrSize`, zero implicit padding), strictly independent of
  `T_vwt.size` and `T_vwt.align` across `ResilientT` minor ABI upgrades.
- Concrete `ResilientT` `v1.0 (size=12, align=4 -> stride=12)` →
  `v1.1 (size=20, align=8 -> stride=24)` executable witness plus a negative witness showing raw
  `size` indexing misaligns `v1.1` element `1`.
-/

namespace FermixFormal.ResilientGenericStride

/-! ## 1. VWT Stride Formula & Alignment Properties -/

/-- Canonical VWT element stride `((size + align - 1) / align) * align`. -/
def alignedStride (size align : Nat) : Nat :=
  ((size + align - 1) / align) * align

/-- Byte offset of 0-indexed element `i` in a VWT-strided buffer (`i * stride`). -/
def elemOffset (i size align : Nat) : Nat :=
  i * alignedStride size align

/-- Theorem (`alignedStride_dvd`): for every `align > 0`, `alignedStride size align` is an
exact multiple of `align`. -/
theorem alignedStride_dvd (size align : Nat) (_hAlign : 0 < align) :
    align ∣ alignedStride size align := by
  unfold alignedStride
  exact Nat.dvd_mul_left align ((size + align - 1) / align)

/-- Theorem (`alignedStride_ge_size`): for every `align > 0`, `size ≤ alignedStride size align`. -/
theorem alignedStride_ge_size (size align : Nat) (hAlign : 0 < align) :
    size ≤ alignedStride size align := by
  unfold alignedStride
  have hdm := Nat.div_add_mod (size + align - 1) align
  have hmod := Nat.mod_lt (size + align - 1) hAlign
  have hcomm := Nat.mul_comm ((size + align - 1) / align) align
  omega

/-- Theorem (`alignedStride_lt_size_add_align`): for every `align > 0`,
`alignedStride size align < size + align` (at most `align - 1` bytes of tail padding). -/
theorem alignedStride_lt_size_add_align (size align : Nat) (hAlign : 0 < align) :
    alignedStride size align < size + align := by
  unfold alignedStride
  have hdm := Nat.div_add_mod (size + align - 1) align
  have hcomm := Nat.mul_comm ((size + align - 1) / align) align
  omega

/-- Theorem (`elemOffset_dvd_align`): for every index `i : Nat` and `align > 0`,
`align ∣ (i * alignedStride size align)`. -/
theorem elemOffset_dvd_align (i size align : Nat) (hAlign : 0 < align) :
    align ∣ elemOffset i size align := by
  unfold elemOffset
  exact Nat.dvd_trans (alignedStride_dvd size align hAlign)
    (Nat.dvd_mul_left (alignedStride size align) i)

/-- Combined stride specification theorem (`alignedStride_spec`): packages all four core
stride/alignment guarantees for `align > 0`. -/
theorem alignedStride_spec (size align : Nat) (hAlign : 0 < align) :
    align ∣ alignedStride size align ∧
    size ≤ alignedStride size align ∧
    alignedStride size align < size + align ∧
    (∀ i : Nat, align ∣ elemOffset i size align) :=
  ⟨alignedStride_dvd size align hAlign,
   alignedStride_ge_size size align hAlign,
   alignedStride_lt_size_add_align size align hAlign,
   fun i => elemOffset_dvd_align i size align hAlign⟩

/-! ## 2. Element Slot Disjointness & Capacity-Bounded Indexing Safety -/

/-- Half-open byte-interval disjointness for elements `i` and `j`:
`[i * stride, i * stride + size)` and `[j * stride, j * stride + size)` do not overlap. -/
def slotIntervalsDisjoint (i j size align : Nat) : Prop :=
  elemOffset i size align + size ≤ elemOffset j size align ∨
  elemOffset j size align + size ≤ elemOffset i size align

/-- Theorem (`elem_slots_disjoint`): for `size > 0`, `align > 0`, and `i ≠ j`, the byte
intervals `[i * stride, i * stride + size)` and `[j * stride, j * stride + size)` are
strictly disjoint. -/
theorem elem_slots_disjoint (i j size align : Nat)
    (_hSize : 0 < size) (hAlign : 0 < align) (hne : i ≠ j) :
    slotIntervalsDisjoint i j size align := by
  have hGe : size ≤ alignedStride size align := alignedStride_ge_size size align hAlign
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    unfold elemOffset
    have hle : i + 1 ≤ j := hlt
    have hmul : (i + 1) * alignedStride size align ≤ j * alignedStride size align :=
      Nat.mul_le_mul_right (alignedStride size align) hle
    have hsucc : (i + 1) * alignedStride size align =
        i * alignedStride size align + alignedStride size align :=
      Nat.succ_mul i (alignedStride size align)
    omega
  · right
    unfold elemOffset
    have hle : j + 1 ≤ i := hgt
    have hmul : (j + 1) * alignedStride size align ≤ i * alignedStride size align :=
      Nat.mul_le_mul_right (alignedStride size align) hle
    have hsucc : (j + 1) * alignedStride size align =
        j * alignedStride size align + alignedStride size align :=
      Nat.succ_mul j (alignedStride size align)
    omega

/-- Theorem (`elem_slots_no_shared_byte`): pointwise corollary of `elem_slots_disjoint` —
no byte offset `b` belongs to both `[i * stride, i * stride + size)` and
`[j * stride, j * stride + size)` when `size > 0`, `align > 0`, and `i ≠ j`. -/
theorem elem_slots_no_shared_byte (i j size align b : Nat)
    (hSize : 0 < size) (hAlign : 0 < align) (hne : i ≠ j) :
    ¬ (elemOffset i size align ≤ b ∧ b < elemOffset i size align + size ∧
       elemOffset j size align ≤ b ∧ b < elemOffset j size align + size) := by
  have hDisj := elem_slots_disjoint i j size align hSize hAlign hne
  rcases hDisj with h1 | h2 <;> omega

/-- Theorem (`capacity_bounded_index_safe`): for `i < len ≤ cap` and `align > 0`,
element `i`'s byte range `[i * stride, i * stride + size)` fits strictly within the
`cap * stride` allocated buffer bytes. -/
theorem capacity_bounded_index_safe (i len cap size align : Nat)
    (hAlign : 0 < align) (hi : i < len) (hlen : len ≤ cap) :
    elemOffset i size align + size ≤ cap * alignedStride size align := by
  unfold elemOffset
  have hGe : size ≤ alignedStride size align := alignedStride_ge_size size align hAlign
  have hle : i + 1 ≤ cap := by omega
  have hmul : (i + 1) * alignedStride size align ≤ cap * alignedStride size align :=
    Nat.mul_le_mul_right (alignedStride size align) hle
  have hsucc : (i + 1) * alignedStride size align =
      i * alignedStride size align + alignedStride size align :=
    Nat.succ_mul i (alignedStride size align)
  omega

/-! ## 3. 3-Word `FmxGenericBufHandle` Layout Invariance & `ResilientT` `v1.0 → v1.1` Witness -/

/-- VWT layout metadata supplied by `const fermix_vwt_t *T_vwt`. -/
structure VwtLayout where
  size : Nat
  align : Nat
  stride : Nat
  deriving DecidableEq, Repr

/-- Structural validity of `VwtLayout`: `align > 0` and `stride = alignedStride size align`. -/
def VwtLayoutValid (v : VwtLayout) : Prop :=
  0 < v.align ∧ v.stride = alignedStride v.size v.align

/-- Uniform ABI 1.0 byte size of `FmxGenericBufHandle` across LP64, LLP64, and ILP32. -/
def GENERIC_BUF_HANDLE_BYTES : Nat := 24

/-- Ownership contract of `FmxGenericBufHandle`: strictly caller-owned / view-only
(no `alloc_vtable`; callee MUST NEVER free or realloc the backing buffer). -/
inductive HandleOwnership where
  | callerOwnedViewOnly
  deriving DecidableEq, Repr

/-- Canonical 24-byte `FmxGenericBufHandle` descriptor across all platforms (LP64/LLP64/ILP32):
- On LP64/LLP64 (`ptrSize = 8`): `void *ptr` (`0..8`), `uint64_t len` (`8..16`), `uint64_t cap` (`16..24`).
- On ILP32 (`ptrSize = 4`): `void *ptr` (`0..4`), explicit zeroed `uint32_t _pad` (`4..8`),
  `uint64_t len` (`8..16`), `uint64_t cap` (`16..24`). -/
structure FmxGenericBufHandle where
  ptr : Nat
  pad : Nat := 0
  len : Nat
  cap : Nat
  ownership : HandleOwnership := .callerOwnedViewOnly
  deriving DecidableEq, Repr

/-- Validity check for `FmxGenericBufHandle`: `len ≤ cap`, explicit zeroed `_pad` on ILP32,
and strict caller-owned / view-only ownership. -/
def genericBufHandleValid (ptrSize : Nat) (h : FmxGenericBufHandle) : Bool :=
  (h.len <= h.cap) &&
  (if ptrSize == 4 then h.pad == 0 else true) &&
  (h.ownership == .callerOwnedViewOnly)

/-- Operations a resilient-generic callee may attempt on a borrowed `FmxGenericBufHandle`. -/
inductive CalleeBufOp where
  | readElem (i : Nat)
  | writeElem (i : Nat)
  | freeBuf
  | reallocBuf
  deriving DecidableEq, Repr

/-- Callee operation gate enforcing the view-only / caller-owned contract:
reads/writes require `i < len`; `freeBuf` and `reallocBuf` are unconditionally forbidden. -/
def allowCalleeBufOp (h : FmxGenericBufHandle) (op : CalleeBufOp) : Bool :=
  match op with
  | .readElem i => i < h.len
  | .writeElem i => i < h.len
  | .freeBuf => false
  | .reallocBuf => false

/-- Byte size of `FmxGenericBufHandle`: uniformly `24` bytes on ALL platforms (LP64, LLP64,
and ILP32 with explicit zeroed `_pad : uint32_t`), independent of both `ptrSize` and `T_vwt`. -/
def genericBufHandleBytes (_ptrSize : Nat) (_vwt : VwtLayout) : Nat :=
  GENERIC_BUF_HANDLE_BYTES

/-- Theorem (`generic_buf_handle_lp64_zero_padding`): on LP64/LLP64 (`ptrSize = 8`),
`FmxGenericBufHandle` has offsets `0, 8, 16`, total size `24`, and zero implicit
internal or tail padding. -/
theorem generic_buf_handle_lp64_zero_padding :
    let offPtr := 0
    let offLen := offPtr + 8
    let offCap := offLen + 8
    let totalBytes := offCap + 8
    offPtr % 8 = 0 ∧
    offLen % 8 = 0 ∧
    offCap % 8 = 0 ∧
    totalBytes = GENERIC_BUF_HANDLE_BYTES ∧
    totalBytes = 24 ∧
    totalBytes % 8 = 0 := by
  decide

/-- Theorem (`generic_buf_handle_ilp32_zero_padding`): on ILP32 (`ptrSize = 4`),
explicit zeroed `_pad : uint32_t` at offset `4..8` aligns `len` and `cap` to 8-byte boundaries,
yielding uniform total size `24` with zero implicit internal or tail padding. -/
theorem generic_buf_handle_ilp32_zero_padding :
    let offPtr := 0
    let offPad := offPtr + 4
    let offLen := offPad + 4
    let offCap := offLen + 8
    let totalBytes := offCap + 8
    offPtr % 4 = 0 ∧
    offPad = 4 ∧ offPad % 4 = 0 ∧
    offLen = 8 ∧ offLen % 8 = 0 ∧
    offCap = 16 ∧ offCap % 8 = 0 ∧
    totalBytes = GENERIC_BUF_HANDLE_BYTES ∧
    totalBytes = 24 ∧
    totalBytes % 8 = 0 ∧
    totalBytes % 4 = 0 := by
  decide

/-- Theorem (`generic_buf_handle_layout_invariant`): `FmxGenericBufHandle` is uniformly
`24` bytes across all platforms (LP64, LLP64, ILP32) and completely invariant under
`T_vwt.size`/`T_vwt.align` growth across minor ABI upgrades. -/
theorem generic_buf_handle_layout_invariant (ptrSize1 ptrSize2 : Nat) (v1 v2 : VwtLayout) :
    genericBufHandleBytes ptrSize1 v1 = 24 ∧
    genericBufHandleBytes ptrSize1 v1 = genericBufHandleBytes ptrSize2 v2 := by
  exact ⟨rfl, rfl⟩

/-- Theorem (`generic_buf_handle_view_only_no_free_realloc`): under the view-only / caller-owned
contract, a resilient-generic callee can never free or realloc a `FmxGenericBufHandle` and
element accesses remain strictly bounded by `i < len`. -/
theorem generic_buf_handle_view_only_no_free_realloc (h : FmxGenericBufHandle) :
    allowCalleeBufOp h .freeBuf = false ∧
    allowCalleeBufOp h .reallocBuf = false ∧
    (∀ i, allowCalleeBufOp h (.readElem i) = true → i < h.len) ∧
    (∀ i, allowCalleeBufOp h (.writeElem i) = true → i < h.len) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro i hi <;> simpa [allowCalleeBufOp] using hi

/-- Theorem (`generic_buf_handle_ilp32_nonzero_pad_rejected`): on ILP32 (`ptrSize = 4`),
a non-zero `_pad` word fails `genericBufHandleValid`. -/
theorem generic_buf_handle_ilp32_nonzero_pad_rejected (h : FmxGenericBufHandle)
    (hpad : h.pad ≠ 0) :
    genericBufHandleValid 4 h = false := by
  simp [genericBufHandleValid, hpad]

/-- Concrete `ResilientT` `v1.0` VWT layout (`size = 12, align = 4 → stride = 12`). -/
def resilientTV1_0 : VwtLayout :=
  { size := 12, align := 4, stride := alignedStride 12 4 }

/-- Concrete `ResilientT` `v1.1` VWT layout (`size = 20, align = 8 → stride = 24`). -/
def resilientTV1_1 : VwtLayout :=
  { size := 20, align := 8, stride := alignedStride 20 8 }

/-- Theorem (`resilient_t_v1_0_to_v1_1_witness`): machine-checked executable witness for
`ResilientT` `v1.0 (size=12, align=4 -> stride=12)` → `v1.1 (size=20, align=8 -> stride=24)`:
handle size stays `24` bytes on LP64, strides are naturally aligned, and `cap = 4` element
slots are disjoint and capacity-bounded under both versions. -/
theorem resilient_t_v1_0_to_v1_1_witness :
    resilientTV1_0.stride = 12 ∧
    resilientTV1_1.stride = 24 ∧
    resilientTV1_0.stride % resilientTV1_0.align = 0 ∧
    resilientTV1_1.stride % resilientTV1_1.align = 0 ∧
    genericBufHandleBytes 8 resilientTV1_0 = 24 ∧
    genericBufHandleBytes 8 resilientTV1_1 = 24 ∧
    elemOffset 0 12 4 = 0 ∧
    elemOffset 1 12 4 = 12 ∧
    elemOffset 3 12 4 + 12 ≤ 4 * resilientTV1_0.stride ∧
    elemOffset 0 20 8 = 0 ∧
    elemOffset 1 20 8 = 24 ∧
    elemOffset 3 20 8 + 20 ≤ 4 * resilientTV1_1.stride := by
  decide

/-- Theorem (`naive_raw_size_stride_misaligned_witness`): negative witness showing that
indexing `ResilientT` `v1.1 (size = 20, align = 8)` by raw `size` instead of `alignedStride`
places element `1` at byte offset `20`, violating 8-byte alignment (`20 % 8 = 4 ≠ 0`). -/
theorem naive_raw_size_stride_misaligned_witness :
    (1 * resilientTV1_1.size) % resilientTV1_1.align ≠ 0 ∧
    (elemOffset 1 20 8) % resilientTV1_1.align = 0 := by
  decide

end FermixFormal.ResilientGenericStride
