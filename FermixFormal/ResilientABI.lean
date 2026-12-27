import FermixFormal.Types

/-!
# `FermixFormal.ResilientABI` — `"FMX1"` `resilient struct` Value Witness Table Layout Safety & ABI v1.0

Formalizes Fermix's `"FMX1"` Value Witness Table (VWT) ABI for `resilient struct` (ADR-01,
`fermix#30`, `fermix-os#2` K9) and the finalized Fermix ABI v1.0 guarantees (`fermix#124`,
B4, B8, B10, B16–B26):
- Models the VWT descriptor (`magic = "FMX1"`, `size`, `align`, `fieldOffset`, `fieldSize`,
  `hasDestructor`, `destroySymbol`).
- Defines `VWTValid` (magic check, positive alignment, aligned total size, in-bounds fields,
  pairwise non-overlapping field byte ranges, and destructor symbol presence).
- Proves (`vwt_evolution_field_access_safe`): across any ABI-compatible layout evolution
  `v1 → v2` (allowing field reordering, new field additions, and size/padding changes),
  VWT-mediated client field accesses remain strictly in-bounds, size-preserving, and
  pairwise non-overlapping.
- Proves (`vwt_evolution_destructor_safe`): any valid VWT with `hasDestructor = true`
  provides a valid `destroySymbol`.
- Exhibits a concrete machine-checked layout-evolution witness (`vwt_reorder_and_add_field_safe`).
- Formalizes VWT v1.0 header & dual-half `COMPAT`/`INCOMPAT` flags (`VwtHeader`, `vwtCompatible`,
  `vwt_compat_load_safe`, `vwt_incompat_flag_rejected`).
- Formalizes `size`/`align`/`stride` rounding (`alignUp`, `vwtStride`, `alignUp_ge`, `alignUp_dvd`)
  and `FERMIX_VWT_FLAG_TRIVIAL` bitwise copy + no-op drop equivalence
  (`trivial_vwt_bitwise_drop_equiv`).
- Formalizes the "Born Frozen" evolution law (`TypeEvolutionKind`, `evolutionCompatible`,
  `born_frozen_immutable`, plus positive and counterexample transition theorems).
- Formalizes ZST/stateless capability erasure (`zst_register_erasure_preserves_abi_slots`),
  no-unwind `T ! E` 16-byte tagged union disjointness (`no_unwind_result_union_disjoint`),
  and non-escaping 16-byte thick closure `{fn_ptr, ctx_ptr}` scope safety
  (`thick_closure_pair_non_escaping`).
-/

namespace FermixFormal.ResilientABI

/-- Canonical 32-bit magic `"FMX1"` (`0x464D5831`, unified across VWT, PWT, and `.fmxi`). -/
def FMX1_MAGIC : BitVec 32 := 0x464D5831#32

/-- `"FMX1"` Value Witness Table descriptor for a `resilient struct`. -/
structure VWT where
  magic : BitVec 32
  size : Nat
  align : Nat
  fieldOffset : FieldId → Option Nat
  fieldSize : FieldId → Option Nat
  hasDestructor : Bool
  destroySymbol : Option Nat

/-- Structural memory-safety invariant of a single `"FMX1"` Value Witness Table. -/
def VWTValid (v : VWT) : Prop :=
  v.magic = FMX1_MAGIC ∧
  0 < v.align ∧
  v.size % v.align = 0 ∧
  (∀ fid, (v.fieldOffset fid).isSome = (v.fieldSize fid).isSome) ∧
  (∀ fid off sz, v.fieldOffset fid = some off → v.fieldSize fid = some sz → off + sz ≤ v.size) ∧
  (∀ f1 f2 off1 sz1 off2 sz2,
    f1 ≠ f2 →
    v.fieldOffset f1 = some off1 → v.fieldSize f1 = some sz1 →
    v.fieldOffset f2 = some off2 → v.fieldSize f2 = some sz2 →
    off1 + sz1 ≤ off2 ∨ off2 + sz2 ≤ off1) ∧
  (v.hasDestructor = true → v.destroySymbol.isSome = true)

/-- ABI-compatible evolution from `v1` to `v2` with respect to client-visible `clientFields`:
both VWTs are valid and every field size expected by a `v1` client is preserved in `v2`
(while `v2` is free to reorder offsets, add new fields, or change padding/size). -/
def ABICompatibleEvolution (v1 v2 : VWT) (clientFields : List FieldId) : Prop :=
  VWTValid v1 ∧
  VWTValid v2 ∧
  (∀ fid ∈ clientFields, ∀ sz, v1.fieldSize fid = some sz → v2.fieldSize fid = some sz)

/-- Main Theorem (`"FMX1"` VWT Layout-Evolution Field Access Safety):
Under any ABI-compatible evolution `v1 → v2`, every client field present in `v1` resolves
via `v2.fieldOffset` to an in-bounds byte slice `[off2, off2 + sz) ⊆ [0, v2.size)` that is
strictly disjoint from every other distinct field in `v2`. -/
theorem vwt_evolution_field_access_safe
    {v1 v2 : VWT} {clientFields : List FieldId}
    (hevo : ABICompatibleEvolution v1 v2 clientFields)
    {fid : FieldId} {sz : Nat}
    (hmem : fid ∈ clientFields) (hsz1 : v1.fieldSize fid = some sz) :
    ∃ off2,
      v2.fieldOffset fid = some off2 ∧
      v2.fieldSize fid = some sz ∧
      off2 + sz ≤ v2.size ∧
      (∀ fid' off2' sz',
        fid' ≠ fid →
        v2.fieldOffset fid' = some off2' →
        v2.fieldSize fid' = some sz' →
        off2 + sz ≤ off2' ∨ off2' + sz' ≤ off2) := by
  obtain ⟨_, hv2, hpres⟩ := hevo
  obtain ⟨_, _, _, hdom2, hbounds2, hdisj2, _⟩ := hv2
  have hsz2 : v2.fieldSize fid = some sz := hpres fid hmem sz hsz1
  have hsome : (v2.fieldOffset fid).isSome = true := by
    rw [hdom2 fid, hsz2]; rfl
  cases hoff : v2.fieldOffset fid with
  | none => simp [hoff] at hsome
  | some off2 =>
      refine ⟨off2, rfl, hsz2, hbounds2 fid off2 sz hoff hsz2, ?_⟩
      intro fid' off2' sz' hne hoff' hsz'
      exact hdisj2 fid fid' off2 sz off2' sz' hne.symm hoff hsz2 hoff' hsz'

/-- Destructor Dispatch Safety: any valid `"FMX1"` VWT with `hasDestructor = true` exposes
a concrete `destroySymbol`. -/
theorem vwt_evolution_destructor_safe {v : VWT} (hv : VWTValid v) (hd : v.hasDestructor = true) :
    ∃ sym, v.destroySymbol = some sym := by
  have hs := hv.2.2.2.2.2.2 hd
  cases hsym : v.destroySymbol with
  | none => simp [hsym] at hs
  | some sym => exact ⟨sym, rfl⟩

/-- Concrete layout-evolution witness: `v2` reorders `f0` and `f1`, inserts a new field `f2`,
grows `size` from 16 to 24, and enables a destructor — while remaining ABI-compatible for
`v1` clients accessing fields `[0, 1]`. -/
def exampleVWTv1 : VWT where
  magic := FMX1_MAGIC
  size := 16
  align := 8
  fieldOffset := fun f => if f = 0 then some 0 else if f = 1 then some 8 else none
  fieldSize := fun f => if f = 0 then some 8 else if f = 1 then some 8 else none
  hasDestructor := false
  destroySymbol := none

def exampleVWTv2 : VWT where
  magic := FMX1_MAGIC
  size := 24
  align := 8
  fieldOffset := fun f =>
    if f = 1 then some 0 else if f = 2 then some 8 else if f = 0 then some 16 else none
  fieldSize := fun f =>
    if f = 1 then some 8 else if f = 2 then some 4 else if f = 0 then some 8 else none
  hasDestructor := true
  destroySymbol := some 1001

theorem vwt_reorder_and_add_field_safe :
    ABICompatibleEvolution exampleVWTv1 exampleVWTv2 [0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro fid; dsimp only [exampleVWTv1]
      by_cases h0 : fid = 0 <;> by_cases h1 : fid = 1 <;> simp [h0, h1]
    · intro fid off sz ho hs
      dsimp only [exampleVWTv1] at ho hs ⊢
      by_cases h0 : fid = 0
      · subst h0; simp at ho hs; omega
      · by_cases h1 : fid = 1
        · subst h1; simp at ho hs; omega
        · simp [h0, h1] at ho
    · intro f1 f2 o1 s1 o2 s2 hne ho1 hs1 ho2 hs2
      dsimp only [exampleVWTv1] at ho1 hs1 ho2 hs2
      by_cases h10 : f1 = 0 <;> by_cases h11 : f1 = 1 <;>
        by_cases h20 : f2 = 0 <;> by_cases h21 : f2 = 1 <;>
        simp_all <;> omega
    · intro hd; simp [exampleVWTv1] at hd
  · refine ⟨rfl, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro fid; dsimp only [exampleVWTv2]
      by_cases h1 : fid = 1 <;> by_cases h2 : fid = 2 <;>
        by_cases h0 : fid = 0 <;> simp [h1, h2, h0]
    · intro fid off sz ho hs
      dsimp only [exampleVWTv2] at ho hs ⊢
      by_cases h1 : fid = 1
      · subst h1; simp at ho hs; omega
      · by_cases h2 : fid = 2
        · subst h2; simp at ho hs; omega
        · by_cases h0 : fid = 0
          · subst h0; simp at ho hs; omega
          · simp [h1, h2, h0] at ho
    · intro f1 f2 o1 s1 o2 s2 hne ho1 hs1 ho2 hs2
      dsimp only [exampleVWTv2] at ho1 hs1 ho2 hs2
      grind
    · intro _; rfl
  · intro fid hmem sz hsz1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [exampleVWTv1, exampleVWTv2] at hsz1 ⊢ <;> exact hsz1

/-! ## Fermix ABI v1.0 Guarantees (`fermix#124`: B4, B8, B10, B16–B26) -/

/-- Canonical ABI v1.0 VWT magic constant `0x464D5831` (`"FMX1"`). -/
def VWT_V1_MAGIC : Nat := 0x464D5831

/-- Canonical ABI major version (`1` for ABI 1.x). -/
def ABI_V1_MAJOR : Nat := 1

/-- Exact byte size of `FmxAbiHeader` (`4 + 2 + 2 + 4 + 4 = 16` bytes, align 4, zero implicit padding). -/
def ABI_HEADER_BYTES : Nat := 16

/-- Exact minimum byte size of `fermix_vwt_t` on LP64/LLP64 (`ptrSize = 8`): `80 + 6*8 + 16 = 144` bytes. -/
def minVwtSizeLP64 : Nat := 144

/-- Exact minimum byte size of `fermix_vwt_t` on ILP32 (`ptrSize = 4`): `80 + 6*4 + 16 = 120` bytes. -/
def minVwtSizeILP32 : Nat := 120

/-- Exact minimum byte size of `fermix_vwt_t` parameterized by pointer width (`8` → 144B, `4` → 120B). -/
def minVwtSizeFor (ptrSize : Nat) : Nat := 96 + 6 * ptrSize

/-- Canonical LP64 minimum byte size of a valid Fermix ABI v1.0 `fermix_vwt_t`. -/
def minVwtSize : Nat := minVwtSizeLP64

/-- Low-16-bit COMPAT flag indicating trivial bitwise copyability and no-op drop. -/
def FERMIX_VWT_FLAG_TRIVIAL : Nat := 1

/-- Extract the low 16-bit `COMPAT` flag half (older consumers may safely ignore unknown bits). -/
def compatFlags (flags : Nat) : Nat := flags % 65536

/-- Extract the high 16-bit `INCOMPAT` flag half (any non-zero bit requires consumer rejection). -/
def incompatFlags (flags : Nat) : Nat := flags / 65536

/-- Canonical 16-byte `FmxAbiHeader` prefix shared by `fermix_vwt_t` and `FmxPwtHeader`
(offset 0, align 4, zero implicit padding):
- offset `0..4`: `abi_magic : u32 = 0x464D5831` (`"FMX1"`)
- offset `4..6`: `abi_major : u16 = 1`
- offset `6..8`: `abi_minor : u16 = 0`
- offset `8..12`: `struct_bytes : u32` (validated with `>= minBytes`)
- offset `12..16`: `flags : u32` (immutable post-release; high 16 bits are `INCOMPAT`) -/
structure FmxAbiHeader where
  abi_magic : Nat := VWT_V1_MAGIC
  abi_major : Nat := ABI_V1_MAJOR
  abi_minor : Nat := 0
  struct_bytes : Nat
  flags : Nat := 0
  deriving DecidableEq, Repr

/-- Compatibility validation predicate for `FmxAbiHeader` against `minBytes`:
exact `"FMX1"` magic, major version `1`, 16-bit `abi_minor`, `struct_bytes ≥ minBytes`,
and zero `INCOMPAT` flag bits. -/
def abiHeaderValid (minBytes : Nat) (h : FmxAbiHeader) : Bool :=
  (h.abi_magic == VWT_V1_MAGIC) &&
  (h.abi_major == ABI_V1_MAJOR) &&
  (h.abi_minor < 65536) &&
  (h.struct_bytes >= minBytes) &&
  (incompatFlags h.flags == 0)

/-- Theorem (`abi_header_zero_padding_layout`): every field of the 16-byte `FmxAbiHeader`
sits at its exact natural alignment boundary with zero implicit internal or tail padding. -/
theorem abi_header_zero_padding_layout :
    let offMagic := 0
    let offMajor := offMagic + 4
    let offMinor := offMajor + 2
    let offStructBytes := offMinor + 2
    let offFlags := offStructBytes + 4
    let totalBytes := offFlags + 4
    offMagic = 0 ∧ offMagic % 4 = 0 ∧
    offMajor = 4 ∧ offMajor % 2 = 0 ∧
    offMinor = 6 ∧ offMinor % 2 = 0 ∧
    offStructBytes = 8 ∧ offStructBytes % 4 = 0 ∧
    offFlags = 12 ∧ offFlags % 4 = 0 ∧
    totalBytes = ABI_HEADER_BYTES ∧
    totalBytes = 16 ∧
    totalBytes % 4 = 0 ∧
    totalBytes % 8 = 0 := by
  decide

/-- Fermix ABI 1.0 pre-freeze `fermix_vwt_t` Value Witness Table header descriptor (align 8,
zero implicit padding on both LP64 = 144B and ILP32 = 120B):
- `header : FmxAbiHeader` (`0..16`)
- `proof_alg : u16` (`16..18`), `pad0 : u16 = 0` (`18..20`), `pad1 : u32 = 0` (`20..24`)
- `size : u64` (`24..32`), `align : u64` (`32..40`), `stride : u64` (`40..48`)
- `proof_hash[32]` (`48..80`)
- 6 lifecycle fn ptrs (`80..80 + 6 * ptrSize`)
- `reserved[2] : u64[2]` (LP64: `128..144`, total 144B; ILP32: `104..120`, total 120B) -/
structure VwtHeader where
  header : FmxAbiHeader
  proof_alg : Nat := 0
  pad0 : Nat := 0
  pad1 : Nat := 0
  size : Nat
  align : Nat
  stride : Nat
  hasDropFn : Bool
  reserved0 : Nat := 0
  reserved1 : Nat := 0
  deriving DecidableEq, Repr

/-- Compatibility predicate checked by an ABI 1.0 consumer for pointer width `ptrSize`
before loading a `VwtHeader`: `header.abi_magic = 0x464D5831`, `header.abi_major = 1`,
`header.abi_minor < 65536`, `header.struct_bytes ≥ minVwtSizeFor ptrSize`, and `incompatFlags = 0`. -/
def vwtCompatibleFor (ptrSize : Nat) (hdr : VwtHeader) : Bool :=
  abiHeaderValid (minVwtSizeFor ptrSize) hdr.header

/-- Canonical LP64 compatibility predicate (`minVwtSize = 144`). -/
def vwtCompatible (hdr : VwtHeader) : Bool :=
  vwtCompatibleFor 8 hdr

/-- Theorem (`vwt_compat_load_safe_for`): exact specification of `vwtCompatibleFor`. -/
theorem vwt_compat_load_safe_for (ptrSize : Nat) (hdr : VwtHeader) :
    vwtCompatibleFor ptrSize hdr = true ↔
      hdr.header.abi_magic = VWT_V1_MAGIC ∧
      hdr.header.abi_major = ABI_V1_MAJOR ∧
      hdr.header.abi_minor < 65536 ∧
      hdr.header.struct_bytes ≥ minVwtSizeFor ptrSize ∧
      incompatFlags hdr.header.flags = 0 := by
  simp [vwtCompatibleFor, abiHeaderValid, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Theorem (`vwt_compat_load_safe`): an ABI 1.0 LP64 consumer safely loads a `VwtHeader`
if and only if `abi_magic = 0x464D5831`, `abi_major = 1`, `abi_minor < 65536`,
`struct_bytes ≥ minVwtSize`, and `incompatFlags = 0`. -/
theorem vwt_compat_load_safe (hdr : VwtHeader) :
    vwtCompatible hdr = true ↔
      hdr.header.abi_magic = VWT_V1_MAGIC ∧
      hdr.header.abi_major = ABI_V1_MAJOR ∧
      hdr.header.abi_minor < 65536 ∧
      hdr.header.struct_bytes ≥ minVwtSize ∧
      incompatFlags hdr.header.flags = 0 :=
  vwt_compat_load_safe_for 8 hdr

/-- Theorem (`vwt_incompat_flag_rejected`): any non-zero high-16-bit `INCOMPAT` flag
deterministically rejects the `VwtHeader`. -/
theorem vwt_incompat_flag_rejected (hdr : VwtHeader)
    (hIncompat : incompatFlags hdr.header.flags ≠ 0) :
    vwtCompatible hdr = false := by
  simp [vwtCompatible, vwtCompatibleFor, abiHeaderValid, hIncompat]

/-- Corollary: any `flags ≥ 65536` sets at least one high-16-bit `INCOMPAT` bit and is rejected. -/
theorem vwt_incompat_high_bit_rejected (hdr : VwtHeader)
    (hHigh : 65536 ≤ hdr.header.flags) :
    vwtCompatible hdr = false := by
  apply vwt_incompat_flag_rejected
  unfold incompatFlags
  omega

/-! ### `size` / `align` / `stride` & `FERMIX_VWT_FLAG_TRIVIAL` -/

/-- Round `size` up to the nearest multiple of `align` (identity when `align = 0`). -/
def alignUp (size align : Nat) : Nat :=
  if align == 0 then size
  else ((size + align - 1) / align) * align

/-- ABI v1.0 element stride for a type of given `size` and `align`. -/
def vwtStride (size align : Nat) : Nat := alignUp size align

/-- Theorem (`alignUp_ge`): rounding up never shrinks `size`. -/
theorem alignUp_ge (size align : Nat) : size ≤ alignUp size align := by
  unfold alignUp
  cases h : (align == 0) with
  | true => simp
  | false =>
      have hpos : 0 < align := by
        cases align with
        | zero => simp at h
        | succ n => exact Nat.succ_pos n
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv := Nat.div_add_mod (size + align - 1) align
      have hmod := Nat.mod_lt (size + align - 1) hpos
      rw [Nat.mul_comm]
      omega

/-- Theorem (`alignUp_dvd`): for any positive alignment, `alignUp size align` is divisible by `align`. -/
theorem alignUp_dvd (size align : Nat) (hpos : 0 < align) :
    align ∣ alignUp size align := by
  unfold alignUp
  have hne : (align == 0) = false := by
    cases align with
    | zero => omega
    | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.dvd_mul_left align ((size + align - 1) / align)

/-- Predicate testing whether `FERMIX_VWT_FLAG_TRIVIAL` is set in the low-16-bit `COMPAT` half. -/
def hasTrivialFlag (hdr : VwtHeader) : Bool :=
  (compatFlags hdr.header.flags &&& FERMIX_VWT_FLAG_TRIVIAL) != 0

/-- Observable outcome of a VWT copy-and-drop operation: resulting byte payload and
number of `drop_fn` invocations executed. -/
structure CopyDropOutcome (α : Type) where
  dst : α
  dropCalls : Nat
  deriving DecidableEq, Repr

/-- Bitwise `memcpy` on a raw byte sequence is value-preserving. -/
def memcpyBytes (bytes : List Nat) : List Nat := bytes

/-- VWT copy-and-drop dispatch: when `FERMIX_VWT_FLAG_TRIVIAL` is set, uses bulk `memcpy`
and elides `drop_fn` (`dropCalls = 0`); otherwise invokes `drop_fn` (`dropCalls = 1`). -/
def vwtBulkCopyDrop (hdr : VwtHeader) (bytes : List Nat) : CopyDropOutcome (List Nat) :=
  if hasTrivialFlag hdr then
    { dst := memcpyBytes bytes, dropCalls := 0 }
  else
    { dst := memcpyBytes bytes, dropCalls := 1 }

/-- Theorem (`trivial_vwt_bitwise_drop_equiv`): when `FERMIX_VWT_FLAG_TRIVIAL` is set,
bulk `memcpy` + no-op drop preserves value semantics identically without calling `drop_fn`. -/
theorem trivial_vwt_bitwise_drop_equiv
    (hdr : VwtHeader) (bytes : List Nat)
    (htriv : hasTrivialFlag hdr = true) :
    vwtBulkCopyDrop hdr bytes = { dst := bytes, dropCalls := 0 } := by
  simp [vwtBulkCopyDrop, memcpyBytes, htriv]

/-! ### "Born Frozen" Evolution Law -/

/-- Publication layout commitment of a public Fermix type. -/
inductive TypeEvolutionKind where
  | frozen
  | resilient
  deriving DecidableEq, Repr

/-- Compatibility check under the "Born Frozen" evolution law: a published public type's
evolution kind cannot change across ABI versions. -/
def evolutionCompatible (oldKind newKind : TypeEvolutionKind) : Bool :=
  oldKind == newKind

/-- Theorem (`born_frozen_immutable`): changing a published public type between `.frozen`
and `.resilient` in either direction is always rejected by `evolutionCompatible`. -/
theorem born_frozen_immutable (oldKind newKind : TypeEvolutionKind) :
    evolutionCompatible oldKind newKind = true ↔ oldKind = newKind := by
  cases oldKind <;> cases newKind <;> simp [evolutionCompatible]

/-- Concrete positive witness: `.frozen → .frozen` is ABI-compatible. -/
theorem born_frozen_preserved : evolutionCompatible .frozen .frozen = true := rfl

/-- Concrete positive witness: `.resilient → .resilient` is ABI-compatible. -/
theorem born_resilient_preserved : evolutionCompatible .resilient .resilient = true := rfl

/-- Concrete counterexample: `.frozen → .resilient` is rejected. -/
theorem born_frozen_to_resilient_rejected :
    evolutionCompatible .frozen .resilient = false := rfl

/-- Concrete counterexample: `.resilient → .frozen` is rejected. -/
theorem born_resilient_to_frozen_rejected :
    evolutionCompatible .resilient .frozen = false := rfl

/-! ### ZST Erasure, No-Unwind `T ! E` 16B Tagged Union, & `FmxClosure` 16B Pair -/

/-- ABI parameter descriptor with unique identifier and byte size (`0` for ZSTs / stateless capabilities). -/
structure AbiParam where
  paramId : Nat
  byteSize : Nat
  deriving DecidableEq, Repr

/-- True iff `p` is a zero-sized type (ZST) or stateless capability parameter. -/
def isZstParam (p : AbiParam) : Bool := p.byteSize == 0

/-- Erase all 0-byte ZST and stateless capability parameters prior to lowering. -/
def eraseZstParams (params : List AbiParam) : List AbiParam :=
  params.filter (fun p => !isZstParam p)

/-- Assign sequential ABI register/stack slot indices to non-ZST parameters, skipping ZSTs. -/
def assignAbiSlotsAux (nextSlot : Nat) : List AbiParam → List (Nat × Nat)
  | [] => []
  | p :: rest =>
      if isZstParam p then
        assignAbiSlotsAux nextSlot rest
      else
        (p.paramId, nextSlot) :: assignAbiSlotsAux (nextSlot + 1) rest

/-- Entry point for ABI register/stack slot assignment starting from slot `0`. -/
def assignAbiSlots (params : List AbiParam) : List (Nat × Nat) :=
  assignAbiSlotsAux 0 params

theorem assignAbiSlotsAux_erase (nextSlot : Nat) (params : List AbiParam) :
    assignAbiSlotsAux nextSlot (eraseZstParams params) = assignAbiSlotsAux nextSlot params := by
  induction params generalizing nextSlot with
  | nil => rfl
  | cons p rest ih =>
      unfold eraseZstParams
      cases h : isZstParam p with
      | true =>
          simp [List.filter, h, assignAbiSlotsAux]
          exact ih nextSlot
      | false =>
          simp [List.filter, h, assignAbiSlotsAux]
          exact ih (nextSlot + 1)

/-- Theorem (`zst_register_erasure_preserves_abi_slots`): erasing 0-byte ZST and stateless
capability parameters preserves the exact register/stack slot assignment for all remaining parameters. -/
theorem zst_register_erasure_preserves_abi_slots (params : List AbiParam) :
    assignAbiSlots (eraseZstParams params) = assignAbiSlots params :=
  assignAbiSlotsAux_erase 0 params

/-- No-unwind `T ! E` 16-byte tagged union (`is_ok = 1` selects `okPayload`; `is_ok = 0` selects `errPayload`). -/
structure ResultTaggedUnion (T E : Type) where
  is_ok : Nat
  okPayload : T
  errPayload : E
  sizeBytes : Nat := 16

/-- Read the `ok` payload iff the discriminant `is_ok = 1`. -/
def readOkPayload {T E : Type} (r : ResultTaggedUnion T E) : Option T :=
  if r.is_ok == 1 then some r.okPayload else none

/-- Read the `err` payload iff the discriminant `is_ok = 0`. -/
def readErrPayload {T E : Type} (r : ResultTaggedUnion T E) : Option E :=
  if r.is_ok == 0 then some r.errPayload else none

/-- Theorem (`no_unwind_result_union_disjoint`): in the 16-byte no-unwind `T ! E` tagged union,
`is_ok = 1` reads only `okPayload`, `is_ok = 0` reads only `errPayload`, and never both. -/
theorem no_unwind_result_union_disjoint {T E : Type} (r : ResultTaggedUnion T E) :
    (r.is_ok = 1 → readOkPayload r = some r.okPayload ∧ readErrPayload r = none) ∧
    (r.is_ok = 0 → readOkPayload r = none ∧ readErrPayload r = some r.errPayload) ∧
    ¬ ((readOkPayload r).isSome = true ∧ (readErrPayload r).isSome = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [readOkPayload, readErrPayload, h]
  · intro h; simp [readOkPayload, readErrPayload, h]
  · intro ⟨hok, herr⟩
    unfold readOkPayload at hok
    unfold readErrPayload at herr
    split at hok <;> split at herr <;> simp_all

/-- Non-escaping 16-byte thick closure pair `{fn_ptr, ctx_ptr}` bound to a lexical borrow scope
`[scopeStart, scopeEnd)`. -/
structure FmxClosure where
  fn_ptr : Nat
  ctx_ptr : Nat
  scopeStart : Nat
  scopeEnd : Nat
  fnPtrBytes : Nat := 8
  ctxPtrBytes : Nat := 8
  deriving DecidableEq, Repr

/-- Total ABI byte size of an `FmxClosure` thick pointer pair. -/
def fmxClosureSize (c : FmxClosure) : Nat := c.fnPtrBytes + c.ctxPtrBytes

/-- A thick closure pair is valid at execution point `t` iff `fn_ptr ≠ 0` and `t` lies
strictly within its lexical borrow scope `[scopeStart, scopeEnd)`. -/
def closureValidAt (c : FmxClosure) (t : Nat) : Prop :=
  c.fn_ptr ≠ 0 ∧ c.scopeStart ≤ t ∧ t < c.scopeEnd

/-- A thick closure escapes its borrow scope at point `t` iff `t < scopeStart ∨ scopeEnd ≤ t`. -/
def closureEscapesAt (c : FmxClosure) (t : Nat) : Prop :=
  t < c.scopeStart ∨ c.scopeEnd ≤ t

/-- Theorem (`thick_closure_pair_non_escaping`): a standard 16-byte `{fn_ptr, ctx_ptr}`
`FmxClosure` pair is strictly 16 bytes wide and remains valid strictly within its lexical
borrow scope — never valid if it escapes. -/
theorem thick_closure_pair_non_escaping (c : FmxClosure) (t : Nat)
    (hStd : c.fnPtrBytes = 8 ∧ c.ctxPtrBytes = 8) :
    fmxClosureSize c = 16 ∧
    (closureValidAt c t → ¬ closureEscapesAt c t) ∧
    (closureEscapesAt c t → ¬ closureValidAt c t) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fmxClosureSize, hStd.1, hStd.2]
  · intro ⟨_, hlo, hhi⟩ hesc
    rcases hesc with hlt | hge <;> omega
  · intro hesc ⟨_, hlo, hhi⟩
    rcases hesc with hlt | hge <;> omega


/-! ### B26 `.fmxi` Stable Module Interface Compatibility (Wave 14) -/

/-- Canonical `.fmxi` module interface ABI version string (`"FMX1"`, B26). -/
def FMXI_ABI_VERSION : String := "FMX1"

/-- Linkage visibility of a symbol inside a compiled Fermix module. -/
inductive SymbolVisibility where
  | pubExport
  | internalHidden
  | monomorphizedInternal
  deriving DecidableEq, Repr

/-- An exported symbol entry in a `.fmxi` stable module interface (B26). -/
structure FmxiSymbol where
  name : String
  signature : String
  visibility : SymbolVisibility
  deriving DecidableEq, Repr

/-- A public type entry in a `.fmxi` module interface's `TypeEvolutionKind` table. -/
structure FmxiTypeEntry where
  typeName : String
  evolutionKind : TypeEvolutionKind
  deriving DecidableEq, Repr

/-- B26 `.fmxi` stable module interface descriptor: ABI version (`"FMX1"`),
exported symbol table, and public `TypeEvolutionKind` table. -/
structure FmxiExport where
  abiVersion : String
  symbols : List FmxiSymbol
  typeTable : List FmxiTypeEntry
  deriving DecidableEq, Repr

/-- Well-formedness of a `.fmxi` export: ABI version equals `"FMX1"` and every exported
symbol has `.pubExport` visibility (never leaking internal hidden or monomorphized symbols). -/
def FmxiExport.valid (iface : FmxiExport) : Bool :=
  (iface.abiVersion == FMXI_ABI_VERSION) &&
  iface.symbols.all (fun s => s.visibility == .pubExport)

/-- B26 `.fmxi` ABI-compatibility predicate for module evolution `oldIface → newIface`:
1. Both interfaces are valid (`abiVersion = "FMX1"`, no leaked internal/monomorphized symbols).
2. Every exported symbol in `oldIface` is preserved in `newIface` with exact matching name,
   signature, and `.pubExport` visibility.
3. Every public type in `oldIface.typeTable` is preserved in `newIface.typeTable` with a
   compatible `TypeEvolutionKind` (enforcing "Born Frozen" immutability). -/
def fmxiExportCompatible (oldIface newIface : FmxiExport) : Bool :=
  oldIface.valid &&
  newIface.valid &&
  oldIface.symbols.all (fun s =>
    newIface.symbols.any (fun s' =>
      (s'.name == s.name) && (s'.signature == s.signature) && (s'.visibility == .pubExport))) &&
  oldIface.typeTable.all (fun t =>
    newIface.typeTable.any (fun t' =>
      (t'.typeName == t.typeName) && evolutionCompatible t.evolutionKind t'.evolutionKind))

/-- Main Theorem (`fmxi_export_compat_preserves_abi`, B26):
Any compatible `.fmxi` evolution `oldIface → newIface` preserves `"FMX1"` ABI versioning,
preserves every exported symbol signature and `.pubExport` visibility, preserves every
`Born Frozen` / `resilient` `TypeEvolutionKind` entry identically, and guarantees that
`newIface` never leaks `.internalHidden` or `.monomorphizedInternal` symbols. -/
theorem fmxi_export_compat_preserves_abi
    (oldIface newIface : FmxiExport)
    (hCompat : fmxiExportCompatible oldIface newIface = true) :
    oldIface.abiVersion = FMXI_ABI_VERSION ∧
    newIface.abiVersion = FMXI_ABI_VERSION ∧
    (∀ s ∈ oldIface.symbols,
      s.visibility = .pubExport ∧
      ∃ s' ∈ newIface.symbols,
        s'.name = s.name ∧ s'.signature = s.signature ∧ s'.visibility = .pubExport) ∧
    (∀ t ∈ oldIface.typeTable,
      ∃ t' ∈ newIface.typeTable,
        t'.typeName = t.typeName ∧ t'.evolutionKind = t.evolutionKind) ∧
    (∀ s ∈ newIface.symbols,
      s.visibility = .pubExport ∧
      s.visibility ≠ .internalHidden ∧
      s.visibility ≠ .monomorphizedInternal) := by
  unfold fmxiExportCompatible at hCompat
  simp only [Bool.and_eq_true, FmxiExport.valid, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hCompat
  rcases hCompat with ⟨⟨⟨⟨hOldVer, hOldVis⟩, ⟨hNewVer, hNewVis⟩⟩, hSyms⟩, hTypes⟩
  refine ⟨hOldVer, hNewVer, ?_, ?_, ?_⟩
  · intro s hs
    have hOldPub : s.visibility = .pubExport := hOldVis s hs
    rcases hSyms s hs with ⟨s', hs'Mem, ⟨hName, hSig⟩, hVis⟩
    exact ⟨hOldPub, s', hs'Mem, hName, hSig, hVis⟩
  · intro t ht
    rcases hTypes t ht with ⟨t', ht'Mem, hTName, hEvo⟩
    have hKindEq : t.evolutionKind = t'.evolutionKind :=
      (born_frozen_immutable t.evolutionKind t'.evolutionKind).mp hEvo
    exact ⟨t', ht'Mem, hTName, hKindEq.symm⟩
  · intro s hs
    have hPub : s.visibility = .pubExport := hNewVis s hs
    refine ⟨hPub, ?_, ?_⟩
    · rw [hPub]; intro h; cases h
    · rw [hPub]; intro h; cases h

/-- Concrete positive witness: additive `.fmxi` evolution (adding a new public symbol and
a new resilient public type) preserves `"FMX1"` ABI compatibility. -/
theorem fmxi_export_additive_evolution_compat :
    let v1 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let v2 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [
        { name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport },
        { name := "fmx_sub", signature := "(i64,i64)->i64", visibility := .pubExport }
      ]
      typeTable := [
        { typeName := "Point", evolutionKind := .frozen },
        { typeName := "Config", evolutionKind := .resilient }
      ]
    }
    fmxiExportCompatible v1 v2 = true := by
  decide

/-- Concrete negative witness: leaking `.internalHidden` or `.monomorphizedInternal` symbols
into a `.fmxi` interface is deterministically rejected. -/
theorem fmxi_export_rejects_leaked_internal_and_monomorph_symbols :
    let v1 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let leakedHidden : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [
        { name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport },
        { name := "_fmx_helper", signature := "()->void", visibility := .internalHidden }
      ]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let leakedMono : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [
        { name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport },
        { name := "fmx_vec_push$i64", signature := "(ptr,i64)->void", visibility := .monomorphizedInternal }
      ]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    fmxiExportCompatible v1 leakedHidden = false ∧
    fmxiExportCompatible v1 leakedMono = false := by
  decide

/-- Concrete negative witness: mutating an exported symbol signature or flipping a
`Born Frozen` type to `.resilient` is deterministically rejected. -/
theorem fmxi_export_rejects_born_frozen_flip_and_sig_break :
    let v1 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let brokenSig : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i32,i32)->i32", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let flippedFrozen : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .resilient }]
    }
    fmxiExportCompatible v1 brokenSig = false ∧
    fmxiExportCompatible v1 flippedFrozen = false := by
  decide


/-! ### `fermix#138` Phase 0 Pre-Freeze `fermix_vwt_t` Hardening (`abi_minor`, `proof_alg`, `reserved[2]`) -/

/-- `proof_alg` enum values paired with `proof_hash[32]` (`fermix#138` Phase 0 V1). -/
def PROOF_ALG_NONE : Nat := 0
def PROOF_ALG_SHA256 : Nat := 1
def PROOF_ALG_BLAKE3 : Nat := 2

/-- True iff `alg` is a recognized `fermix#138` Phase 0 `proof_alg` code (`0..2`). -/
def vwtProofAlgValid (alg : Nat) : Bool :=
  alg == PROOF_ALG_NONE || alg == PROOF_ALG_SHA256 || alg == PROOF_ALG_BLAKE3

/-- Strict zero-initialization contract for explicit padding (`_pad0`, `_pad1`) and
`reserved[2]` (`fermix#138` Phase 0 V2): producers MUST zero all padding and reserved words;
consumers MUST NOT read `reserved[2]` unless guarded by a feature flag. -/
def vwtReservedZero (hdr : VwtHeader) : Bool :=
  (hdr.pad0 == 0) && (hdr.pad1 == 0) && (hdr.reserved0 == 0) && (hdr.reserved1 == 0)

/-- Full ABI 1.0 pre-freeze hardened `VwtHeader` validity check parameterized by `ptrSize`:
`FmxAbiHeader` validation (`struct_bytes ≥ minVwtSizeFor ptrSize`), valid `proof_alg`,
zeroed `_pad0`/`_pad1`, and zeroed `reserved[2]`. -/
def vwtPhase0HardenedFor (ptrSize : Nat) (hdr : VwtHeader) : Bool :=
  vwtCompatibleFor ptrSize hdr &&
  vwtProofAlgValid hdr.proof_alg &&
  vwtReservedZero hdr

/-- Canonical LP64 hardened `VwtHeader` validity check (`struct_bytes ≥ 144`). -/
def vwtPhase0Hardened (hdr : VwtHeader) : Bool :=
  vwtPhase0HardenedFor 8 hdr

/-- Theorem (`vwt_phase0_zero_padding_layout`): full `fermix_vwt_t` layout with `FmxAbiHeader`
(`0..16`), `proof_alg` (`16..18`), `_pad0` (`18..20`), `_pad1` (`20..24`), `size`/`align`/`stride`
(`24..48`), `proof_hash[32]` (`48..80`), 6 lifecycle fn ptrs (`80..80+6*ptrSize`), and
`reserved[2]` (`u64[2]`) has zero implicit padding on both LP64 (144B) and ILP32 (120B). -/
theorem vwt_phase0_zero_padding_layout :
    let offHeader := 0
    let offProofAlg := offHeader + ABI_HEADER_BYTES
    let offPad0 := offProofAlg + 2
    let offPad1 := offPad0 + 2
    let offSize := offPad1 + 4
    let offAlign := offSize + 8
    let offStride := offAlign + 8
    let offHash := offStride + 8
    let offFns := offHash + 32
    let offReservedLP64 := offFns + 6 * 8
    let totalLP64 := offReservedLP64 + 16
    let offReservedILP32 := offFns + 6 * 4
    let totalILP32 := offReservedILP32 + 16
    offProofAlg = 16 ∧ offProofAlg % 2 = 0 ∧
    offPad0 = 18 ∧ offPad0 % 2 = 0 ∧
    offPad1 = 20 ∧ offPad1 % 4 = 0 ∧
    offSize = 24 ∧ offSize % 8 = 0 ∧
    offAlign = 32 ∧ offAlign % 8 = 0 ∧
    offStride = 40 ∧ offStride % 8 = 0 ∧
    offHash = 48 ∧ offFns = 80 ∧
    offFns % 8 = 0 ∧ offFns % 4 = 0 ∧
    offReservedLP64 = 128 ∧ offReservedLP64 % 8 = 0 ∧
    totalLP64 = minVwtSizeLP64 ∧ totalLP64 = minVwtSizeFor 8 ∧ totalLP64 % 8 = 0 ∧
    offReservedILP32 = 104 ∧ offReservedILP32 % 8 = 0 ∧
    totalILP32 = minVwtSizeILP32 ∧ totalILP32 = minVwtSizeFor 4 ∧ totalILP32 % 8 = 0 := by
  decide

/-- Theorem (`vwt_phase0_hardened_iff`): exact specification of `vwtPhase0Hardened` (LP64, 144B). -/
theorem vwt_phase0_hardened_iff (hdr : VwtHeader) :
    vwtPhase0Hardened hdr = true ↔
      hdr.header.abi_magic = VWT_V1_MAGIC ∧
      hdr.header.abi_major = ABI_V1_MAJOR ∧
      hdr.header.abi_minor < 65536 ∧
      hdr.header.struct_bytes ≥ minVwtSize ∧
      incompatFlags hdr.header.flags = 0 ∧
      (hdr.proof_alg = PROOF_ALG_NONE ∨
       hdr.proof_alg = PROOF_ALG_SHA256 ∨
       hdr.proof_alg = PROOF_ALG_BLAKE3) ∧
      hdr.pad0 = 0 ∧
      hdr.pad1 = 0 ∧
      hdr.reserved0 = 0 ∧
      hdr.reserved1 = 0 := by
  simp only [vwtPhase0Hardened, vwtPhase0HardenedFor, vwtCompatibleFor, abiHeaderValid,
    vwtProofAlgValid, vwtReservedZero, minVwtSize, minVwtSizeLP64, minVwtSizeFor,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    and_assoc, or_assoc, ge_iff_le]

/-- Theorem (`vwt_phase0_nonzero_reserved_rejected`): any non-zero padding or `reserved[2]` word
violates the pre-freeze zero-init contract and is deterministically rejected. -/
theorem vwt_phase0_nonzero_reserved_rejected (hdr : VwtHeader)
    (hNonZero : hdr.pad0 ≠ 0 ∨ hdr.pad1 ≠ 0 ∨ hdr.reserved0 ≠ 0 ∨ hdr.reserved1 ≠ 0) :
    vwtPhase0Hardened hdr = false := by
  cases h : vwtPhase0Hardened hdr with
  | false => rfl
  | true =>
      have hspec := (vwt_phase0_hardened_iff hdr).mp h
      rcases hNonZero with hp0 | hp1 | h0 | h1
      · exact absurd hspec.2.2.2.2.2.2.1 hp0
      · exact absurd hspec.2.2.2.2.2.2.2.1 hp1
      · exact absurd hspec.2.2.2.2.2.2.2.2.1 h0
      · exact absurd hspec.2.2.2.2.2.2.2.2.2 h1

/-- Theorem (`vwt_phase0_invalid_proof_alg_rejected`): any unrecognized `proof_alg > 2`
is deterministically rejected. -/
theorem vwt_phase0_invalid_proof_alg_rejected (hdr : VwtHeader)
    (hBad : hdr.proof_alg > PROOF_ALG_BLAKE3) :
    vwtPhase0Hardened hdr = false := by
  cases h : vwtPhase0Hardened hdr with
  | false => rfl
  | true =>
      have hspec := (vwt_phase0_hardened_iff hdr).mp h
      simp only [PROOF_ALG_NONE, PROOF_ALG_SHA256, PROOF_ALG_BLAKE3] at hspec hBad
      omega

end FermixFormal.ResilientABI
