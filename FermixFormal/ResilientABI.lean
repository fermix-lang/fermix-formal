import FermixFormal.Types
import FermixFormal.AbiLayoutCore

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

/-- Low-16-bit COMPAT flag indicating bitwise relocatability (take via `memcpy`/`memmove`). -/
def FERMIX_VWT_FLAG_BITWISE_TAKABLE : Nat := 2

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

/-! ### `FmxAbiHeader.flags` Dual-Half Mask Algebra & Option (b) `FmxClosureVTable` -/

/-- Low-16-bit `COMPAT_MASK` (`0x0000FFFF`): unknown bits are safely ignored by v1.0 consumers. -/
def COMPAT_MASK : UInt32 := 0x0000FFFF

/-- High-16-bit `INCOMPAT_MASK` (`0xFFFF0000`): any unknown set bit fails closed on v1.0 consumers. -/
def INCOMPAT_MASK : UInt32 := 0xFFFF0000

/-- Theorem (`compat_incompat_disjoint`): `COMPAT_MASK` and `INCOMPAT_MASK` share no bits. -/
theorem compat_incompat_disjoint : COMPAT_MASK &&& INCOMPAT_MASK = 0 := by
  decide

/-- Theorem (`compat_incompat_complete`): `COMPAT_MASK` and `INCOMPAT_MASK` partition all 32 bits. -/
theorem compat_incompat_complete : COMPAT_MASK ||| INCOMPAT_MASK = 0xFFFFFFFF := by
  decide

/-- Exact correspondence between `compatFlags` (Nat modulo `2^16`) and `COMPAT_MASK`. -/
theorem compatFlags_eq_mask (flags : UInt32) :
    compatFlags flags.toNat = (flags &&& COMPAT_MASK).toNat := by
  unfold compatFlags COMPAT_MASK
  rw [UInt32.toNat_and]
  have hmask : (0x0000FFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem testBit_eq_false_of_lt_pow {n i : Nat} (h : n < 2 ^ i) :
    n.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem testBit_incompatMask (i : Nat) :
    (0xFFFF0000 : Nat).testBit i = decide (16 ≤ i ∧ i < 32) := by
  by_cases hlt : i < 32
  · have hmem : ∀ k < 32, (0xFFFF0000 : Nat).testBit k = decide (16 ≤ k ∧ k < 32) := by
      decide
    exact hmem i hlt
  · have hge : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hfalse : (0xFFFF0000 : Nat).testBit i = false :=
      testBit_eq_false_of_lt_pow (Nat.lt_of_lt_of_le (by decide : 0xFFFF0000 < 2 ^ 32) hge)
    have hdec : decide (16 ≤ i ∧ i < 32) = false := by simp [hlt]
    rw [hfalse, hdec]

private theorem uint32_and_incompat_eq_zero_iff (flags : UInt32) :
    (flags &&& INCOMPAT_MASK) = 0 ↔ flags.toNat < 65536 := by
  constructor
  · intro h
    have hnat : flags.toNat &&& 0xFFFF0000 = 0 := by
      have := congrArg UInt32.toNat h
      simpa [UInt32.toNat_and, INCOMPAT_MASK] using this
    cases Nat.lt_or_ge flags.toNat 65536 with
    | inl hlt => exact hlt
    | inr hge =>
      exfalso
      have hdiv_pos : 0 < flags.toNat / 2 ^ 16 := by omega
      have hdiv_lt : flags.toNat / 2 ^ 16 < 2 ^ 16 := by
        have hfl : flags.toNat < 2 ^ 32 := flags.toNat_lt
        omega
      have hne : flags.toNat / 2 ^ 16 ≠ 0 := by omega
      have ⟨j, hj⟩ : ∃ j, (flags.toNat / 2 ^ 16).testBit j = true := by
        cases Classical.em (∃ j, (flags.toNat / 2 ^ 16).testBit j = true) with
        | inl hex => exact hex
        | inr hall =>
          exfalso
          apply hne
          apply Nat.eq_of_testBit_eq
          intro j
          simp only [Nat.zero_testBit]
          cases hb : (flags.toNat / 2 ^ 16).testBit j with
          | false => rfl
          | true => exact False.elim (hall ⟨j, hb⟩)
      have hj_lt : j < 16 := by
        cases Nat.lt_or_ge j 16 with
        | inl hlt => exact hlt
        | inr hgej =>
          have := testBit_eq_false_of_lt_pow
            (Nat.lt_of_lt_of_le hdiv_lt (Nat.pow_le_pow_right (by decide) hgej))
          rw [this] at hj
          cases hj
      have hbit : flags.toNat.testBit (16 + j) = true := by
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] at hj
        exact hj
      have hmask : (0xFFFF0000 : Nat).testBit (16 + j) = true := by
        rw [testBit_incompatMask]
        simp; omega
      have hzero : (flags.toNat &&& 0xFFFF0000).testBit (16 + j) = false := by
        rw [hnat]; simp
      rw [Nat.testBit_and, hbit, hmask] at hzero
      cases hzero
  · intro hlt
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change flags.toNat &&& 0xFFFF0000 = 0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_incompatMask, Nat.zero_testBit]
    by_cases h16 : 16 ≤ i
    · have hfl : flags.toNat.testBit i = false :=
        testBit_eq_false_of_lt_pow
          (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) h16))
      simp [hfl]
    · simp [h16]

/-- Exact correspondence between `incompatFlags = 0` and `(flags &&& INCOMPAT_MASK) = 0`. -/
theorem incompatFlags_eq_zero_iff_mask (flags : UInt32) :
    incompatFlags flags.toNat = 0 ↔ (flags &&& INCOMPAT_MASK) = 0 := by
  rw [uint32_and_incompat_eq_zero_iff]
  unfold incompatFlags
  omega

/-- Theorem (`abiHeaderValid_incompat_fail_closed`): setting any nonzero bit in `INCOMPAT_MASK`
forces the ABI 1.0 header validator to reject (`= false`). -/
theorem abiHeaderValid_incompat_fail_closed (minBytes : Nat) (h : FmxAbiHeader)
    (flags : UInt32) (hBad : (flags &&& INCOMPAT_MASK) ≠ 0) :
    abiHeaderValid minBytes { h with flags := flags.toNat } = false := by
  have hne : incompatFlags flags.toNat ≠ 0 := by
    intro hz
    exact hBad ((incompatFlags_eq_zero_iff_mask flags).mp hz)
  simp [abiHeaderValid, hne]

private theorem uint32_and_xor_incompat_eq_of_zero (flags delta : UInt32)
    (hCompat : (delta &&& INCOMPAT_MASK) = 0) :
    ((flags ^^^ delta) &&& INCOMPAT_MASK) = (flags &&& INCOMPAT_MASK) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((flags.toNat ^^^ delta.toNat) &&& 0xFFFF0000) = (flags.toNat &&& 0xFFFF0000)
  have hd : delta.toNat &&& 0xFFFF0000 = 0 := by
    have := congrArg UInt32.toNat hCompat
    simpa [UInt32.toNat_and, INCOMPAT_MASK] using this
  apply Nat.eq_of_testBit_eq
  intro i
  have hdi : (delta.toNat &&& 0xFFFF0000).testBit i = false := by
    rw [hd]; simp
  simp only [Nat.testBit_and, Nat.testBit_xor] at hdi ⊢
  cases hfb : flags.toNat.testBit i <;> cases hdb : delta.toNat.testBit i <;>
    cases hmb : (0xFFFF0000 : Nat).testBit i <;> simp_all

private theorem uint32_and_or_incompat_eq_zero (flags delta : UInt32)
    (hf : (flags &&& INCOMPAT_MASK) = 0) (hd : (delta &&& INCOMPAT_MASK) = 0) :
    ((flags ||| delta) &&& INCOMPAT_MASK) = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((flags.toNat ||| delta.toNat) &&& 0xFFFF0000) = 0
  have hfn : flags.toNat &&& 0xFFFF0000 = 0 := by
    have := congrArg UInt32.toNat hf
    simpa [UInt32.toNat_and, INCOMPAT_MASK] using this
  have hdn : delta.toNat &&& 0xFFFF0000 = 0 := by
    have := congrArg UInt32.toNat hd
    simpa [UInt32.toNat_and, INCOMPAT_MASK] using this
  apply Nat.eq_of_testBit_eq
  intro i
  have hfi : (flags.toNat &&& 0xFFFF0000).testBit i = false := by rw [hfn]; simp
  have hdi : (delta.toNat &&& 0xFFFF0000).testBit i = false := by rw [hdn]; simp
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hfi hdi ⊢
  cases hfb : flags.toNat.testBit i <;> cases hdb : delta.toNat.testBit i <;>
    cases hmb : (0xFFFF0000 : Nat).testBit i <;> simp_all

/-- Theorem (`abiHeaderValid_compat_xor_invariant`): flipping any subset of `COMPAT_MASK` bits
leaves `abiHeaderValid` strictly unchanged. -/
theorem abiHeaderValid_compat_xor_invariant (minBytes : Nat) (h : FmxAbiHeader)
    (flags delta : UInt32) (hCompat : (delta &&& INCOMPAT_MASK) = 0) :
    abiHeaderValid minBytes { h with flags := (flags ^^^ delta).toNat } =
      abiHeaderValid minBytes { h with flags := flags.toNat } := by
  have heq := uint32_and_xor_incompat_eq_of_zero flags delta hCompat
  have hbool : (incompatFlags (flags ^^^ delta).toNat == 0) = (incompatFlags flags.toNat == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, incompatFlags_eq_zero_iff_mask, heq]
  unfold abiHeaderValid
  dsimp only
  rw [hbool]

/-- Theorem (`abiHeaderValid_compat_or_mono`): setting any subset of `COMPAT_MASK` bits
monotonically preserves acceptance of a valid ABI 1.0 header. -/
theorem abiHeaderValid_compat_or_mono (minBytes : Nat) (h : FmxAbiHeader)
    (flags delta : UInt32) (hCompat : (delta &&& INCOMPAT_MASK) = 0)
    (hOk : abiHeaderValid minBytes { h with flags := flags.toNat } = true) :
    abiHeaderValid minBytes { h with flags := (flags ||| delta).toNat } = true := by
  simp only [abiHeaderValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk ⊢
  obtain ⟨⟨⟨⟨hMag, hMaj⟩, hMin⟩, hSz⟩, hInc⟩ := hOk
  refine ⟨⟨⟨⟨hMag, hMaj⟩, hMin⟩, hSz⟩, ?_⟩
  rw [incompatFlags_eq_zero_iff_mask] at hInc ⊢
  exact uint32_and_or_incompat_eq_zero flags delta hInc hCompat

/-- Minimal Option (b) ABI 1.0 `FmxClosureVTable`: 16-byte `FmxAbiHeader` followed strictly
by 2 function pointer slots (`drop`, `call`). Deliberately excludes `env_size`/`env_align`. -/
structure FmxClosureVTable where
  header : FmxAbiHeader
  drop : Nat
  call : Nat
  deriving DecidableEq, Repr

/-- Exact byte offset of `FmxClosureVTable.drop` (always `16`). -/
def closureVTableDropOffset : Nat := ABI_HEADER_BYTES

/-- Exact byte offset of `FmxClosureVTable.call` (`16 + ptrSize`). -/
def closureVTableCallOffset (ptrSize : Nat) : Nat := ABI_HEADER_BYTES + ptrSize

/-- Exact total byte size of `FmxClosureVTable` (`16 + 2 * ptrSize`). -/
def closureVTableSizeFor (ptrSize : Nat) : Nat := ABI_HEADER_BYTES + 2 * ptrSize

/-- ABI 1.0 header validation predicate for `FmxClosureVTable` at pointer width `ptrSize`. -/
def closureVTableHeaderValid (ptrSize : Nat) (vt : FmxClosureVTable) : Bool :=
  abiHeaderValid (closureVTableSizeFor ptrSize) vt.header

/-- Theorem (`closure_vtable_lp64_layout`): on LP64/LLP64 (`ptrSize = 8`), Option (b)
`FmxClosureVTable` places `header@0`, `drop@16`, `call@24` with exact total size `32` bytes,
natural alignment on every field, and zero implicit internal or tail padding. -/
theorem closure_vtable_lp64_layout :
    let offHeader := 0
    let offDrop := closureVTableDropOffset
    let offCall := closureVTableCallOffset 8
    let totalSize := closureVTableSizeFor 8
    offHeader = 0 ∧ offHeader % 8 = 0 ∧
    offDrop = 16 ∧ offDrop % 8 = 0 ∧
    offCall = 24 ∧ offCall % 8 = 0 ∧
    offDrop + 8 = offCall ∧
    offCall + 8 = totalSize ∧
    totalSize = 32 ∧ totalSize % 8 = 0 := by
  decide

/-- Theorem (`closure_vtable_ilp32_layout`): on ILP32/wasm32 (`ptrSize = 4`), Option (b)
`FmxClosureVTable` places `header@0`, `drop@16`, `call@20` with exact total size `24` bytes,
natural alignment on every field, and zero implicit internal or tail padding. -/
theorem closure_vtable_ilp32_layout :
    let offHeader := 0
    let offDrop := closureVTableDropOffset
    let offCall := closureVTableCallOffset 4
    let totalSize := closureVTableSizeFor 4
    offHeader = 0 ∧ offHeader % 4 = 0 ∧
    offDrop = 16 ∧ offDrop % 4 = 0 ∧
    offCall = 20 ∧ offCall % 4 = 0 ∧
    offDrop + 4 = offCall ∧
    offCall + 4 = totalSize ∧
    totalSize = 24 ∧ totalSize % 4 = 0 ∧ totalSize % 8 = 0 := by
  decide

/-- Theorem (`closure_vtable_valid_iff`): exact specification of `closureVTableHeaderValid`. -/
theorem closure_vtable_valid_iff (ptrSize : Nat) (vt : FmxClosureVTable) :
    closureVTableHeaderValid ptrSize vt = true ↔
      vt.header.abi_magic = VWT_V1_MAGIC ∧
      vt.header.abi_major = ABI_V1_MAJOR ∧
      vt.header.abi_minor < 65536 ∧
      vt.header.struct_bytes ≥ closureVTableSizeFor ptrSize ∧
      incompatFlags vt.header.flags = 0 := by
  simp [closureVTableHeaderValid, abiHeaderValid, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Theorem (`closure_vtable_rejects_incompat_flag`): any nonzero `INCOMPAT_MASK` bit
rejects `FmxClosureVTable` fail-closed. -/
theorem closure_vtable_rejects_incompat_flag (ptrSize : Nat) (vt : FmxClosureVTable)
    (flags : UInt32) (hBad : (flags &&& INCOMPAT_MASK) ≠ 0) :
    closureVTableHeaderValid ptrSize { vt with header := { vt.header with flags := flags.toNat } } =
      false :=
  abiHeaderValid_incompat_fail_closed (closureVTableSizeFor ptrSize) vt.header flags hBad

/-- Theorem (`closure_vtable_rejects_truncated`): any `struct_bytes` smaller than `32` (LP64)
or `24` (ILP32) is rejected. -/
theorem closure_vtable_rejects_truncated (ptrSize : Nat) (vt : FmxClosureVTable)
    (hShort : vt.header.struct_bytes < closureVTableSizeFor ptrSize) :
    closureVTableHeaderValid ptrSize vt = false := by
  unfold closureVTableHeaderValid abiHeaderValid
  have hge : (vt.header.struct_bytes >= closureVTableSizeFor ptrSize) = false := by
    simp; omega
  simp [hge]

/-- Theorem (`closure_vtable_compat_flag_mono`): setting any `COMPAT_MASK` bit preserves
acceptance of a valid `FmxClosureVTable`. -/
theorem closure_vtable_compat_flag_mono (ptrSize : Nat) (vt : FmxClosureVTable)
    (flags delta : UInt32) (hCompat : (delta &&& INCOMPAT_MASK) = 0)
    (hOk : closureVTableHeaderValid ptrSize
      { vt with header := { vt.header with flags := flags.toNat } } = true) :
    closureVTableHeaderValid ptrSize
      { vt with header := { vt.header with flags := (flags ||| delta).toNat } } = true :=
  abiHeaderValid_compat_or_mono (closureVTableSizeFor ptrSize) vt.header flags delta hCompat hOk

/-! ## P1-1: VWT `_pad0` / `_pad1` Cold Rejection (`fermix#862`) -/

/-- P1-1: any non-zero `_pad0` or `_pad1` padding word forces `vwtPhase0HardenedFor ptrSize hdr`
to reject (`false`), for every pointer width. -/
theorem stmt_vwt_pad_zero_cold_reject_sound (ptrSize : Nat) (hdr : VwtHeader) :
    (hdr.pad0 ≠ 0 ∨ hdr.pad1 ≠ 0) →
    vwtPhase0HardenedFor ptrSize hdr = false := by
  intro h
  rcases h with h0 | h1
  · have hp0 : (hdr.pad0 == 0) = false := by simp [h0]
    simp [vwtPhase0HardenedFor, vwtReservedZero, hp0]
  · have hp1 : (hdr.pad1 == 0) = false := by simp [h1]
    simp [vwtPhase0HardenedFor, vwtReservedZero, hp1]

/-- Positive witness: a fully valid LP64 `VwtHeader` with zeroed `_pad0` / `_pad1` passes the
hardened validator. -/
theorem stmt_vwt_pad_zero_cold_reject_positive_witness :
    ∃ (ptrSize : Nat) (hdr : VwtHeader),
      hdr.pad0 = 0 ∧ hdr.pad1 = 0 ∧
      vwtPhase0HardenedFor ptrSize hdr = true := by
  refine ⟨8, {
    header := {
      abi_magic := VWT_V1_MAGIC
      abi_major := ABI_V1_MAJOR
      abi_minor := 0
      struct_bytes := minVwtSizeFor 8
      flags := 0
    }
    proof_alg := PROOF_ALG_NONE
    pad0 := 0
    pad1 := 0
    size := 16
    align := 8
    stride := 16
    hasDropFn := false
    reserved0 := 0
    reserved1 := 0
  }, rfl, rfl, ?_⟩
  simp [vwtPhase0HardenedFor, vwtCompatibleFor, abiHeaderValid, vwtProofAlgValid,
    vwtReservedZero, minVwtSizeFor, VWT_V1_MAGIC, ABI_V1_MAJOR,
    PROOF_ALG_NONE, PROOF_ALG_SHA256, PROOF_ALG_BLAKE3, incompatFlags]

/-- Negative witness (`_pad0 = 1`): flipping only the `_pad0` guard on an otherwise valid header
forces cold rejection. -/
theorem stmt_vwt_pad_zero_cold_reject_pad0_witness :
    ∃ (ptrSize : Nat) (hdr : VwtHeader),
      hdr.pad0 = 1 ∧ hdr.pad1 = 0 ∧
      vwtPhase0HardenedFor ptrSize hdr = false := by
  let base : VwtHeader := {
    header := {
      abi_magic := VWT_V1_MAGIC
      abi_major := ABI_V1_MAJOR
      abi_minor := 0
      struct_bytes := minVwtSizeFor 8
      flags := 0
    }
    proof_alg := PROOF_ALG_NONE
    pad0 := 0
    pad1 := 0
    size := 16
    align := 8
    stride := 16
    hasDropFn := false
    reserved0 := 0
    reserved1 := 0
  }
  refine ⟨8, { base with pad0 := 1 }, rfl, rfl, ?_⟩
  simp [vwtPhase0HardenedFor, vwtReservedZero, base]

/-- Negative witness (`_pad1 = 1`): flipping only the `_pad1` guard on an otherwise valid header
forces cold rejection. -/
theorem stmt_vwt_pad_zero_cold_reject_pad1_witness :
    ∃ (ptrSize : Nat) (hdr : VwtHeader),
      hdr.pad0 = 0 ∧ hdr.pad1 = 1 ∧
      vwtPhase0HardenedFor ptrSize hdr = false := by
  let base : VwtHeader := {
    header := {
      abi_magic := VWT_V1_MAGIC
      abi_major := ABI_V1_MAJOR
      abi_minor := 0
      struct_bytes := minVwtSizeFor 8
      flags := 0
    }
    proof_alg := PROOF_ALG_NONE
    pad0 := 0
    pad1 := 0
    size := 16
    align := 8
    stride := 16
    hasDropFn := false
    reserved0 := 0
    reserved1 := 0
  }
  refine ⟨8, { base with pad1 := 1 }, rfl, rfl, ?_⟩
  simp [vwtPhase0HardenedFor, vwtReservedZero, base]

/-! ## P1-2: Multi-Step "Born Frozen" Evolution Chain -/

/-- Check compatibility across an entire multi-version evolution chain. -/
def evolutionChainOk : TypeEvolutionKind → List TypeEvolutionKind → Bool
  | _, [] => true
  | cur, nxt :: rest => evolutionCompatible cur nxt && evolutionChainOk nxt rest

/-- P1-2: every version in a valid multi-step evolution chain preserves the exact initial
`TypeEvolutionKind`. -/
theorem stmt_born_frozen_resilient_chain_immutable (k0 : TypeEvolutionKind)
    (steps : List TypeEvolutionKind) :
    evolutionChainOk k0 steps = true →
    ∀ k ∈ steps, k = k0 := by
  induction steps generalizing k0 with
  | nil =>
      intro _ k hk
      cases hk
  | cons nxt rest ih =>
      intro h k hk
      simp only [evolutionChainOk, Bool.and_eq_true] at h
      have hEq : k0 = nxt := (born_frozen_immutable k0 nxt).mp h.1
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact hEq.symm
      · exact (ih nxt h.2 k hmem).trans hEq.symm

/-- Positive witness: a multi-step chain of `.frozen` versions is accepted and every version
equals the initial kind. -/
theorem stmt_born_frozen_resilient_chain_immutable_positive_witness :
    ∃ (k0 : TypeEvolutionKind) (steps : List TypeEvolutionKind),
      evolutionChainOk k0 steps = true ∧
      2 ≤ steps.length ∧
      ∀ k ∈ steps, k = k0 := by
  refine ⟨.frozen, [.frozen, .frozen], ?_, ?_, ?_⟩
  · simp [evolutionChainOk, evolutionCompatible]
  · decide
  · simp

/-- Negative witness: flipping `.frozen → .resilient` mid-chain makes the chain invalid and
produces a version different from the initial kind. -/
theorem stmt_born_frozen_resilient_chain_immutable_midchain_flip_witness :
    ∃ (k0 : TypeEvolutionKind) (steps : List TypeEvolutionKind),
      evolutionChainOk k0 steps = false ∧
      ∃ k ∈ steps, k ≠ k0 := by
  refine ⟨.frozen, [.frozen, .resilient, .frozen], ?_, ?_⟩
  · simp [evolutionChainOk, evolutionCompatible]
  · exact ⟨.resilient, by simp, by simp⟩

/-! ## P1-3: Large-Bitset `valid_mask` Guard -/

/-- Check that every set bit of `bits` is contained in `validMask`. -/
def bitsetGuardOk (validMask bits : UInt64) : Bool :=
  (bits &&& (~~~validMask)) == 0

private theorem bitvec_and_not_eq_zero_iff {w : Nat} (x m : BitVec w) :
    x &&& ~~~m = 0#w ↔ x &&& m = x := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit : (x &&& ~~~m).getLsbD i = false := by
      rw [h]
      simp
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hbit
    simp only [BitVec.getLsbD_and]
    cases hx : x.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit : (x &&& m).getLsbD i = x.getLsbD i := by
      rw [h]
    simp only [BitVec.getLsbD_and] at hbit
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    cases hx : x.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all

/-- P1-3: the `(bits &&& ~~~validMask) == 0` guard accepts exactly when `bits` is a submask of
`validMask`. -/
theorem stmt_bitset_valid_mask_guard_sound (validMask bits : UInt64) :
    bitsetGuardOk validMask bits = true ↔ (bits &&& validMask = bits) := by
  unfold bitsetGuardOk
  rw [beq_iff_eq]
  constructor
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    have hb : (bits &&& ~~~validMask).toBitVec = (0 : UInt64).toBitVec := by
      rw [h]
    have hb' : bits.toBitVec &&& ~~~validMask.toBitVec = 0#64 := by
      simpa [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero] using hb
    have h2 := (bitvec_and_not_eq_zero_iff bits.toBitVec validMask.toBitVec).mp hb'
    simpa [UInt64.toBitVec_and] using h2
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    have hb : (bits &&& validMask).toBitVec = bits.toBitVec := by
      rw [h]
    have hb' : bits.toBitVec &&& validMask.toBitVec = bits.toBitVec := by
      simpa [UInt64.toBitVec_and] using hb
    have h2 := (bitvec_and_not_eq_zero_iff bits.toBitVec validMask.toBitVec).mpr hb'
    simpa [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero] using h2

/-- Positive witness: `bits = 0b0010` is a submask of `validMask = 0b1010` and passes the guard. -/
theorem stmt_bitset_valid_mask_guard_sound_positive_witness :
    ∃ (validMask bits : UInt64),
      bitsetGuardOk validMask bits = true ∧ bits &&& validMask = bits := by
  refine ⟨10, 2, ?_, ?_⟩
  · decide
  · decide

/-- Negative witness: `bits = 0b0011` sets an undeclared bit outside `validMask = 0b0001`,
failing the guard and breaking the submask equality. -/
theorem stmt_bitset_valid_mask_guard_sound_undeclared_bit_witness :
    ∃ (validMask bits : UInt64),
      bitsetGuardOk validMask bits = false ∧ bits &&& validMask ≠ bits := by
  refine ⟨1, 3, ?_, ?_⟩
  · decide
  · decide

/-! ## P2-1: `fmx_str_t` View Bounds & Literal Length -/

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

/-- P2-1: `fmx_str_t` view bounds and literal length are sound: any view passing
`fmxStrValid` has a non-null pointer and every byte index lies strictly below `addrLimit`,
and any valid literal construction yields a view of length `n - 1` that stays in bounds. -/
theorem stmt_fmx_str_view_bounds_sound (addrLimit : Nat) (s : FmxStrView) :
    (fmxStrValid addrLimit s = true →
      s.ptr ≠ 0 ∧ (∀ i, i < s.len → s.ptr + i < addrLimit)) ∧
    (∀ litPtr n, litPtr ≠ 0 → 1 ≤ n → litPtr + n ≤ addrLimit →
      ∃ v, fmxStrFromLiteral litPtr n = some v ∧
        v.len = n - 1 ∧
        fmxStrValid addrLimit v = true ∧
        (∀ i, i < v.len → v.ptr + i < addrLimit)) := by
  constructor
  · intro hv
    unfold fmxStrValid at hv
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true] at hv
    refine ⟨?_, ?_⟩
    · simpa using hv.1
    · intro i hi
      have h1 : s.ptr + i < s.ptr + s.len := by omega
      omega
  · intro litPtr n hptr h1 hle
    have hcond : (litPtr != 0 && n ≥ 1) = true := by
      simp [hptr, h1]
    unfold fmxStrFromLiteral
    simp only [hcond, ↓reduceIte]
    refine ⟨{ ptr := litPtr, len := n - 1 }, rfl, ?_, ?_, ?_⟩
    · rfl
    · unfold fmxStrValid
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · simpa using hptr
      · omega
    · intro i hi
      change i < n - 1 at hi
      change litPtr + i < addrLimit
      omega

/-- Positive witness: a literal `{ptr = 1, totalBytes = 4}` inside `addrLimit = 8` yields the
valid view `{ptr = 1, len = 3}` with all byte indices in bounds. -/
theorem stmt_fmx_str_view_bounds_sound_positive_literal_witness :
    ∃ (addrLimit litPtr n : Nat) (v : FmxStrView),
      litPtr ≠ 0 ∧ 1 ≤ n ∧ litPtr + n ≤ addrLimit ∧
      fmxStrFromLiteral litPtr n = some v ∧
      v.len = n - 1 ∧
      fmxStrValid addrLimit v = true ∧
      (∀ i, i < v.len → v.ptr + i < addrLimit) := by
  refine ⟨8, 1, 4, { ptr := 1, len := 3 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro i hi
    change i < 3 at hi
    change 1 + i < 8
    omega

/-- Negative witness: breaking the non-null and bounds guards fails closed — a NULL pointer or
zero-byte literal is rejected by `fmxStrFromLiteral`, and a view whose `ptr + len` reaches
`addrLimit` (here `ptr = 3, len = 2, addrLimit = 4`, index `i = 1`) is rejected by
`fmxStrValid` while violating the per-index bound. -/
theorem stmt_fmx_str_view_bounds_sound_null_wraparound_witness :
    fmxStrFromLiteral 0 8 = none ∧
    fmxStrFromLiteral 1 0 = none ∧
    fmxStrValid 8 { ptr := 0, len := 3 } = false ∧
    (fmxStrValid 4 { ptr := 3, len := 2 } = false ∧
      ∃ i, i < (2 : Nat) ∧ (4 : Nat) ≤ 3 + i) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨1, by decide, by decide⟩

/-! ## FMX1 Tier 1 PR 4: Bounded `FmxExtHeader` Chain, `fmx_v128_t`, & `REQUIRES_SIMD` Polarity -/

/-! ### `fermix_trap_code` Partition Ranges & Validator Status Codes -/

def FMX_TRAP_RANGE_CORE_BASE   : Nat := 0x0000
def FMX_TRAP_RANGE_CORE_END    : Nat := 0x00FF
def FMX_TRAP_RANGE_ABI_BASE    : Nat := 0x0100
def FMX_TRAP_RANGE_ABI_END     : Nat := 0x01FF
def FMX_TRAP_RANGE_KERNEL_BASE : Nat := 0x0200
def FMX_TRAP_RANGE_KERNEL_END  : Nat := 0x02FF
def FMX_TRAP_RANGE_FPGA_BASE   : Nat := 0x0300
def FMX_TRAP_RANGE_FPGA_END    : Nat := 0x03FF
def FMX_TRAP_RANGE_EXP_BASE    : Nat := 0x8000
def FMX_TRAP_RANGE_EXP_END     : Nat := 0xFFFF

/-- Validator status codes matching `runtime/fermix_abi.h` (`0` .. `-9`). -/
def FMX_ABI_OK                  : Int := 0
def FMX_ABI_ERR_NULL            : Int := -1
def FMX_ABI_ERR_SIZE            : Int := -2
def FMX_ABI_ERR_MAGIC           : Int := -3
def FMX_ABI_ERR_OVERFLOW        : Int := -4
def FMX_ABI_ERR_TOO_MANY_NODES  : Int := -5
def FMX_ABI_ERR_CYCLE           : Int := -6
def FMX_ABI_ERR_DUPLICATE_ID    : Int := -7
def FMX_ABI_ERR_UNKNOWN_CRIT    : Int := -8
def FMX_ABI_ERR_ALIGN           : Int := -9

/-! ### Bounded `FmxExtHeader` Extension Chain Model -/

/-- Little-endian `'F','M','X','E'` magic tag (`0x45584D46`) required on every `FmxExtHeader`. -/
def FMX_EXT_MAGIC : Nat := 0x45584D46

/-- Critical flag bit (`bit 31 = 0x80000000`) in `FmxExtHeader.ext_id`. -/
def FMX_EXT_CRITICAL_BIT : Nat := 0x80000000

/-- Exact byte size of `FmxExtHeader` on LP64/LLP64 (`16 + 8 = 24` bytes, align 8). -/
def FMX_EXT_HEADER_BYTES_LP64 : Nat := 24

/-- Exact byte size of `FmxExtHeader` on ILP32 (`16 + 4 = 20` bytes, align 4). -/
def FMX_EXT_HEADER_BYTES_ILP32 : Nat := 20

/-- Exact byte size of `FmxExtHeader` parameterized by `TargetDataModel`. -/
def fmxExtHeaderBytesFor (dm : FermixFormal.AbiLayoutCore.TargetDataModel) : Nat :=
  16 + dm.ptrSize

/-- Canonical LP64 byte size of a single `FmxExtHeader` node (`24` bytes). -/
def FMX_EXT_HEADER_BYTES : Nat := FMX_EXT_HEADER_BYTES_LP64

/-- Maximum number of extension nodes permitted in a single `"FMX1"` extension chain. -/
def FMX_EXT_MAX_NODES : Nat := 16

/-- Maximum cumulative byte budget permitted across an `"FMX1"` extension chain. -/
def FMX_EXT_MAX_TOTAL_BYTES : Nat := 4096

/-- Reserved post-1.0 extension IDs (`1..8`) matching `runtime/fermix_abi.h`. -/
def FMX_EXT_ID_SIMD_DISPATCH : Nat := 1
def FMX_EXT_ID_ASSOC_VWT     : Nat := 2
def FMX_EXT_ID_ENUM_LAYOUT   : Nat := 3
def FMX_EXT_ID_CAP_WITNESS   : Nat := 4
def FMX_EXT_ID_ALLOC_VTABLE  : Nat := 5
def FMX_EXT_ID_ASYNC_SHIM    : Nat := 6
def FMX_EXT_ID_DMA_DESC      : Nat := 7
def FMX_EXT_ID_TRAP_EX       : Nat := 8

/-- Provenance-safe `"FMX1"` extension chain node header (5-field ABI 1.0 model):
- offset `0..4`: `magic : u32 = FMX_EXT_MAGIC` (`0x45584D46`)
- offset `4..8`: `ext_id : u32` (low 31 bits = base ID, bit 31 = `FMX_EXT_CRITICAL_BIT`)
- offset `8..12`: `ext_bytes : u32` (total node bytes including this header; `>= sizeof(FmxExtHeader)`)
- offset `12..16`: `flags : u32` (dual-half `COMPAT`/`INCOMPAT` flags)
- offset `16..16+ptrSize`: `next : Option Nat` (abstract native pointer / node index, `none` for NULL) -/
structure FmxExtHeader where
  magic : Nat := FMX_EXT_MAGIC
  ext_id : Nat
  ext_bytes : Nat
  flags : Nat := 0
  next : Option Nat := none
  deriving DecidableEq, Repr

/-- Exact `FmxExtHeader` field-offset and LP64/ILP32 size theorem matching `runtime/fermix_abi.h`. -/
theorem fmx_ext_header_layout :
    let offMagic := 0
    let offExtId := offMagic + 4
    let offExtBytes := offExtId + 4
    let offFlags := offExtBytes + 4
    let offNext := offFlags + 4
    offMagic = 0 ∧ offMagic % 4 = 0 ∧
    offExtId = 4 ∧ offExtId % 4 = 0 ∧
    offExtBytes = 8 ∧ offExtBytes % 4 = 0 ∧
    offFlags = 12 ∧ offFlags % 4 = 0 ∧
    offNext = 16 ∧ offNext % 4 = 0 ∧ offNext % 8 = 0 ∧
    fmxExtHeaderBytesFor FermixFormal.AbiLayoutCore.TargetDataModel.lp64 = FMX_EXT_HEADER_BYTES_LP64 ∧
    fmxExtHeaderBytesFor FermixFormal.AbiLayoutCore.TargetDataModel.lp64 = 24 ∧
    fmxExtHeaderBytesFor FermixFormal.AbiLayoutCore.TargetDataModel.wasm32 = FMX_EXT_HEADER_BYTES_ILP32 ∧
    fmxExtHeaderBytesFor FermixFormal.AbiLayoutCore.TargetDataModel.x86_32SysV = FMX_EXT_HEADER_BYTES_ILP32 ∧
    FMX_EXT_HEADER_BYTES_ILP32 = 20 := by
  decide

/-- Strip `FMX_EXT_CRITICAL_BIT` (bit 31) to extract the base extension ID. -/
def extBaseId (ext_id : Nat) : Nat :=
  ext_id &&& 0x7FFFFFFF

/-- True iff `FMX_EXT_CRITICAL_BIT` (bit 31) is set on `ext_id`. -/
def extIsCritical (ext_id : Nat) : Bool :=
  (ext_id &&& FMX_EXT_CRITICAL_BIT) != 0

/-- True iff `baseId < 32` and its corresponding bit is set in `knownCriticalMask`. -/
def isKnownCritical (knownCriticalMask baseId : Nat) : Bool :=
  (baseId < 32) && ((knownCriticalMask &&& (1 <<< baseId)) != 0)

/-- Per-node well-formedness check for `FmxExtHeader` against `minHeaderBytes` and
`knownCriticalMask`:
- exact `magic == FMX_EXT_MAGIC`
- `ext_bytes >= minHeaderBytes`
- zero `INCOMPAT` flag bits
- if `FMX_EXT_CRITICAL_BIT` is set, the base ID must be `< 32` and present in `knownCriticalMask`. -/
def fmxExtNodeValid
    (minHeaderBytes : Nat := FMX_EXT_HEADER_BYTES)
    (knownCriticalMask : Nat := 0)
    (node : FmxExtHeader) : Bool :=
  (node.magic == FMX_EXT_MAGIC) &&
  (node.ext_bytes ≥ minHeaderBytes) &&
  (incompatFlags node.flags == 0) &&
  (!(extIsCritical node.ext_id) || isKnownCritical knownCriticalMask (extBaseId node.ext_id))

/-- Fuel-bounded recursive validator for a linearized `"FMX1"` extension chain.
Tracks cumulative `nodesSeen`, `bytesSeen`, `visitedPtrs` (for cycle detection on `next`),
and `visitedIds` (for duplicate base `ext_id` rejection ignoring `FMX_EXT_CRITICAL_BIT`).
Mirrors `fmx_abi_validate_ext_chain` in `runtime/fermix_abi.h`. -/
def validateFmxExtChainAux
    (maxNodes maxTotalBytes minHeaderBytes knownCriticalMask : Nat)
    (nodesSeen bytesSeen : Nat)
    (visitedPtrs visitedIds : List Nat) :
    List FmxExtHeader → Option (Nat × Nat)
  | [] => some (nodesSeen, bytesSeen)
  | node :: rest =>
      let baseId := extBaseId node.ext_id
      let cycleOk := match node.next with
        | none => true
        | some ptr => !visitedPtrs.contains ptr
      let nextVisitedPtrs := match node.next with
        | none => visitedPtrs
        | some ptr => ptr :: visitedPtrs
      if nodesSeen < maxNodes &&
         cycleOk &&
         bytesSeen + node.ext_bytes ≤ maxTotalBytes &&
         !(visitedIds.contains baseId) &&
         fmxExtNodeValid minHeaderBytes knownCriticalMask node then
        validateFmxExtChainAux maxNodes maxTotalBytes minHeaderBytes knownCriticalMask
          (nodesSeen + 1) (bytesSeen + node.ext_bytes)
          nextVisitedPtrs (baseId :: visitedIds) rest
      else
        none

/-- Canonical `"FMX1"` extension chain validator (`maxNodes = 16`, `maxTotalBytes = 4096`,
parameterized by `knownCriticalMask` and `TargetDataModel`). -/
def validateFmxExtChain
    (chain : List FmxExtHeader)
    (knownCriticalMask : Nat := 0)
    (dm : FermixFormal.AbiLayoutCore.TargetDataModel := FermixFormal.AbiLayoutCore.TargetDataModel.lp64) :
    Option (Nat × Nat) :=
  validateFmxExtChainAux FMX_EXT_MAX_NODES FMX_EXT_MAX_TOTAL_BYTES
    (fmxExtHeaderBytesFor dm) knownCriticalMask 0 0 [] [] chain

private theorem validateFmxExtChainAux_spec
    (maxNodes maxTotalBytes minHeaderBytes knownCriticalMask nodesSeen bytesSeen : Nat)
    (visitedPtrs visitedIds : List Nat)
    (chain : List FmxExtHeader)
    (outNodes outBytes : Nat)
    (hSeenN : nodesSeen ≤ maxNodes) (hSeenB : bytesSeen ≤ maxTotalBytes)
    (hOk : validateFmxExtChainAux maxNodes maxTotalBytes minHeaderBytes knownCriticalMask
      nodesSeen bytesSeen visitedPtrs visitedIds chain = some (outNodes, outBytes)) :
    outNodes = nodesSeen + chain.length ∧
    outNodes ≤ maxNodes ∧
    outBytes ≤ maxTotalBytes ∧
    (∀ node ∈ chain, fmxExtNodeValid minHeaderBytes knownCriticalMask node = true) ∧
    ((chain.map (fun n => extBaseId n.ext_id)).Nodup) ∧
    (∀ node ∈ chain, extBaseId node.ext_id ∉ visitedIds) := by
  induction chain generalizing nodesSeen bytesSeen visitedPtrs visitedIds with
  | nil =>
      simp [validateFmxExtChainAux] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      exact ⟨by simp, hSeenN, hSeenB, by simp, by simp, by simp⟩
  | cons node rest ih =>
      cases hNext : node.next <;>
        simp [validateFmxExtChainAux, hNext, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_eq_mem, decide_eq_false_iff_not] at hOk
      · rcases hOk with ⟨⟨⟨⟨hLtN, hLeB⟩, hNotDup⟩, hNode⟩, hRest⟩
        have hSub := ih (nodesSeen + 1) (bytesSeen + node.ext_bytes)
          visitedPtrs (extBaseId node.ext_id :: visitedIds)
          (by omega) hLeB hRest
        refine ⟨?_, hSub.2.1, hSub.2.2.1, ?_, ?_, ?_⟩
        · simp [List.length_cons]; omega
        · intro n hn
          rcases List.mem_cons.mp hn with rfl | hmem
          · exact hNode
          · exact hSub.2.2.2.1 n hmem
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hSub.2.2.2.2.1⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨m, hm, hEq⟩
          have hNotMem := hSub.2.2.2.2.2 m hm
          rw [hEq] at hNotMem
          exact hNotMem (List.mem_cons_self ..)
        · intro n hn
          rcases List.mem_cons.mp hn with rfl | hmem
          · exact hNotDup
          · intro hIn
            exact hSub.2.2.2.2.2 n hmem (List.mem_cons_of_mem _ hIn)
      · rename_i ptr
        rcases hOk with ⟨⟨⟨⟨⟨hLtN, _hNotCyc⟩, hLeB⟩, hNotDup⟩, hNode⟩, hRest⟩
        have hSub := ih (nodesSeen + 1) (bytesSeen + node.ext_bytes)
          (ptr :: visitedPtrs) (extBaseId node.ext_id :: visitedIds)
          (by omega) hLeB hRest
        refine ⟨?_, hSub.2.1, hSub.2.2.1, ?_, ?_, ?_⟩
        · simp [List.length_cons]; omega
        · intro n hn
          rcases List.mem_cons.mp hn with rfl | hmem
          · exact hNode
          · exact hSub.2.2.2.1 n hmem
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hSub.2.2.2.2.1⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨m, hm, hEq⟩
          have hNotMem := hSub.2.2.2.2.2 m hm
          rw [hEq] at hNotMem
          exact hNotMem (List.mem_cons_self ..)
        · intro n hn
          rcases List.mem_cons.mp hn with rfl | hmem
          · exact hNotDup
          · intro hIn
            exact hSub.2.2.2.2.2 n hmem (List.mem_cons_of_mem _ hIn)

/-- Theorem (`fmxExtChain_terminates_and_bounded`): any extension chain accepted by
`validateFmxExtChain` terminates with exact node count `chain.length ≤ 16`, total bytes `≤ 4096`,
every node valid (`magic = FMX_EXT_MAGIC`, `ext_bytes ≥ fmxExtHeaderBytesFor dm`,
no unknown critical bit, zero `INCOMPAT` bits), and pairwise distinct base `ext_id`s. -/
theorem fmxExtChain_terminates_and_bounded
    (chain : List FmxExtHeader)
    (knownCriticalMask : Nat)
    (dm : FermixFormal.AbiLayoutCore.TargetDataModel)
    (outNodes outBytes : Nat)
    (hOk : validateFmxExtChain chain knownCriticalMask dm = some (outNodes, outBytes)) :
    outNodes = chain.length ∧
    outNodes ≤ FMX_EXT_MAX_NODES ∧
    outBytes ≤ FMX_EXT_MAX_TOTAL_BYTES ∧
    (∀ node ∈ chain, fmxExtNodeValid (fmxExtHeaderBytesFor dm) knownCriticalMask node = true) ∧
    (chain.map (fun n => extBaseId n.ext_id)).Nodup := by
  have h := validateFmxExtChainAux_spec FMX_EXT_MAX_NODES FMX_EXT_MAX_TOTAL_BYTES
    (fmxExtHeaderBytesFor dm) knownCriticalMask 0 0 [] [] chain outNodes outBytes
    (Nat.zero_le _) (Nat.zero_le _) hOk
  exact ⟨by simpa using h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Theorem (`fmxExtChain_rejects_over_node_cap`): any chain with more than `16` nodes
is deterministically rejected (`= none`). -/
theorem fmxExtChain_rejects_over_node_cap
    (chain : List FmxExtHeader) (knownCriticalMask : Nat)
    (dm : FermixFormal.AbiLayoutCore.TargetDataModel)
    (hOver : FMX_EXT_MAX_NODES < chain.length) :
    validateFmxExtChain chain knownCriticalMask dm = none := by
  cases h : validateFmxExtChain chain knownCriticalMask dm with
  | none => rfl
  | some p =>
      have hSpec := fmxExtChain_terminates_and_bounded chain knownCriticalMask dm p.1 p.2 h
      omega

private theorem validateFmxExtChainAux_bytes_eq
    (maxNodes maxTotalBytes minHeaderBytes knownCriticalMask nodesSeen bytesSeen : Nat)
    (visitedPtrs visitedIds : List Nat)
    (chain : List FmxExtHeader)
    (outNodes outBytes : Nat)
    (hOk : validateFmxExtChainAux maxNodes maxTotalBytes minHeaderBytes knownCriticalMask
      nodesSeen bytesSeen visitedPtrs visitedIds chain = some (outNodes, outBytes)) :
    outBytes = bytesSeen + (chain.map (·.ext_bytes)).sum := by
  induction chain generalizing nodesSeen bytesSeen visitedPtrs visitedIds with
  | nil =>
      simp [validateFmxExtChainAux] at hOk
      exact hOk.2.symm
  | cons node rest ih =>
      cases hNext : node.next <;>
        simp [validateFmxExtChainAux, hNext, Bool.and_eq_true] at hOk
      · have hSub := ih (nodesSeen + 1) (bytesSeen + node.ext_bytes)
          visitedPtrs (extBaseId node.ext_id :: visitedIds) hOk.2
        simp [List.map_cons, List.sum_cons]
        omega
      · rename_i ptr
        have hSub := ih (nodesSeen + 1) (bytesSeen + node.ext_bytes)
          (ptr :: visitedPtrs) (extBaseId node.ext_id :: visitedIds) hOk.2
        simp [List.map_cons, List.sum_cons]
        omega

/-- Theorem (`fmxExtChain_rejects_over_byte_cap`): any chain whose total `ext_bytes` exceeds
`4096` is deterministically rejected (`= none`). -/
theorem fmxExtChain_rejects_over_byte_cap
    (chain : List FmxExtHeader) (knownCriticalMask : Nat)
    (dm : FermixFormal.AbiLayoutCore.TargetDataModel)
    (hOver : FMX_EXT_MAX_TOTAL_BYTES < (chain.map (·.ext_bytes)).sum) :
    validateFmxExtChain chain knownCriticalMask dm = none := by
  cases h : validateFmxExtChain chain knownCriticalMask dm with
  | none => rfl
  | some p =>
      have hSpec := fmxExtChain_terminates_and_bounded chain knownCriticalMask dm p.1 p.2 h
      have hEq := validateFmxExtChainAux_bytes_eq FMX_EXT_MAX_NODES FMX_EXT_MAX_TOTAL_BYTES
        (fmxExtHeaderBytesFor dm) knownCriticalMask 0 0 [] [] chain p.1 p.2 h
      omega

/-- Theorem (`fmxExtChain_rejects_bad_magic`): any chain containing a node whose `magic`
is not `FMX_EXT_MAGIC` is deterministically rejected (`= none`). -/
theorem fmxExtChain_rejects_bad_magic
    (chain : List FmxExtHeader) (knownCriticalMask : Nat)
    (dm : FermixFormal.AbiLayoutCore.TargetDataModel)
    (node : FmxExtHeader) (hMem : node ∈ chain) (hBad : node.magic ≠ FMX_EXT_MAGIC) :
    validateFmxExtChain chain knownCriticalMask dm = none := by
  cases h : validateFmxExtChain chain knownCriticalMask dm with
  | none => rfl
  | some p =>
      have hSpec := fmxExtChain_terminates_and_bounded chain knownCriticalMask dm p.1 p.2 h
      have hValid := hSpec.2.2.2.1 node hMem
      simp [fmxExtNodeValid, Bool.and_eq_true, beq_iff_eq] at hValid
      exact absurd hValid.1.1.1 hBad

/-- Theorem (`fmxExtChain_rejects_unknown_critical`): any chain containing a node with
`FMX_EXT_CRITICAL_BIT` set whose base ID is unknown to `knownCriticalMask` is rejected (`= none`). -/
theorem fmxExtChain_rejects_unknown_critical
    (chain : List FmxExtHeader) (knownCriticalMask : Nat)
    (dm : FermixFormal.AbiLayoutCore.TargetDataModel)
    (node : FmxExtHeader) (hMem : node ∈ chain)
    (hCrit : extIsCritical node.ext_id = true)
    (hUnk : isKnownCritical knownCriticalMask (extBaseId node.ext_id) = false) :
    validateFmxExtChain chain knownCriticalMask dm = none := by
  cases h : validateFmxExtChain chain knownCriticalMask dm with
  | none => rfl
  | some p =>
      have hSpec := fmxExtChain_terminates_and_bounded chain knownCriticalMask dm p.1 p.2 h
      have hValid := hSpec.2.2.2.1 node hMem
      simp [fmxExtNodeValid, hCrit, hUnk] at hValid

/-- Theorem (`fmxExtChain_rejects_duplicate_id`): any chain containing duplicate base `ext_id`s
(ignoring `FMX_EXT_CRITICAL_BIT`) is deterministically rejected (`= none`). -/
theorem fmxExtChain_rejects_duplicate_id
    (chain : List FmxExtHeader) (knownCriticalMask : Nat)
    (dm : FermixFormal.AbiLayoutCore.TargetDataModel)
    (hDup : ¬ (chain.map (fun n => extBaseId n.ext_id)).Nodup) :
    validateFmxExtChain chain knownCriticalMask dm = none := by
  cases h : validateFmxExtChain chain knownCriticalMask dm with
  | none => rfl
  | some p =>
      have hSpec := fmxExtChain_terminates_and_bounded chain knownCriticalMask dm p.1 p.2 h
      exact absurd hSpec.2.2.2.2 hDup

/-- Positive and negative witnesses for the reconciled 5-field `FmxExtHeader` chain validator:
valid chain, bad magic, undersized LP64 node, oversized node, >16 nodes, unknown critical,
known critical, cycle via `next`, and duplicate base `ext_id`. -/
theorem fmxExtChain_witnesses :
    let n1 : FmxExtHeader := { magic := FMX_EXT_MAGIC, ext_id := FMX_EXT_ID_SIMD_DISPATCH, ext_bytes := 32, flags := 0, next := some 1 }
    let n2 : FmxExtHeader := { magic := FMX_EXT_MAGIC, ext_id := FMX_EXT_ID_ASSOC_VWT, ext_bytes := 32, flags := 0, next := none }
    let badMagic : FmxExtHeader := { magic := 0xDEADBEEF, ext_id := FMX_EXT_ID_SIMD_DISPATCH, ext_bytes := 32, flags := 0, next := none }
    let undersize : FmxExtHeader := { magic := FMX_EXT_MAGIC, ext_id := FMX_EXT_ID_SIMD_DISPATCH, ext_bytes := 16, flags := 0, next := none }
    let oversize : FmxExtHeader := { magic := FMX_EXT_MAGIC, ext_id := FMX_EXT_ID_SIMD_DISPATCH, ext_bytes := 4112, flags := 0, next := none }
    let crit1 : FmxExtHeader := { magic := FMX_EXT_MAGIC, ext_id := FMX_EXT_CRITICAL_BIT ||| FMX_EXT_ID_SIMD_DISPATCH, ext_bytes := 32, flags := 0, next := none }
    let cycle2 : FmxExtHeader := { magic := FMX_EXT_MAGIC, ext_id := FMX_EXT_ID_ASSOC_VWT, ext_bytes := 32, flags := 0, next := some 1 }
    validateFmxExtChain [n1, n2] = some (2, 64) ∧
    validateFmxExtChain [badMagic] = none ∧
    validateFmxExtChain [undersize] = none ∧
    validateFmxExtChain [oversize] = none ∧
    validateFmxExtChain (List.replicate 17 n2) = none ∧
    validateFmxExtChain [crit1] 0 = none ∧
    validateFmxExtChain [crit1] (1 <<< FMX_EXT_ID_SIMD_DISPATCH) = some (1, 32) ∧
    validateFmxExtChain [n1, cycle2] = none ∧
    validateFmxExtChain [n1, crit1] (1 <<< FMX_EXT_ID_SIMD_DISPATCH) = none := by
  decide

/-! ### `fmx_v128_t` Canonical 16B / Align-16 Layout -/

/-- Exact byte size of `fmx_v128_t` (128-bit SIMD carrier). -/
def FMX_V128_SIZE : Nat := 16

/-- Exact ABI alignment of `fmx_v128_t` (16-byte aligned on all Fermix ABI 1.0 targets). -/
def FMX_V128_ALIGN : Nat := 16

/-- Canonical `fmx_v128_t` layout specification (`size = 16`, `align = 16`, `stride = 16`,
exact zero-padding multiple of 4, 8, and 16). -/
theorem fmx_v128_layout :
    FMX_V128_SIZE = 16 ∧
    FMX_V128_ALIGN = 16 ∧
    0 < FMX_V128_ALIGN ∧
    FMX_V128_SIZE % FMX_V128_ALIGN = 0 ∧
    vwtStride FMX_V128_SIZE FMX_V128_ALIGN = 16 ∧
    FMX_V128_SIZE % 8 = 0 ∧
    FMX_V128_SIZE % 4 = 0 := by
  decide

/-! ### High-16 `FMX_ABI_INCOMPAT_*` Constants & `REQUIRES_SIMD` Polarity Theorem -/

/-- High-16-bit `INCOMPAT` flag (bit 16) declaring that a module/VWT requires SIMD (`fmx_v128_t`).
Because it sits inside `INCOMPAT_MASK`, legacy v1.0 consumers fail closed automatically. -/
def FMX_ABI_INCOMPAT_REQUIRES_SIMD : UInt32 := 0x00010000

/-- High-16-bit `INCOMPAT` flag (bit 17): opt-in `fmx_v128_t` passed by pointer across ABI. -/
def FMX_ABI_INCOMPAT_VEC128 : UInt32 := 0x00020000

/-- High-16-bit `INCOMPAT` flag (bit 18): module requires 64-bit table/memory addressing. -/
def FMX_ABI_INCOMPAT_TABLE64 : UInt32 := 0x00040000

/-- High-16-bit `INCOMPAT` flag (bit 19): enclosing header carries a trailing `FmxExtHeader *`. -/
def FMX_ABI_INCOMPAT_HAS_EXT_CHAIN : UInt32 := 0x00080000

/-- High-16-bit `INCOMPAT` flag (bit 20): consumer MUST validate critical `FmxExtHeader` nodes. -/
def FMX_ABI_INCOMPAT_REQ_EXT_CHAIN : UInt32 := 0x00100000

/-- Canonical high-16 `INCOMPAT` mask constant matching `runtime/fermix_abi.h`. -/
def FMX_ABI_INCOMPAT_MASK : UInt32 := 0xFFFF0000

/-- Bitwise union of all 5 defined high-16 `FMX_ABI_INCOMPAT_*` bits (`0x001F0000`). -/
def FMX_ABI_KNOWN_INCOMPAT_MASK : UInt32 :=
  FMX_ABI_INCOMPAT_REQUIRES_SIMD |||
  FMX_ABI_INCOMPAT_VEC128 |||
  FMX_ABI_INCOMPAT_TABLE64 |||
  FMX_ABI_INCOMPAT_HAS_EXT_CHAIN |||
  FMX_ABI_INCOMPAT_REQ_EXT_CHAIN

/-- All 5 defined `FMX_ABI_INCOMPAT_*` bits lie strictly inside `FMX_ABI_INCOMPAT_MASK`
and equal `INCOMPAT_MASK`. -/
theorem fmx_abi_incompat_known_in_mask :
    FMX_ABI_INCOMPAT_MASK = INCOMPAT_MASK ∧
    (FMX_ABI_KNOWN_INCOMPAT_MASK &&& INCOMPAT_MASK) = FMX_ABI_KNOWN_INCOMPAT_MASK ∧
    FMX_ABI_KNOWN_INCOMPAT_MASK = 0x001F0000 := by
  decide

/-- Host SIMD capability profile distinguishing normal hosts (`simdAllowed = true`) from
restricted kernel/freestanding profiles (`simdAllowed = false`). -/
structure HostSimdProfile where
  simdAllowed : Bool
  deriving DecidableEq, Repr

/-- True iff `flags` declares `FMX_ABI_INCOMPAT_REQUIRES_SIMD`. -/
def moduleRequiresSimd (flags : UInt32) : Bool :=
  (flags &&& FMX_ABI_INCOMPAT_REQUIRES_SIMD) != 0

/-- Known-flag-aware `INCOMPAT` check for a host with profile `host`:
rejects any unknown `INCOMPAT` bit outside `FMX_ABI_KNOWN_INCOMPAT_MASK`, and enforces
`host.simdAllowed = true` whenever `FMX_ABI_INCOMPAT_REQUIRES_SIMD` is set. -/
def hostAcceptsSimdFlags (host : HostSimdProfile) (flags : UInt32) : Bool :=
  let unknownIncompat := flags &&& (INCOMPAT_MASK &&& ~~~FMX_ABI_KNOWN_INCOMPAT_MASK)
  (unknownIncompat == 0) &&
  (if moduleRequiresSimd flags then host.simdAllowed else true)

/-- `FMX_ABI_INCOMPAT_REQUIRES_SIMD` lies strictly inside `INCOMPAT_MASK`. -/
theorem fmx_abi_incompat_requires_simd_in_incompat_mask :
    (FMX_ABI_INCOMPAT_REQUIRES_SIMD &&& INCOMPAT_MASK) = FMX_ABI_INCOMPAT_REQUIRES_SIMD := by
  decide

/-- Legacy ABI v1.0 header validator fails closed on any header with
`FMX_ABI_INCOMPAT_REQUIRES_SIMD` set. -/
theorem fmx_abi_incompat_requires_simd_v1_fail_closed
    (minBytes : Nat) (h : FmxAbiHeader) (flags : UInt32)
    (hReq : moduleRequiresSimd flags = true) :
    abiHeaderValid minBytes { h with flags := flags.toNat } = false := by
  apply abiHeaderValid_incompat_fail_closed
  intro hz
  unfold moduleRequiresSimd at hReq
  rw [bne_iff_ne, ne_eq] at hReq
  apply hReq
  have hsub : (flags &&& INCOMPAT_MASK) &&& FMX_ABI_INCOMPAT_REQUIRES_SIMD =
      flags &&& FMX_ABI_INCOMPAT_REQUIRES_SIMD := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmask : (FMX_ABI_INCOMPAT_REQUIRES_SIMD &&& INCOMPAT_MASK).toBitVec.getLsbD i =
        FMX_ABI_INCOMPAT_REQUIRES_SIMD.toBitVec.getLsbD i := by
      rw [fmx_abi_incompat_requires_simd_in_incompat_mask]
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at hmask ⊢
    cases hf : flags.toBitVec.getLsbD i <;>
      cases hm : INCOMPAT_MASK.toBitVec.getLsbD i <;>
      cases hs : FMX_ABI_INCOMPAT_REQUIRES_SIMD.toBitVec.getLsbD i <;>
      simp_all
  rw [hz] at hsub
  simpa using hsub.symm

/-- Polarity theorem for `FMX_ABI_INCOMPAT_REQUIRES_SIMD`:
1. Any host (normal or kernel) accepts scalar/kernel modules without `REQUIRES_SIMD`
   (when no other `INCOMPAT` bits are set).
2. A kernel profile (`simdAllowed = false`) deterministically rejects ANY module with
   `REQUIRES_SIMD` set.
3. A normal host (`simdAllowed = true`) accepts a module whose only `INCOMPAT` bits lie
   within `FMX_ABI_KNOWN_INCOMPAT_MASK`. -/
theorem fmx_abi_incompat_requires_simd_polarity :
    (∀ (host : HostSimdProfile) (flags : UInt32),
      (flags &&& INCOMPAT_MASK) = 0 →
      hostAcceptsSimdFlags host flags = true) ∧
    (∀ (flags : UInt32),
      moduleRequiresSimd flags = true →
      hostAcceptsSimdFlags { simdAllowed := false } flags = false) ∧
    (∀ (flags : UInt32),
      (flags &&& (INCOMPAT_MASK &&& ~~~FMX_ABI_KNOWN_INCOMPAT_MASK)) = 0 →
      hostAcceptsSimdFlags { simdAllowed := true } flags = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro host flags hNoInc
    have hUnk : flags &&& (INCOMPAT_MASK &&& ~~~FMX_ABI_KNOWN_INCOMPAT_MASK) = 0 := by
      have : flags &&& (INCOMPAT_MASK &&& ~~~FMX_ABI_KNOWN_INCOMPAT_MASK) =
          (flags &&& INCOMPAT_MASK) &&& ~~~FMX_ABI_KNOWN_INCOMPAT_MASK := by
        apply UInt32.eq_of_toBitVec_eq
        simp [UInt32.toBitVec_and, BitVec.and_assoc]
      rw [this, hNoInc]
      decide
    have hNotSimd : moduleRequiresSimd flags = false := by
      unfold moduleRequiresSimd
      have hsub : flags &&& FMX_ABI_INCOMPAT_REQUIRES_SIMD =
          (flags &&& INCOMPAT_MASK) &&& FMX_ABI_INCOMPAT_REQUIRES_SIMD := by
        apply UInt32.eq_of_toBitVec_eq
        have hmask := congrArg UInt32.toBitVec fmx_abi_incompat_requires_simd_in_incompat_mask
        simp only [UInt32.toBitVec_and] at hmask ⊢
        rw [BitVec.and_assoc, BitVec.and_comm INCOMPAT_MASK.toBitVec, hmask]
      rw [hsub, hNoInc]
      decide
    simp [hostAcceptsSimdFlags, hUnk, hNotSimd]
  · intro flags hReq
    simp [hostAcceptsSimdFlags, hReq]
  · intro flags hNoUnk
    simp [hostAcceptsSimdFlags, hNoUnk]

end FermixFormal.ResilientABI
