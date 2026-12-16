/-!
# `FermixFormal.PwtMonotonicPrefix` — `"FMX1"` Monotonic-Prefix Protocol Witness Table (PWT) Safety

Formalizes Fermix's `"FMX1"` Monotonic-Prefix Protocol Witness Table (PWT) ABI (`fermix#138`
Phase 1 P1 & P4, `v1.0.0-beta.2`, `docs/abi.md`, `SPEC.md §3.12`):
- Exact C23/C99/C89-compatible 40-byte `FmxPwtHeader` layout (`abi_magic`, `abi_major`,
  `abi_minor`, `table_bytes`, `slot_count`, `interface_hash`, `reserved[2]`) with zero implicit
  alignment padding on both `LP64` (`ptrSize = 8`) and `ILP32` (`ptrSize = 4`), plus producer
  zero-initialization of `reserved[2]`.
- Exact slot byte-range arithmetic: `pwtTableBytes slotCount ptrSize = 40 + slotCount * ptrSize`
  and `pwtSlotEndOffset i ptrSize ≤ pwtTableBytes n ptrSize ↔ i < n` for any `ptrSize > 0`.
- Monotonic-prefix subtyping relation `PrefixSub ptrSize v1 v2` (reflexive, transitive,
  index- and signature-preserving for every existing slot `i < v1.header.slot_count`, and closed
  under append-only trailing slot additions).
- Caller-side `table_bytes` / `slot_count` bounds-checked dispatch and static default-implementation
  fallback soundness (`pwt_dispatch_sound`): for any prefix-compatible caller and provider (whether
  the provider is older `vProv ≤ vCaller` or newer `vCaller ≤ vProv`), dispatch either invokes the
  exact in-bounds provider slot with matching signature OR safely invokes the caller's static
  default fallback thunk — never reading out of bounds and never calling a mismatched slot.
- Concrete machine-checked `v1.0 ↔ v1.1` hot-upgrade witnesses on both `LP64` and `ILP32`, plus
  negative witnesses rejecting slot reordering and signature mutation.
-/

namespace FermixFormal.PwtMonotonicPrefix

/-! ## 1. `FmxPwtHeader` Exact Byte Layout & Zero Implicit Padding -/

/-- Canonical `"FMX1"` PWT magic constant (`'F'=0x46, 'M'=0x4D, 'X'=0x58, '1'=0x31`). -/
def PWT_MAGIC : Nat := 0x464D5831

/-- Canonical PWT major ABI version (`1` for ABI v1.x). -/
def PWT_ABI_MAJOR : Nat := 1

/-- Exact byte size of `FmxPwtHeader` (`4 + 2 + 2 + 4 + 4 + 8 + 16 = 40` bytes). -/
def PWT_HEADER_BYTES : Nat := 40

/-- Exact total byte length of a concrete PWT with `slotCount` function-pointer slots
of width `ptrSize` (`8` on LP64, `4` on ILP32). -/
def pwtTableBytes (slotCount ptrSize : Nat) : Nat :=
  PWT_HEADER_BYTES + slotCount * ptrSize

/-- Exclusive end byte offset of 0-indexed method slot `i` (`40 + (i + 1) * ptrSize`). -/
def pwtSlotEndOffset (i ptrSize : Nat) : Nat :=
  PWT_HEADER_BYTES + (i + 1) * ptrSize

/-- Theorem (`pwt_header_zero_padding_layout`): every field of `FmxPwtHeader` sits at its
natural alignment boundary with zero internal or tail padding on both `LP64` (`align = 8`)
and `ILP32` (`align = 4`), and the trailing slot table starts at offset `40`. -/
theorem pwt_header_zero_padding_layout :
    let offMagic := 0
    let offMajor := offMagic + 4
    let offMinor := offMajor + 2
    let offTableBytes := offMinor + 2
    let offSlotCount := offTableBytes + 4
    let offInterfaceHash := offSlotCount + 4
    let offReserved := offInterfaceHash + 8
    let totalBytes := offReserved + 16
    offMagic % 4 = 0 ∧
    offMajor % 2 = 0 ∧
    offMinor % 2 = 0 ∧
    offTableBytes % 4 = 0 ∧
    offSlotCount % 4 = 0 ∧
    offInterfaceHash % 8 = 0 ∧ offInterfaceHash % 4 = 0 ∧
    offReserved % 8 = 0 ∧ offReserved % 4 = 0 ∧
    totalBytes = PWT_HEADER_BYTES ∧
    totalBytes % 8 = 0 ∧
    totalBytes % 4 = 0 := by
  decide

/-- Theorem (`pwt_slot_in_bounds_iff`): for any positive pointer width `ptrSize > 0`,
the byte-range check `pwtSlotEndOffset i ptrSize ≤ pwtTableBytes n ptrSize` is strictly
equivalent to the slot-index check `i < n`. -/
theorem pwt_slot_in_bounds_iff (i n ptrSize : Nat) (hPtr : 0 < ptrSize) :
    pwtSlotEndOffset i ptrSize ≤ pwtTableBytes n ptrSize ↔ i < n := by
  unfold pwtSlotEndOffset pwtTableBytes PWT_HEADER_BYTES
  constructor
  · intro h
    have hmul : (i + 1) * ptrSize ≤ n * ptrSize := by omega
    have hle : i + 1 ≤ n := Nat.le_of_mul_le_mul_right hmul hPtr
    omega
  · intro hlt
    have hle : i + 1 ≤ n := hlt
    have hmul : (i + 1) * ptrSize ≤ n * ptrSize := Nat.mul_le_mul_right ptrSize hle
    omega

/-! ## 2. PWT Descriptor & Monotonic-Prefix Subtyping -/

/-- Fermix `"FMX1"` `FmxPwtHeader` (`fermix_pwt_t`) descriptor. -/
structure PwtHeader where
  abi_magic : Nat
  abi_major : Nat
  abi_minor : Nat
  table_bytes : Nat
  slot_count : Nat
  interface_hash : Nat
  reserved0 : Nat := 0
  reserved1 : Nat := 0
  deriving DecidableEq, Repr

/-- A concrete Protocol Witness Table: `FmxPwtHeader` plus ordered canonical slot signature IDs. -/
structure PwtTable where
  header : PwtHeader
  slots : List Nat
  deriving DecidableEq, Repr

/-- Structural validity of `FmxPwtHeader` for pointer width `ptrSize`:
exact `"FMX1"` magic, major version `1`, 16-bit `abi_minor`, exact `table_bytes`,
and zero-initialized `reserved[2]`. -/
def PwtHeaderValid (ptrSize : Nat) (h : PwtHeader) : Prop :=
  h.abi_magic = PWT_MAGIC ∧
  h.abi_major = PWT_ABI_MAJOR ∧
  h.abi_minor < 65536 ∧
  h.table_bytes = pwtTableBytes h.slot_count ptrSize ∧
  h.reserved0 = 0 ∧
  h.reserved1 = 0

/-- Structural validity of a concrete `PwtTable`: valid header and `slots.length = slot_count`. -/
def PwtTableValid (ptrSize : Nat) (t : PwtTable) : Prop :=
  PwtHeaderValid ptrSize t.header ∧
  t.slots.length = t.header.slot_count

/-- Monotonic-prefix subtyping (`PrefixSub ptrSize v1 v2`):
`v2` is an ABI-compatible append-only evolution of `v1` preserving `interface_hash`,
non-decreasing `abi_minor` and `slot_count`, and every existing slot index and signature. -/
def PrefixSub (ptrSize : Nat) (v1 v2 : PwtTable) : Prop :=
  PwtTableValid ptrSize v1 ∧
  PwtTableValid ptrSize v2 ∧
  v1.header.interface_hash = v2.header.interface_hash ∧
  v1.header.abi_minor ≤ v2.header.abi_minor ∧
  v1.header.slot_count ≤ v2.header.slot_count ∧
  (∀ (i : Nat) (h1 : i < v1.slots.length) (h2 : i < v2.slots.length),
    v2.slots[i] = v1.slots[i])

/-- Theorem (`prefixSub_refl`): `PrefixSub` is reflexive for every valid `PwtTable`. -/
theorem prefixSub_refl {ptrSize : Nat} {v : PwtTable} (hv : PwtTableValid ptrSize v) :
    PrefixSub ptrSize v v := by
  refine ⟨hv, hv, rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩
  intro i _ _
  rfl

/-- Theorem (`prefixSub_trans`): `PrefixSub` is transitive across multi-step minor upgrades. -/
theorem prefixSub_trans {ptrSize : Nat} {v1 v2 v3 : PwtTable}
    (h12 : PrefixSub ptrSize v1 v2) (h23 : PrefixSub ptrSize v2 v3) :
    PrefixSub ptrSize v1 v3 := by
  obtain ⟨hv1, hv2, hHash12, hMin12, hCnt12, hSlots12⟩ := h12
  obtain ⟨_, hv3, hHash23, hMin23, hCnt23, hSlots23⟩ := h23
  refine ⟨hv1, hv3, hHash12.trans hHash23, Nat.le_trans hMin12 hMin23,
    Nat.le_trans hCnt12 hCnt23, ?_⟩
  intro i hi1 hi3
  have hi2 : i < v2.slots.length := by
    have hlen1 := hv1.2
    have hlen2 := hv2.2
    omega
  exact (hSlots23 i hi2 hi3).trans (hSlots12 i hi1 hi2)

/-- Theorem (`prefixSub_preserves_slot`): if `PrefixSub ptrSize v1 v2`, then every slot
`i < v1.header.slot_count` has identical signature in `v2` and `v1.table_bytes ≤ v2.table_bytes`. -/
theorem prefixSub_preserves_slot {ptrSize : Nat} {v1 v2 : PwtTable}
    (hSub : PrefixSub ptrSize v1 v2) {i : Nat} (hi : i < v1.header.slot_count) :
    v2.slots[i]? = v1.slots[i]? ∧ v1.header.table_bytes ≤ v2.header.table_bytes := by
  obtain ⟨hv1, hv2, _, _, hCnt, hSlots⟩ := hSub
  have hlen1 := hv1.2
  have hlen2 := hv2.2
  have hi1 : i < v1.slots.length := by omega
  have hi2 : i < v2.slots.length := by omega
  constructor
  · rw [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi1, hSlots i hi1 hi2]
  · have htb1 : v1.header.table_bytes = pwtTableBytes v1.header.slot_count ptrSize := hv1.1.2.2.2.1
    have htb2 : v2.header.table_bytes = pwtTableBytes v2.header.slot_count ptrSize := hv2.1.2.2.2.1
    rw [htb1, htb2]
    unfold pwtTableBytes
    have hmul : v1.header.slot_count * ptrSize ≤ v2.header.slot_count * ptrSize :=
      Nat.mul_le_mul_right ptrSize hCnt
    omega

/-- Append-only minor PWT upgrade constructor: appends `newSlots` at the tail and updates
`abi_minor`, `slot_count`, and `table_bytes` while keeping `reserved[2] = 0`. -/
def appendPwtSlots (ptrSize : Nat) (v : PwtTable) (newMinor : Nat) (newSlots : List Nat) :
    PwtTable :=
  let totalSlots := v.header.slot_count + newSlots.length
  { header := {
      abi_magic := v.header.abi_magic
      abi_major := v.header.abi_major
      abi_minor := newMinor
      table_bytes := pwtTableBytes totalSlots ptrSize
      slot_count := totalSlots
      interface_hash := v.header.interface_hash
      reserved0 := 0
      reserved1 := 0
    }
    slots := v.slots ++ newSlots
  }

/-- Theorem (`prefixSub_append_valid`): appending any list of trailing method slots with
`v.header.abi_minor ≤ newMinor < 65536` produces a valid monotonic-prefix subtype. -/
theorem prefixSub_append_valid {ptrSize : Nat} {v : PwtTable}
    (hv : PwtTableValid ptrSize v) {newMinor : Nat}
    (hMinorGe : v.header.abi_minor ≤ newMinor) (hMinorLt : newMinor < 65536)
    (newSlots : List Nat) :
    PrefixSub ptrSize v (appendPwtSlots ptrSize v newMinor newSlots) := by
  have ⟨⟨hMag, hMaj, _, _, _, _⟩, hLen⟩ := hv
  have hvNew : PwtTableValid ptrSize (appendPwtSlots ptrSize v newMinor newSlots) := by
    refine ⟨⟨hMag, hMaj, hMinorLt, rfl, rfl, rfl⟩, ?_⟩
    simp [appendPwtSlots, List.length_append, hLen]
  refine ⟨hv, hvNew, rfl, hMinorGe, Nat.le_add_right _ _, ?_⟩
  intro i hi1 hi2
  simp [appendPwtSlots, List.getElem_append_left hi1]

/-! ## 3. Caller-Side `table_bytes` / `slot_count` Dispatch & Fallback Soundness -/

/-- Outcome of caller-side PWT dispatch for method index `idx` with verified ABI signature `sig`. -/
inductive DispatchTarget where
  | providerSlot (idx : Nat) (sig : Nat)
  | defaultFallback (idx : Nat) (sig : Nat)
  deriving DecidableEq, Repr

/-- Executable caller-side PWT dispatcher:
1. Validates `abi_magic`, `abi_major`, and `interface_hash` against the caller's contract.
2. Checks BOTH `i < prov.header.slot_count` AND `pwtSlotEndOffset i ptrSize ≤ prov.header.table_bytes`.
3. If in-bounds, dispatches directly to the provider's slot `i`; otherwise invokes the caller's
   statically linked default-implementation fallback thunk for slot `i`. -/
def pwtDispatch (ptrSize : Nat) (vCaller vProv : PwtTable) (i : Nat) : Option DispatchTarget :=
  match vCaller.slots[i]? with
  | none => none
  | some callerSig =>
      if vProv.header.abi_magic == PWT_MAGIC &&
         vProv.header.abi_major == PWT_ABI_MAJOR &&
         vProv.header.interface_hash == vCaller.header.interface_hash then
        if i < vProv.header.slot_count &&
           pwtSlotEndOffset i ptrSize ≤ vProv.header.table_bytes then
          match vProv.slots[i]? with
          | some provSig => some (.providerSlot i provSig)
          | none => none
        else
          some (.defaultFallback i callerSig)
      else
        none

/-- Symmetric prefix-compatibility between a caller's compiled interface table `vCaller`
and a dynamically loaded provider's table `vProv`: either the provider is older
(`PrefixSub ptrSize vProv vCaller`) or newer/equal (`PrefixSub ptrSize vCaller vProv`). -/
def PrefixCompatible (ptrSize : Nat) (vCaller vProv : PwtTable) : Prop :=
  PrefixSub ptrSize vProv vCaller ∨ PrefixSub ptrSize vCaller vProv

/-- Main Theorem (`pwt_dispatch_sound`):
For any positive pointer width `ptrSize > 0`, any prefix-compatible `(vCaller, vProv)`
(covering both older un-recompiled providers and newer upgraded providers), and any
caller-declared method slot `i < vCaller.header.slot_count` with signature `sig`:
- If `i < vProv.header.slot_count`, dispatch invokes the exact provider slot `i` with
  matching signature `sig` and strictly in-bounds byte access
  `pwtSlotEndOffset i ptrSize ≤ vProv.header.table_bytes`.
- If `vProv.header.slot_count ≤ i`, dispatch safely invokes the caller's static default
  fallback thunk with signature `sig` and never reads beyond `vProv.header.table_bytes`. -/
theorem pwt_dispatch_sound
    {ptrSize : Nat} (hPtr : 0 < ptrSize)
    {vCaller vProv : PwtTable}
    (hCompat : PrefixCompatible ptrSize vCaller vProv)
    {i sig : Nat}
    (hCallerSlot : vCaller.slots[i]? = some sig) :
    (i < vProv.header.slot_count →
      pwtDispatch ptrSize vCaller vProv i = some (.providerSlot i sig) ∧
      pwtSlotEndOffset i ptrSize ≤ vProv.header.table_bytes ∧
      vProv.slots[i]? = some sig) ∧
    (vProv.header.slot_count ≤ i →
      pwtDispatch ptrSize vCaller vProv i = some (.defaultFallback i sig) ∧
      vProv.header.table_bytes < pwtSlotEndOffset i ptrSize) := by
  have hCommon :
      PwtTableValid ptrSize vCaller ∧
      PwtTableValid ptrSize vProv ∧
      vProv.header.interface_hash = vCaller.header.interface_hash ∧
      (∀ (hiP : i < vProv.slots.length) (hiC : i < vCaller.slots.length),
        vProv.slots[i] = vCaller.slots[i]) := by
    rcases hCompat with hOld | hNew
    · obtain ⟨hvP, hvC, hHash, _, _, hSlots⟩ := hOld
      refine ⟨hvC, hvP, hHash, ?_⟩
      intro hiP hiC
      exact (hSlots i hiP hiC).symm
    · obtain ⟨hvC, hvP, hHash, _, _, hSlots⟩ := hNew
      refine ⟨hvC, hvP, hHash.symm, ?_⟩
      intro hiP hiC
      exact hSlots i hiC hiP
  obtain ⟨hvC, hvP, hHash, hSigEq⟩ := hCommon
  obtain ⟨⟨hMagP, hMajP, _, hTbP, _, _⟩, hLenP⟩ := hvP
  have hiC : i < vCaller.slots.length := by
    cases hlt : Nat.decLt i vCaller.slots.length with
    | isTrue h => exact h
    | isFalse h =>
        have hge : vCaller.slots.length ≤ i := Nat.le_of_not_lt h
        rw [List.getElem?_eq_none hge] at hCallerSlot
        cases hCallerSlot
  have hCallerElem : vCaller.slots[i] = sig := by
    rw [List.getElem?_eq_getElem hiC] at hCallerSlot
    exact Option.some.inj hCallerSlot
  constructor
  · intro hiProv
    have hInBounds : pwtSlotEndOffset i ptrSize ≤ vProv.header.table_bytes := by
      rw [hTbP]
      exact (pwt_slot_in_bounds_iff i vProv.header.slot_count ptrSize hPtr).mpr hiProv
    have hiP : i < vProv.slots.length := by omega
    have hProvSlot : vProv.slots[i]? = some sig := by
      rw [List.getElem?_eq_getElem hiP, hSigEq hiP hiC, hCallerElem]
    refine ⟨?_, hInBounds, hProvSlot⟩
    unfold pwtDispatch
    rw [hCallerSlot]
    simp [hMagP, hMajP, hHash, hiProv, hInBounds, hProvSlot]
  · intro hGeProv
    have hNotLt : ¬ (i < vProv.header.slot_count) := by omega
    have hOob : vProv.header.table_bytes < pwtSlotEndOffset i ptrSize := by
      have hNotLe : ¬ (pwtSlotEndOffset i ptrSize ≤ vProv.header.table_bytes) := by
        rw [hTbP]
        intro hle
        exact hNotLt ((pwt_slot_in_bounds_iff i vProv.header.slot_count ptrSize hPtr).mp hle)
      omega
    refine ⟨?_, hOob⟩
    unfold pwtDispatch
    rw [hCallerSlot]
    simp [hMagP, hMajP, hHash, hNotLt]

/-! ## 4. Concrete `v1.0 ↔ v1.1` Hot-Upgrade & Rejection Witnesses -/

/-- Concrete `v1.0` PWT (2 method slots) parameterized by `ptrSize` (`8` for LP64, `4` for ILP32). -/
def examplePwtV1_0 (ptrSize : Nat) : PwtTable where
  header := {
    abi_magic := PWT_MAGIC
    abi_major := PWT_ABI_MAJOR
    abi_minor := 0
    table_bytes := pwtTableBytes 2 ptrSize
    slot_count := 2
    interface_hash := 0xA1B2C3D4E5F60708
    reserved0 := 0
    reserved1 := 0
  }
  slots := [101, 102]

/-- Concrete `v1.1` PWT (appends slot 2 with signature `103` and default fallback). -/
def examplePwtV1_1 (ptrSize : Nat) : PwtTable :=
  appendPwtSlots ptrSize (examplePwtV1_0 ptrSize) 1 [103]

/-- Theorem (`pwt_hot_upgrade_v1_0_to_v1_1_witness`): machine-checked bidirectional
`v1.0 ↔ v1.1` hot-upgrade witness on both `LP64` (`ptrSize = 8`, `56 B -> 64 B`) and
`ILP32` (`ptrSize = 4`, `48 B -> 52 B`):
- `v1.1` caller against `v1.0` provider invokes provider slots `0, 1` and safely falls back on slot `2`.
- `v1.0` caller against `v1.1` provider invokes provider slots `0, 1` directly. -/
theorem pwt_hot_upgrade_v1_0_to_v1_1_witness :
    (examplePwtV1_0 8).header.table_bytes = 56 ∧
    (examplePwtV1_1 8).header.table_bytes = 64 ∧
    (examplePwtV1_0 4).header.table_bytes = 48 ∧
    (examplePwtV1_1 4).header.table_bytes = 52 ∧
    pwtDispatch 8 (examplePwtV1_1 8) (examplePwtV1_0 8) 0 = some (.providerSlot 0 101) ∧
    pwtDispatch 8 (examplePwtV1_1 8) (examplePwtV1_0 8) 1 = some (.providerSlot 1 102) ∧
    pwtDispatch 8 (examplePwtV1_1 8) (examplePwtV1_0 8) 2 = some (.defaultFallback 2 103) ∧
    pwtDispatch 8 (examplePwtV1_0 8) (examplePwtV1_1 8) 0 = some (.providerSlot 0 101) ∧
    pwtDispatch 8 (examplePwtV1_0 8) (examplePwtV1_1 8) 1 = some (.providerSlot 1 102) ∧
    pwtDispatch 4 (examplePwtV1_1 4) (examplePwtV1_0 4) 2 = some (.defaultFallback 2 103) := by
  decide

/-- Theorem (`pwt_rejects_reordered_or_mutated_slot_witness`): reordering existing slots
(`[101, 102] -> [102, 101]`) or mutating an existing slot signature (`102 -> 999`) violates
`PrefixSub`. -/
theorem pwt_rejects_reordered_or_mutated_slot_witness :
    let reordered : PwtTable := {
      header := (examplePwtV1_0 8).header
      slots := [102, 101]
    }
    let mutated : PwtTable := {
      header := (examplePwtV1_0 8).header
      slots := [101, 999]
    }
    ¬ PrefixSub 8 (examplePwtV1_0 8) reordered ∧
    ¬ PrefixSub 8 (examplePwtV1_0 8) mutated := by
  constructor
  · intro hSub
    have h0 := hSub.2.2.2.2.2 0 (by decide) (by decide)
    simp [examplePwtV1_0] at h0
  · intro hSub
    have h1 := hSub.2.2.2.2.2 1 (by decide) (by decide)
    simp [examplePwtV1_0] at h1

end FermixFormal.PwtMonotonicPrefix
