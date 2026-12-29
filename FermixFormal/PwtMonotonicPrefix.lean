import FermixFormal.ResilientABI

/-!
# `FermixFormal.PwtMonotonicPrefix` — `"FMX1"` 64-Byte Cache-Line Monotonic-Prefix PWT Safety

Formalizes Fermix's ABI 1.0 pre-freeze `"FMX1"` Monotonic-Prefix Protocol Witness Table (PWT)
(`fermix#138` Phase 1 P1 & P4, exact 64-byte / 1 CPU cache line `FmxPwtHeader`):
- Exact C23/C99/C89-compatible 64-byte `FmxPwtHeader` layout (align 8, zero implicit padding on
  both `LP64` and `ILP32`):
  - offset `0..16`: `FmxAbiHeader` (`abi_magic`, `abi_major`, `abi_minor`, `struct_bytes`, `flags`)
  - offset `16..20`: `slot_count : u32`
  - offset `20..24`: `_pad : u32` (MUST be `0U`)
  - offset `24..56`: `interface_hash[4] : u64[4]` (32B, full 256-bit SHA-256 of
    `<pkg>::<module>::<Interface>` + canonical prefix slot signatures, 4 big-endian 64-bit limbs)
  - offset `56..64`: `reserved : u64` (MBZ-on-write, ignore-unless-flagged-on-read per `docs/abi.md`)
- Fixed `drop_fn` slot at offset `64` (`64 + 0 * ptrSize`).
- Method slot `i` at offset `64 + (1 + i) * ptrSize` with exclusive end `64 + (2 + i) * ptrSize`.
- Minimum table bytes: `pwtTableBytes slotCount ptrSize = 64 + (1 + slotCount) * ptrSize`.
- Cold/hot validation split:
  - Cold path validates full `FmxAbiHeader`, `_pad == 0`, 256-bit `interface_hash[4]`,
    and `header.struct_bytes ≥ pwtTableBytes slot_count ptrSize` (monotonic tail-append safe);
    `reserved` is ignored on read unless an `INCOMPAT` flag bit is set.
  - Producer invariant (`PwtProducerHeaderValid`) enforces `reserved = 0` (MBZ-on-write).
  - Hot path checks only `i < slot_count` and nullable slot fallback (`none` → default thunk).
- Monotonic-prefix subtyping `PrefixSub ptrSize v1 v2` (reflexive, transitive, slot-refining,
  and closed under append-only trailing slot additions).
- Concrete machine-checked `v1.0 ↔ v1.1` hot-upgrade witnesses on both `LP64` (`88B → 96B`)
  and `ILP32` (`76B → 80B`), plus nullable slot fallback and negative rejection witnesses.
-/

namespace FermixFormal.PwtMonotonicPrefix

open FermixFormal.ResilientABI (FmxAbiHeader ABI_HEADER_BYTES VWT_V1_MAGIC ABI_V1_MAJOR
  incompatFlags abiHeaderValid)

/-! ## 1. 64-Byte Cache-Line `FmxPwtHeader` Exact Byte Layout & Zero Implicit Padding -/

/-- Canonical `"FMX1"` PWT magic constant (`0x464D5831`, shared with `FmxAbiHeader`). -/
def PWT_MAGIC : Nat := VWT_V1_MAGIC

/-- Canonical PWT major ABI version (`1` for ABI v1.x). -/
def PWT_ABI_MAJOR : Nat := ABI_V1_MAJOR

/-- Exact byte size of `FmxPwtHeader`: 64 bytes (1 CPU cache line). -/
def PWT_HEADER_BYTES : Nat := 64

/-- Fixed byte offset of the PWT `drop_fn` slot (`64 + 0 * ptrSize`). -/
def PWT_DROP_FN_OFFSET : Nat := PWT_HEADER_BYTES

/-- Exclusive end byte offset of `drop_fn` (`64 + ptrSize`). -/
def pwtDropFnEndOffset (ptrSize : Nat) : Nat :=
  PWT_HEADER_BYTES + ptrSize

/-- Exact minimum byte length of a concrete PWT with `drop_fn` plus `slotCount` method slots
of width `ptrSize` (`8` on LP64, `4` on ILP32): `64 + (1 + slotCount) * ptrSize`. -/
def pwtTableBytes (slotCount ptrSize : Nat) : Nat :=
  PWT_HEADER_BYTES + (1 + slotCount) * ptrSize

/-- Starting byte offset of 0-indexed method slot `i` (`64 + (1 + i) * ptrSize`). -/
def pwtMethodSlotOffset (i ptrSize : Nat) : Nat :=
  PWT_HEADER_BYTES + (1 + i) * ptrSize

/-- Exclusive end byte offset of 0-indexed method slot `i` (`64 + (2 + i) * ptrSize`). -/
def pwtSlotEndOffset (i ptrSize : Nat) : Nat :=
  PWT_HEADER_BYTES + (2 + i) * ptrSize

/-- Theorem (`pwt_header_zero_padding_layout`): every field of the 64-byte cache-line
`FmxPwtHeader` sits at its natural alignment boundary across offsets
`0, 4, 6, 8, 12, 16, 20, 24, 32, 40, 48, 56, 64` with zero implicit internal or tail padding
on both `LP64` (`align = 8`) and `ILP32` (`align = 4`). -/
theorem pwt_header_zero_padding_layout :
    let offMagic := 0
    let offMajor := offMagic + 4
    let offMinor := offMajor + 2
    let offStructBytes := offMinor + 2
    let offFlags := offStructBytes + 4
    let offSlotCount := offFlags + 4
    let offPad := offSlotCount + 4
    let offHash0 := offPad + 4
    let offHash1 := offHash0 + 8
    let offHash2 := offHash1 + 8
    let offHash3 := offHash2 + 8
    let offReserved := offHash3 + 8
    let totalBytes := offReserved + 8
    offMagic = 0 ∧ offMagic % 4 = 0 ∧
    offMajor = 4 ∧ offMajor % 2 = 0 ∧
    offMinor = 6 ∧ offMinor % 2 = 0 ∧
    offStructBytes = 8 ∧ offStructBytes % 4 = 0 ∧
    offFlags = 12 ∧ offFlags % 4 = 0 ∧
    offSlotCount = ABI_HEADER_BYTES ∧ offSlotCount = 16 ∧ offSlotCount % 4 = 0 ∧
    offPad = 20 ∧ offPad % 4 = 0 ∧
    offHash0 = 24 ∧ offHash0 % 8 = 0 ∧ offHash0 % 4 = 0 ∧
    offHash1 = 32 ∧ offHash1 % 8 = 0 ∧ offHash1 % 4 = 0 ∧
    offHash2 = 40 ∧ offHash2 % 8 = 0 ∧ offHash2 % 4 = 0 ∧
    offHash3 = 48 ∧ offHash3 % 8 = 0 ∧ offHash3 % 4 = 0 ∧
    offReserved = 56 ∧ offReserved % 8 = 0 ∧ offReserved % 4 = 0 ∧
    totalBytes = PWT_HEADER_BYTES ∧ totalBytes = 64 ∧
    totalBytes % 64 = 0 ∧ totalBytes % 8 = 0 ∧ totalBytes % 4 = 0 ∧
    PWT_DROP_FN_OFFSET = 64 ∧
    pwtMethodSlotOffset 0 8 = 72 ∧
    pwtMethodSlotOffset 0 4 = 68 := by
  decide

/-- Theorem (`pwt_slot_in_bounds_iff`): for any positive pointer width `ptrSize > 0`,
the byte-range check `pwtSlotEndOffset i ptrSize ≤ pwtTableBytes n ptrSize` is strictly
equivalent to the slot-index check `i < n`. -/
theorem pwt_slot_in_bounds_iff (i n ptrSize : Nat) (hPtr : 0 < ptrSize) :
    pwtSlotEndOffset i ptrSize ≤ pwtTableBytes n ptrSize ↔ i < n := by
  unfold pwtSlotEndOffset pwtTableBytes PWT_HEADER_BYTES
  constructor
  · intro h
    have hmul : (2 + i) * ptrSize ≤ (1 + n) * ptrSize := by omega
    have hle : 2 + i ≤ 1 + n := Nat.le_of_mul_le_mul_right hmul hPtr
    omega
  · intro hlt
    have hle : 2 + i ≤ 1 + n := by omega
    have hmul : (2 + i) * ptrSize ≤ (1 + n) * ptrSize := Nat.mul_le_mul_right ptrSize hle
    omega

/-! ## 2. PWT Descriptor, Cold Validation & Monotonic-Prefix Subtyping -/

/-- Fermix `"FMX1"` 64-byte cache-line `FmxPwtHeader` (`fermix_pwt_t`) descriptor. -/
structure PwtHeader where
  header : FmxAbiHeader
  slot_count : Nat
  pad : Nat := 0
  interface_hash0 : Nat
  interface_hash1 : Nat
  interface_hash2 : Nat
  interface_hash3 : Nat
  reserved : Nat := 0
  deriving DecidableEq, Repr

/-- Compare the 256-bit `interface_hash[4]` limbs between two PWT headers. -/
def pwtHashEq (h1 h2 : PwtHeader) : Bool :=
  (h1.interface_hash0 == h2.interface_hash0) &&
  (h1.interface_hash1 == h2.interface_hash1) &&
  (h1.interface_hash2 == h2.interface_hash2) &&
  (h1.interface_hash3 == h2.interface_hash3)

/-- A concrete Protocol Witness Table: 64-byte `FmxPwtHeader` plus ordered nullable method
slot entries (`none` models a NULL function pointer falling back to the default thunk). -/
structure PwtTable where
  header : PwtHeader
  slots : List (Option Nat)
  deriving DecidableEq, Repr

/-- Cold-path validation run once when binding a PWT handle:
checks full `FmxAbiHeader` (`struct_bytes ≥ pwtTableBytes slot_count ptrSize`, monotonic
tail-append safe), `_pad == 0`, and all 4 limbs of the 256-bit `interface_hash[4]`.
Matches `docs/abi.md` and `abi_ir.fmx` (`fmx_pwt_header_is_valid` in C and Rust):
`reserved` is MBZ-on-write and MUST be ignored on read unless an incompatible flag is set. -/
def pwtColdValidate (ptrSize : Nat) (expH0 expH1 expH2 expH3 : Nat) (h : PwtHeader) : Bool :=
  abiHeaderValid (pwtTableBytes h.slot_count ptrSize) h.header &&
  (h.pad == 0) &&
  (h.interface_hash0 == expH0) &&
  (h.interface_hash1 == expH1) &&
  (h.interface_hash2 == expH2) &&
  (h.interface_hash3 == expH3)

/-- Structural read/cold validity of `FmxPwtHeader` for pointer width `ptrSize`:
exact `"FMX1"` magic, major version `1`, 16-bit `abi_minor`, zero `INCOMPAT` flags,
`header.struct_bytes ≥ pwtTableBytes slot_count ptrSize` (monotonic tail-append safe),
and `_pad = 0`. `reserved` is ignored on read unless an `INCOMPAT` flag bit is set. -/
def PwtHeaderValid (ptrSize : Nat) (h : PwtHeader) : Prop :=
  h.header.abi_magic = PWT_MAGIC ∧
  h.header.abi_major = PWT_ABI_MAJOR ∧
  h.header.abi_minor < 65536 ∧
  incompatFlags h.header.flags = 0 ∧
  h.header.struct_bytes ≥ pwtTableBytes h.slot_count ptrSize ∧
  h.pad = 0

/-- Producer-side MBZ-on-write validity: read validity plus `reserved = 0`. -/
def PwtProducerHeaderValid (ptrSize : Nat) (h : PwtHeader) : Prop :=
  PwtHeaderValid ptrSize h ∧ h.reserved = 0

/-- Exact equivalence between `pwtColdValidate` and `PwtHeaderValid` plus hash equality. -/
theorem pwtColdValidate_iff (ptrSize expH0 expH1 expH2 expH3 : Nat) (h : PwtHeader) :
    pwtColdValidate ptrSize expH0 expH1 expH2 expH3 h = true ↔
      PwtHeaderValid ptrSize h ∧
      h.interface_hash0 = expH0 ∧
      h.interface_hash1 = expH1 ∧
      h.interface_hash2 = expH2 ∧
      h.interface_hash3 = expH3 := by
  simp only [pwtColdValidate, abiHeaderValid, PwtHeaderValid, PWT_MAGIC, PWT_ABI_MAJOR,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- Structural validity of a concrete `PwtTable`: valid header and `slots.length = slot_count`. -/
def PwtTableValid (ptrSize : Nat) (t : PwtTable) : Prop :=
  PwtHeaderValid ptrSize t.header ∧
  t.slots.length = t.header.slot_count

/-- Slot-level compatibility: every non-null (`some sig`) slot in `oldSlot` must be preserved
identically in `newSlot`; a nullable (`none`) slot may remain `none` or be populated in a
newer version without breaking callers that fall back to the default thunk. -/
def SlotRefines (oldSlot newSlot : Option Nat) : Prop :=
  ∀ sig, oldSlot = some sig → newSlot = some sig

/-- Monotonic-prefix subtyping (`PrefixSub ptrSize v1 v2`):
`v2` is an ABI-compatible append-only evolution of `v1` preserving all 256 bits of
`interface_hash[4]`, non-decreasing `abi_minor`, `slot_count`, and `struct_bytes`, and
refining every existing slot index/signature. -/
def PrefixSub (ptrSize : Nat) (v1 v2 : PwtTable) : Prop :=
  PwtTableValid ptrSize v1 ∧
  PwtTableValid ptrSize v2 ∧
  v1.header.interface_hash0 = v2.header.interface_hash0 ∧
  v1.header.interface_hash1 = v2.header.interface_hash1 ∧
  v1.header.interface_hash2 = v2.header.interface_hash2 ∧
  v1.header.interface_hash3 = v2.header.interface_hash3 ∧
  v1.header.header.abi_minor ≤ v2.header.header.abi_minor ∧
  v1.header.slot_count ≤ v2.header.slot_count ∧
  v1.header.header.struct_bytes ≤ v2.header.header.struct_bytes ∧
  (∀ (i : Nat) (h1 : i < v1.slots.length) (h2 : i < v2.slots.length),
    SlotRefines v1.slots[i] v2.slots[i])

/-- Theorem (`prefixSub_refl`): `PrefixSub` is reflexive for every valid `PwtTable`. -/
theorem prefixSub_refl {ptrSize : Nat} {v : PwtTable} (hv : PwtTableValid ptrSize v) :
    PrefixSub ptrSize v v := by
  refine ⟨hv, hv, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
  intro i _ _ sig hsig
  exact hsig

/-- Theorem (`prefixSub_trans`): `PrefixSub` is transitive across multi-step minor upgrades. -/
theorem prefixSub_trans {ptrSize : Nat} {v1 v2 v3 : PwtTable}
    (h12 : PrefixSub ptrSize v1 v2) (h23 : PrefixSub ptrSize v2 v3) :
    PrefixSub ptrSize v1 v3 := by
  obtain ⟨hv1, hv2, h012, h112, h212, h312, hMin12, hCnt12, hSz12, hSlots12⟩ := h12
  obtain ⟨_, hv3, h023, h123, h223, h323, hMin23, hCnt23, hSz23, hSlots23⟩ := h23
  refine ⟨hv1, hv3, h012.trans h023, h112.trans h123, h212.trans h223, h312.trans h323,
    Nat.le_trans hMin12 hMin23, Nat.le_trans hCnt12 hCnt23, Nat.le_trans hSz12 hSz23, ?_⟩
  intro i hi1 hi3 sig hsig
  have hi2 : i < v2.slots.length := by
    have hlen1 := hv1.2
    have hlen2 := hv2.2
    omega
  exact hSlots23 i hi2 hi3 sig (hSlots12 i hi1 hi2 sig hsig)

/-- Theorem (`prefixSub_preserves_slot`): if `PrefixSub ptrSize v1 v2`, then every non-null
slot `i < v1.header.slot_count` keeps its exact signature in `v2` and
`v1.header.header.struct_bytes ≤ v2.header.header.struct_bytes`. -/
theorem prefixSub_preserves_slot {ptrSize : Nat} {v1 v2 : PwtTable}
    (hSub : PrefixSub ptrSize v1 v2) {i sig : Nat} (hi : i < v1.header.slot_count)
    (hsig : v1.slots[i]? = some (some sig)) :
    v2.slots[i]? = some (some sig) ∧
    v1.header.header.struct_bytes ≤ v2.header.header.struct_bytes := by
  obtain ⟨hv1, hv2, _, _, _, _, _, hCnt, hSz, hSlots⟩ := hSub
  have hlen1 := hv1.2
  have hlen2 := hv2.2
  have hi1 : i < v1.slots.length := by omega
  have hi2 : i < v2.slots.length := by omega
  constructor
  · rw [List.getElem?_eq_getElem hi1] at hsig
    have h1 : v1.slots[i] = some sig := Option.some.inj hsig
    rw [List.getElem?_eq_getElem hi2, hSlots i hi1 hi2 sig h1]
  · exact hSz

/-- Append-only minor PWT upgrade constructor: appends `newSlots` at the tail and updates
`abi_minor`, `slot_count`, and `struct_bytes` while keeping `_pad = 0` and `reserved = 0`. -/
def appendPwtSlots (ptrSize : Nat) (v : PwtTable) (newMinor : Nat)
    (newSlots : List (Option Nat)) : PwtTable :=
  let totalSlots := v.header.slot_count + newSlots.length
  let newStructBytes := max v.header.header.struct_bytes (pwtTableBytes totalSlots ptrSize)
  { header := {
      header := {
        abi_magic := v.header.header.abi_magic
        abi_major := v.header.header.abi_major
        abi_minor := newMinor
        struct_bytes := newStructBytes
        flags := v.header.header.flags
      }
      slot_count := totalSlots
      pad := 0
      interface_hash0 := v.header.interface_hash0
      interface_hash1 := v.header.interface_hash1
      interface_hash2 := v.header.interface_hash2
      interface_hash3 := v.header.interface_hash3
      reserved := 0
    }
    slots := v.slots ++ newSlots
  }

/-- Theorem (`prefixSub_append_valid`): appending any list of trailing method slots with
`v.header.header.abi_minor ≤ newMinor < 65536` produces a valid monotonic-prefix subtype. -/
theorem prefixSub_append_valid {ptrSize : Nat} {v : PwtTable}
    (hv : PwtTableValid ptrSize v) {newMinor : Nat}
    (hMinorGe : v.header.header.abi_minor ≤ newMinor) (hMinorLt : newMinor < 65536)
    (newSlots : List (Option Nat)) :
    PrefixSub ptrSize v (appendPwtSlots ptrSize v newMinor newSlots) := by
  have ⟨⟨hMag, hMaj, _, hFlags, _, _⟩, hLen⟩ := hv
  have hvNew : PwtTableValid ptrSize (appendPwtSlots ptrSize v newMinor newSlots) := by
    refine ⟨⟨hMag, hMaj, hMinorLt, hFlags, Nat.le_max_right _ _, rfl⟩, ?_⟩
    simp [appendPwtSlots, List.length_append, hLen]
  refine ⟨hv, hvNew, rfl, rfl, rfl, rfl, hMinorGe, Nat.le_add_right _ _, Nat.le_max_left _ _, ?_⟩
  intro i hi1 hi2 sig hsig
  simpa [appendPwtSlots, List.getElem_append_left hi1] using hsig

/-! ## 3. Cold/Hot Split Dispatch & Nullable Slot Fallback Soundness -/

/-- Outcome of caller-side PWT dispatch for method index `idx` with verified ABI signature `sig`. -/
inductive DispatchTarget where
  | providerSlot (idx : Nat) (sig : Nat)
  | defaultFallback (idx : Nat) (sig : Nat)
  deriving DecidableEq, Repr

/-- Hot-path PWT dispatcher executed AFTER cold-path validation has already succeeded:
checks only `i < vProv.header.slot_count` and whether slot `i` is non-null (`some sig`);
out-of-bounds or nullable (`none`) slots safely invoke the caller's static default thunk. -/
def pwtHotDispatch (vProv : PwtTable) (i callerSig : Nat) : DispatchTarget :=
  if i < vProv.header.slot_count then
    match vProv.slots[i]? with
    | some (some provSig) => .providerSlot i provSig
    | _ => .defaultFallback i callerSig
  else
    .defaultFallback i callerSig

/-- Full caller-side PWT dispatcher combining cold-path header validation with hot-path dispatch. -/
def pwtDispatch (ptrSize : Nat) (vCaller vProv : PwtTable) (i : Nat) : Option DispatchTarget :=
  match vCaller.slots[i]? with
  | some (some callerSig) =>
      if pwtColdValidate ptrSize
           vCaller.header.interface_hash0
           vCaller.header.interface_hash1
           vCaller.header.interface_hash2
           vCaller.header.interface_hash3
           vProv.header then
        some (pwtHotDispatch vProv i callerSig)
      else
        none
  | _ => none

/-- Symmetric prefix-compatibility between a caller's compiled interface table `vCaller`
and a dynamically loaded provider's table `vProv`: either the provider is older
(`PrefixSub ptrSize vProv vCaller`) or newer/equal (`PrefixSub ptrSize vCaller vProv`). -/
def PrefixCompatible (ptrSize : Nat) (vCaller vProv : PwtTable) : Prop :=
  PrefixSub ptrSize vProv vCaller ∨ PrefixSub ptrSize vCaller vProv

/-- Theorem (`pwt_nullable_slot_fallback_sound`): when a provider slot is `NULL` (`none`) —
even if `i < vProv.header.slot_count` — hot-path dispatch safely falls back to the caller's
default thunk instead of dereferencing a null function pointer. -/
theorem pwt_nullable_slot_fallback_sound
    {ptrSize : Nat} {vCaller vProv : PwtTable} {i callerSig : Nat}
    (hCaller : vCaller.slots[i]? = some (some callerSig))
    (hCold : pwtColdValidate ptrSize
      vCaller.header.interface_hash0
      vCaller.header.interface_hash1
      vCaller.header.interface_hash2
      vCaller.header.interface_hash3
      vProv.header = true)
    (hNull : vProv.slots[i]? = some none) :
    pwtHotDispatch vProv i callerSig = .defaultFallback i callerSig ∧
    pwtDispatch ptrSize vCaller vProv i = some (.defaultFallback i callerSig) := by
  have hHot : pwtHotDispatch vProv i callerSig = .defaultFallback i callerSig := by
    unfold pwtHotDispatch
    split <;> simp [hNull]
  refine ⟨hHot, ?_⟩
  simp [pwtDispatch, hCaller, hCold, hHot]

/-- Main Theorem (`pwt_dispatch_sound`):
For any positive pointer width `ptrSize > 0`, any prefix-compatible `(vCaller, vProv)`,
and any caller-declared non-null method slot `i` with signature `sig`:
- Cold validation succeeds and `pwtDispatch` agrees identically with `pwtHotDispatch`.
- If `i < vProv.header.slot_count` and slot `i` is non-null, dispatch invokes the exact
  provider slot `i` with matching signature `sig` and strictly in-bounds byte access
  `pwtSlotEndOffset i ptrSize ≤ vProv.header.header.struct_bytes`.
- If `vProv.header.slot_count ≤ i` OR provider slot `i` is nullable (`some none`), dispatch
  safely invokes `.defaultFallback i sig` — never dereferencing null or reading out of bounds. -/
theorem pwt_dispatch_sound
    {ptrSize : Nat} (hPtr : 0 < ptrSize)
    {vCaller vProv : PwtTable}
    (hCompat : PrefixCompatible ptrSize vCaller vProv)
    {i sig : Nat}
    (hCallerSlot : vCaller.slots[i]? = some (some sig)) :
    pwtDispatch ptrSize vCaller vProv i = some (pwtHotDispatch vProv i sig) ∧
    (i < vProv.header.slot_count →
      (vProv.slots[i]? = some (some sig) ∧
       pwtHotDispatch vProv i sig = .providerSlot i sig ∧
       pwtSlotEndOffset i ptrSize ≤ vProv.header.header.struct_bytes) ∨
      (vProv.slots[i]? = some none ∧
       pwtHotDispatch vProv i sig = .defaultFallback i sig)) ∧
    (vProv.header.slot_count ≤ i →
      pwtHotDispatch vProv i sig = .defaultFallback i sig) := by
  have hCommon :
      PwtTableValid ptrSize vCaller ∧
      PwtTableValid ptrSize vProv ∧
      vProv.header.interface_hash0 = vCaller.header.interface_hash0 ∧
      vProv.header.interface_hash1 = vCaller.header.interface_hash1 ∧
      vProv.header.interface_hash2 = vCaller.header.interface_hash2 ∧
      vProv.header.interface_hash3 = vCaller.header.interface_hash3 := by
    rcases hCompat with hOld | hNew
    · obtain ⟨hvP, hvC, h0, h1, h2, h3, _, _, _, _⟩ := hOld
      exact ⟨hvC, hvP, h0, h1, h2, h3⟩
    · obtain ⟨hvC, hvP, h0, h1, h2, h3, _, _, _, _⟩ := hNew
      exact ⟨hvC, hvP, h0.symm, h1.symm, h2.symm, h3.symm⟩
  obtain ⟨hvC, hvP, h0, h1, h2, h3⟩ := hCommon
  have hCold : pwtColdValidate ptrSize
      vCaller.header.interface_hash0
      vCaller.header.interface_hash1
      vCaller.header.interface_hash2
      vCaller.header.interface_hash3
      vProv.header = true :=
    (pwtColdValidate_iff ptrSize _ _ _ _ vProv.header).mpr ⟨hvP.1, h0, h1, h2, h3⟩
  have hiC : i < vCaller.slots.length := by
    cases hlt : Nat.decLt i vCaller.slots.length with
    | isTrue h => exact h
    | isFalse h =>
        have hge : vCaller.slots.length ≤ i := Nat.le_of_not_lt h
        rw [List.getElem?_eq_none hge] at hCallerSlot
        cases hCallerSlot
  have hCallerElem : vCaller.slots[i] = some sig := by
    rw [List.getElem?_eq_getElem hiC] at hCallerSlot
    exact Option.some.inj hCallerSlot
  refine ⟨by simp [pwtDispatch, hCallerSlot, hCold], ?_, ?_⟩
  · intro hiProv
    have hiP : i < vProv.slots.length := by have := hvP.2; omega
    have hInBounds : pwtSlotEndOffset i ptrSize ≤ vProv.header.header.struct_bytes :=
      Nat.le_trans ((pwt_slot_in_bounds_iff i vProv.header.slot_count ptrSize hPtr).mpr hiProv)
        hvP.1.2.2.2.2.1
    cases hElem : vProv.slots[i] with
    | none =>
      right
      have hProvQ : vProv.slots[i]? = some none := by
        rw [List.getElem?_eq_getElem hiP, hElem]
      exact ⟨hProvQ, by simp [pwtHotDispatch, hiProv, hProvQ]⟩
    | some pSig =>
      left
      have hEq : pSig = sig := by
        rcases hCompat with hOld | hNew
        · have hRef := hOld.2.2.2.2.2.2.2.2.2 i hiP hiC pSig hElem
          rw [hCallerElem] at hRef
          exact Option.some.inj hRef.symm
        · have hRef := hNew.2.2.2.2.2.2.2.2.2 i hiC hiP sig hCallerElem
          rw [hElem] at hRef
          exact Option.some.inj hRef
      subst hEq
      have hProvQ : vProv.slots[i]? = some (some pSig) := by
        rw [List.getElem?_eq_getElem hiP, hElem]
      exact ⟨hProvQ, by simp [pwtHotDispatch, hiProv, hProvQ], hInBounds⟩
  · intro hGeProv
    have hNotLt : ¬ (i < vProv.header.slot_count) := by omega
    simp [pwtHotDispatch, hNotLt]

/-! ## 4. Concrete `v1.0 ↔ v1.1` Hot-Upgrade, Nullable Slot & Rejection Witnesses -/

/-- Concrete `v1.0` PWT (2 method slots + `drop_fn`) parameterized by `ptrSize`
(`8` for LP64 → `88 B`, `4` for ILP32 → `76 B`). -/
def examplePwtV1_0 (ptrSize : Nat) : PwtTable where
  header := {
    header := {
      abi_magic := PWT_MAGIC
      abi_major := PWT_ABI_MAJOR
      abi_minor := 0
      struct_bytes := pwtTableBytes 2 ptrSize
      flags := 0
    }
    slot_count := 2
    pad := 0
    interface_hash0 := 0xA1B2C3D4E5F60708
    interface_hash1 := 0x1122334455667788
    interface_hash2 := 0x99AABBCCDDEEFF00
    interface_hash3 := 0x0F1E2D3C4B5A6978
    reserved := 0
  }
  slots := [some 101, some 102]

/-- Concrete `v1.1` PWT (appends slot 2 with signature `103` and default fallback). -/
def examplePwtV1_1 (ptrSize : Nat) : PwtTable :=
  appendPwtSlots ptrSize (examplePwtV1_0 ptrSize) 1 [some 103]

/-- Theorem (`pwt_hot_upgrade_v1_0_to_v1_1_witness`): machine-checked bidirectional
`v1.0 ↔ v1.1` hot-upgrade witness on both `LP64` (`ptrSize = 8`, `88 B → 96 B`) and
`ILP32` (`ptrSize = 4`, `76 B → 80 B`). -/
theorem pwt_hot_upgrade_v1_0_to_v1_1_witness :
    (examplePwtV1_0 8).header.header.struct_bytes = 88 ∧
    (examplePwtV1_1 8).header.header.struct_bytes = 96 ∧
    (examplePwtV1_0 4).header.header.struct_bytes = 76 ∧
    (examplePwtV1_1 4).header.header.struct_bytes = 80 ∧
    pwtDispatch 8 (examplePwtV1_1 8) (examplePwtV1_0 8) 0 = some (.providerSlot 0 101) ∧
    pwtDispatch 8 (examplePwtV1_1 8) (examplePwtV1_0 8) 1 = some (.providerSlot 1 102) ∧
    pwtDispatch 8 (examplePwtV1_1 8) (examplePwtV1_0 8) 2 = some (.defaultFallback 2 103) ∧
    pwtDispatch 8 (examplePwtV1_0 8) (examplePwtV1_1 8) 0 = some (.providerSlot 0 101) ∧
    pwtDispatch 8 (examplePwtV1_0 8) (examplePwtV1_1 8) 1 = some (.providerSlot 1 102) ∧
    pwtDispatch 4 (examplePwtV1_1 4) (examplePwtV1_0 4) 2 = some (.defaultFallback 2 103) := by
  decide

/-- Theorem (`pwt_nullable_slot_fallback_witness`): a `v1.1` provider leaving slot `2` as
`NULL` (`none`) still passes cold validation and safely dispatches to `.defaultFallback 2 103`. -/
theorem pwt_nullable_slot_fallback_witness :
    let provNull : PwtTable := appendPwtSlots 8 (examplePwtV1_0 8) 1 [none]
    pwtDispatch 8 (examplePwtV1_1 8) provNull 2 = some (.defaultFallback 2 103) := by
  decide

/-- Theorem (`pwt_cold_rejects_bad_pad_incompat_hash_or_trunc_witness`): cold validation rejects
non-zero `_pad`, non-zero `INCOMPAT` flag bit, mismatched 256-bit hash limb, or truncated `struct_bytes`. -/
theorem pwt_cold_rejects_bad_pad_incompat_hash_or_trunc_witness :
    let h := (examplePwtV1_0 8).header
    pwtColdValidate 8 h.interface_hash0 h.interface_hash1 h.interface_hash2 h.interface_hash3
      { h with pad := 1 } = false ∧
    pwtColdValidate 8 h.interface_hash0 h.interface_hash1 h.interface_hash2 h.interface_hash3
      { h with header := { h.header with flags := 0x00010000 } } = false ∧
    pwtColdValidate 8 h.interface_hash0 h.interface_hash1 h.interface_hash2 h.interface_hash3
      { h with interface_hash3 := 0 } = false ∧
    pwtColdValidate 8 h.interface_hash0 h.interface_hash1 h.interface_hash2 h.interface_hash3
      { h with header := { h.header with struct_bytes := 87 } } = false := by
  decide

/-- Theorem (`pwt_cold_accepts_nonzero_reserved_without_incompat_flag`): per `docs/abi.md`
(MBZ-on-write, ignore-unless-flagged-on-read), a consumer accepts a provider whose `reserved`
field is non-zero when no `INCOMPAT` flag bit is set. -/
theorem pwt_cold_accepts_nonzero_reserved_without_incompat_flag :
    let h := (examplePwtV1_0 8).header
    pwtColdValidate 8 h.interface_hash0 h.interface_hash1 h.interface_hash2 h.interface_hash3
      { h with reserved := 1 } = true := by
  decide

/-- Theorem (`pwt_producer_enforces_reserved_zero_mbz`): producers still MUST emit `reserved = 0`. -/
theorem pwt_producer_enforces_reserved_zero_mbz :
    let h := (examplePwtV1_0 8).header
    PwtProducerHeaderValid 8 h ∧
    ¬ PwtProducerHeaderValid 8 { h with reserved := 1 } := by
  constructor
  · exact ⟨⟨rfl, rfl, by decide, rfl, by decide, rfl⟩, rfl⟩
  · intro ⟨_, hRes⟩
    simp at hRes

/-- Theorem (`pwt_rejects_reordered_or_mutated_slot_witness`): reordering existing slots
(`[some 101, some 102] -> [some 102, some 101]`) or mutating an existing slot signature
(`some 102 -> some 999`) violates `PrefixSub`. -/
theorem pwt_rejects_reordered_or_mutated_slot_witness :
    let reordered : PwtTable := {
      header := (examplePwtV1_0 8).header
      slots := [some 102, some 101]
    }
    let mutated : PwtTable := {
      header := (examplePwtV1_0 8).header
      slots := [some 101, some 999]
    }
    ¬ PrefixSub 8 (examplePwtV1_0 8) reordered ∧
    ¬ PrefixSub 8 (examplePwtV1_0 8) mutated := by
  constructor
  · intro hSub
    have h0 := hSub.2.2.2.2.2.2.2.2.2 0 (by decide) (by decide) 101 (by decide)
    simp at h0
  · intro hSub
    have h1 := hSub.2.2.2.2.2.2.2.2.2 1 (by decide) (by decide) 102 (by decide)
    simp at h1

/-- Theorem (`pwt_v1_0_consumer_accepts_v1_1_provider`):
Under monotonic prefix evolution from `v1_0` to `v1_1` (non-decreasing `slot_count`,
tail growth of `struct_bytes`, unchanged root-prefix `interface_hash[4]`, `_pad = 0`,
`abi_minor < 65536`, and zero `INCOMPAT` flags; `reserved` ignored on read):
1. The `v1.0` consumer's cold validator accepts the `v1.1` provider header.
2. Every slot index `i < v1_0.header.slot_count` stays strictly in bounds inside `v1_1`.
3. Every non-null `v1.0` method slot dispatches identically to `.providerSlot i sig`. -/
theorem pwt_v1_0_consumer_accepts_v1_1_provider
    {ptrSize : Nat} (hPtr : 0 < ptrSize)
    {v1_0 v1_1 : PwtTable}
    (hSub : PrefixSub ptrSize v1_0 v1_1) :
    pwtColdValidate ptrSize
      v1_0.header.interface_hash0
      v1_0.header.interface_hash1
      v1_0.header.interface_hash2
      v1_0.header.interface_hash3
      v1_1.header = true ∧
    (∀ i, i < v1_0.header.slot_count →
      pwtSlotEndOffset i ptrSize ≤ v1_1.header.header.struct_bytes) ∧
    (∀ i sig, i < v1_0.header.slot_count →
      v1_0.slots[i]? = some (some sig) →
      pwtDispatch ptrSize v1_0 v1_1 i = some (.providerSlot i sig)) := by
  have ⟨hv0, hv1, h0, h1, h2, h3, _, hCnt, hSz, _⟩ := hSub
  have hCold : pwtColdValidate ptrSize
      v1_0.header.interface_hash0
      v1_0.header.interface_hash1
      v1_0.header.interface_hash2
      v1_0.header.interface_hash3
      v1_1.header = true :=
    (pwtColdValidate_iff ptrSize _ _ _ _ v1_1.header).mpr
      ⟨hv1.1, h0.symm, h1.symm, h2.symm, h3.symm⟩
  refine ⟨hCold, ?_, ?_⟩
  · intro i hi
    exact Nat.le_trans ((pwt_slot_in_bounds_iff i v1_0.header.slot_count ptrSize hPtr).mpr hi)
      (Nat.le_trans hv0.1.2.2.2.2.1 hSz)
  · intro i sig hi hslot
    have hsound := pwt_dispatch_sound hPtr (Or.inr hSub) hslot
    have hi1 : i < v1_1.header.slot_count := Nat.lt_of_lt_of_le hi hCnt
    have hpres := (prefixSub_preserves_slot hSub hi hslot).1
    rcases hsound.2.1 hi1 with ⟨_, hHot, _⟩ | ⟨hNull, _⟩
    · rw [hsound.1, hHot]
    · rw [hpres] at hNull
      cases hNull

end FermixFormal.PwtMonotonicPrefix
