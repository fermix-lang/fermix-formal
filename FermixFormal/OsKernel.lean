/-!
# `FermixFormal.OsKernel` — Formalization of `fermix-os` Core Subsystems

Directly models and proves safety invariants of the three foundational pure-Fermix
kernel subsystems in `fermix-lang/fermix-os`:

1. **VMM 4-Level Page Table (`kernel/src/vmm.fmx`) — Strict W^X Enforcement**:
   - `vmm_wx_invariant`: No page mapped via `pteFlagsForPerm` is ever simultaneously
     Writable (`bit 1`) and Executable (`NX bit 63 = 0`).
   - `vmm_rwx_rejected`: `PERM_RWX_FORBIDDEN` (`4`) is unconditionally rejected.
2. **Lock-Free SPSC Ring Buffer (`kernel/src/spsc.fmx`)**:
   - `spsc_mask_in_bounds`: Bitmask index `idx &&& 63` is strictly `< 64` for all `UInt64`
     (static bounds-check elimination).
   - `spsc_push_preserves_bound` & `spsc_pop_preserves_bound`: `0 ≤ tail - head ≤ 64`
     is preserved across every `push` and `pop` step (never overflows or underflows).
3. **PMM Physical Frame Bitmap Allocator (`kernel/src/pmm.fmx`)**:
   - `pmm_alloc_disjoint`: Allocating a free frame marks it occupied so the next
     allocation can never return the same physical frame (zero double-allocation).
-/

namespace FermixFormal.OsKernel

/-! ## 1. VMM W^X Invariant (`fermix-os/kernel/src/vmm.fmx`) -/

def ptePresent  : UInt64 := 1
def pteWritable : UInt64 := 2
def pteNx       : UInt64 := (1 : UInt64) <<< 63

def permRx           : Nat := 1
def permRoNx         : Nat := 2
def permRwNx         : Nat := 3
def permRwxForbidden : Nat := 4

/-- Exact translation of `pte_flags_for_perm` from `fermix-os/kernel/src/vmm.fmx`. -/
def pteFlagsForPerm (permMode : Nat) : Option UInt64 :=
  if permMode = permRx then
    some ptePresent
  else if permMode = permRoNx then
    some (ptePresent ||| pteNx)
  else if permMode = permRwNx then
    some (ptePresent ||| pteWritable ||| pteNx)
  else
    none

/-- A PTE satisfies W^X iff whenever the Writable bit is set, the NX (No-Execute) bit is also set. -/
def pteSatisfiesWX (flags : UInt64) : Prop :=
  (flags &&& pteWritable) ≠ 0 → (flags &&& pteNx) ≠ 0

/-- Theorem 1 (VMM W^X Safety): Every PTE produced by `pteFlagsForPerm` satisfies W^X. -/
theorem vmm_wx_invariant (permMode : Nat) (flags : UInt64)
    (h : pteFlagsForPerm permMode = some flags) :
    pteSatisfiesWX flags := by
  unfold pteFlagsForPerm at h
  split at h
  · cases h
    intro hw
    simp [ptePresent, pteWritable] at hw
  · split at h
    · cases h
      intro hw
      simp [ptePresent, pteWritable, pteNx] at hw
    · split at h
      · cases h
        intro _
        decide
      · cases h

/-- Theorem 2 (VMM RWX Rejection): `PERM_RWX_FORBIDDEN` is unconditionally rejected. -/
theorem vmm_rwx_rejected :
    pteFlagsForPerm permRwxForbidden = none := by
  decide

/-! ## 2. SPSC Lock-Free Ring Buffer (`fermix-os/kernel/src/spsc.fmx`) -/

def spscCap  : Nat := 64
def spscMask : UInt64 := 63

structure SpscState where
  head    : Nat
  tail    : Nat
  dropped : Nat
  deriving DecidableEq, Repr

def SpscState.valid (q : SpscState) : Prop :=
  q.head ≤ q.tail ∧ q.tail - q.head ≤ spscCap

def spscPushStep (q : SpscState) : SpscState × Bool :=
  if q.tail - q.head = spscCap then
    ({ q with dropped := q.dropped + 1 }, false)
  else
    ({ q with tail := q.tail + 1 }, true)

def spscPopStep (q : SpscState) : SpscState × Bool :=
  if q.tail - q.head = 0 then
    (q, false)
  else
    ({ q with head := q.head + 1 }, true)

/-- Theorem 3 (SPSC Static BCE): For all `UInt64` cursors, `idx &&& 63 < 64`. -/
theorem spsc_mask_in_bounds (idx : UInt64) :
    (idx &&& spscMask).toNat < spscCap := by
  change (idx &&& (63 : UInt64)).toNat < 64
  have h : idx.toNat &&& 63 ≤ 63 := Nat.and_le_right
  have hto : (idx &&& (63 : UInt64)).toNat = idx.toNat &&& 63 := by
    simp [UInt64.toNat_and]
  omega

/-- Theorem 4 (SPSC Push Safety): `spscPushStep` preserves `head ≤ tail ∧ tail - head ≤ 64`. -/
theorem spsc_push_preserves_bound (q : SpscState) (hv : q.valid) :
    (spscPushStep q).1.valid := by
  unfold spscPushStep SpscState.valid at *
  rcases hv with ⟨hle, hcap⟩
  split
  · exact ⟨hle, hcap⟩
  · rename_i hne
    dsimp only
    constructor <;> omega

/-- Theorem 5 (SPSC Pop Safety): `spscPopStep` preserves `head ≤ tail ∧ tail - head ≤ 64`. -/
theorem spsc_pop_preserves_bound (q : SpscState) (hv : q.valid) :
    (spscPopStep q).1.valid := by
  unfold spscPopStep SpscState.valid at *
  rcases hv with ⟨hle, hcap⟩
  split
  · exact ⟨hle, hcap⟩
  · rename_i hne
    dsimp only
    constructor <;> omega

/-! ## 3. PMM Physical Frame Allocator (`fermix-os/kernel/src/pmm.fmx`) -/

/-- Abstract physical frame bitmap: `true` means frame is occupied, `false` means free. -/
abbrev FrameBitmap := Nat → Bool

/-- Mark physical frame `f` as allocated in bitmap `bm`. -/
def pmmMarkUsed (bm : FrameBitmap) (f : Nat) : FrameBitmap :=
  fun x => if x = f then true else bm x

/-- Specification of a valid allocation result: returns a frame that was free. -/
def pmmValidAlloc (bm : FrameBitmap) (f : Nat) : Prop :=
  bm f = false

/-- Theorem 6 (PMM Zero Double-Allocation):
If frame `f1` is allocated and marked used, any subsequent valid allocation `f2`
from the updated bitmap is guaranteed to be distinct (`f2 ≠ f1`). -/
theorem pmm_alloc_disjoint (bm : FrameBitmap) (f1 f2 : Nat)
    (h2 : pmmValidAlloc (pmmMarkUsed bm f1) f2) :
    f2 ≠ f1 := by
  intro heq
  subst heq
  simp [pmmValidAlloc, pmmMarkUsed] at h2

end FermixFormal.OsKernel
