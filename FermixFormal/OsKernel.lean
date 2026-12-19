/-!
# `FermixFormal.OsKernel` — Formalization of `fermix-os` Core Subsystems

Directly models and proves safety invariants of the foundational pure-Fermix kernel
subsystems in `fermix-lang/fermix-os`:

1. **VMM 4-Level Page Table (`kernel/src/vmm.fmx`) — Strict W^X Enforcement**:
   - `vmm_wx_invariant`: No page mapped via `pteFlagsForPerm` is ever simultaneously
     Writable (`bit 1`) and Executable (`NX bit 63 = 0`).
   - `vmm_rwx_rejected`: `PERM_RWX_FORBIDDEN` (`4`) and `PERM_USER_RWX_FORBIDDEN` (`8`)
     are unconditionally rejected.
   - All 9 permission modes (`PERM_RX`, `PERM_RO_NX`, `PERM_RW_NX`, `PERM_USER_RX`,
     `PERM_USER_RO_NX`, `PERM_USER_RW_NX`, `PERM_MMIO_UC_NX`, plus both forbidden modes)
     are modelled; kernel modes never set `pteUser`, and `PERM_MMIO_UC_NX` sets
     `ptePcd ||| ptePwt ||| pteNx`.
2. **Host-Bridge IPC (`kernel/src/host_bridge.fmx`)**:
   - `HostBridgeState` captures per-guest usage, per-guest scope masks, channel ownership,
     and channel scope masks.
   - `host_bridge_cross_guest_channel_denied`: a channel owned by guest `a` can never
     authorize a frame from a distinct guest `b`.
   - `host_bridge_ambient_root_rejected`: `OP_AMBIENT_HOST_ROOT` (`99`) is unconditionally
     rejected with `BRIDGE_ERR_NO_AMBIENT_ROOT` (`-8`).
3. **Lock-Free SPSC Ring Buffer (`kernel/src/spsc.fmx`)**:
   - `spsc_mask_in_bounds`: Bitmask index `idx &&& 63` is strictly `< 64` for all `UInt64`
     (static bounds-check elimination).
   - `spsc_push_preserves_bound` & `spsc_pop_preserves_bound`: `0 ≤ tail - head ≤ 64`
     is preserved across every `push` and `pop` step (never overflows or underflows).
4. **PMM Physical Frame Bitmap Allocator (`kernel/src/pmm.fmx`)**:
   - `pmm_alloc_disjoint`: Allocating a free frame marks it occupied so the next
     allocation can never return the same physical frame (zero double-allocation).
-/

namespace FermixFormal.OsKernel

/-! ## 1. VMM W^X Invariant (`fermix-os/kernel/src/vmm.fmx`) -/

def ptePresent  : UInt64 := 1
def pteWritable : UInt64 := 2
def pteUser     : UInt64 := 4
def ptePwt      : UInt64 := 8
def ptePcd      : UInt64 := 16
def ptePs2m     : UInt64 := 128
def pteNx       : UInt64 := (1 : UInt64) <<< 63

/-- All 9 permission modes from `fermix-os/kernel/src/vmm.fmx`. -/
def PERM_RX                 : Nat := 1
def PERM_RO_NX              : Nat := 2
def PERM_RW_NX              : Nat := 3
def PERM_RWX_FORBIDDEN      : Nat := 4
def PERM_USER_RX            : Nat := 5
def PERM_USER_RO_NX         : Nat := 6
def PERM_USER_RW_NX         : Nat := 7
def PERM_USER_RWX_FORBIDDEN : Nat := 8
def PERM_MMIO_UC_NX         : Nat := 9

abbrev permRx               : Nat := PERM_RX
abbrev permRoNx             : Nat := PERM_RO_NX
abbrev permRwNx             : Nat := PERM_RW_NX
abbrev permRwxForbidden     : Nat := PERM_RWX_FORBIDDEN
abbrev permUserRx           : Nat := PERM_USER_RX
abbrev permUserRoNx         : Nat := PERM_USER_RO_NX
abbrev permUserRwNx         : Nat := PERM_USER_RW_NX
abbrev permUserRwxForbidden : Nat := PERM_USER_RWX_FORBIDDEN
abbrev permMmioUcNx         : Nat := PERM_MMIO_UC_NX

/-- Exact translation of `pte_flags_for_perm` from `fermix-os/kernel/src/vmm.fmx`.
Both forbidden RWX modes and unknown modes return `none` (rejected). -/
def pteFlagsForPerm (permMode : Nat) : Option UInt64 :=
  if permMode = PERM_RX then
    some ptePresent
  else if permMode = PERM_RO_NX then
    some (ptePresent ||| pteNx)
  else if permMode = PERM_RW_NX then
    some (ptePresent ||| pteWritable ||| pteNx)
  else if permMode = PERM_USER_RX then
    some (ptePresent ||| pteUser)
  else if permMode = PERM_USER_RO_NX then
    some (ptePresent ||| pteUser ||| pteNx)
  else if permMode = PERM_USER_RW_NX then
    some (ptePresent ||| pteUser ||| pteWritable ||| pteNx)
  else if permMode = PERM_MMIO_UC_NX then
    some (ptePresent ||| pteWritable ||| ptePwt ||| ptePcd ||| pteNx)
  else
    none

/-- Kernel-only permission modes never set `pteUser`. -/
def IsKernelPermMode (permMode : Nat) : Prop :=
  permMode = PERM_RX ∨ permMode = PERM_RO_NX ∨ permMode = PERM_RW_NX ∨
    permMode = PERM_MMIO_UC_NX

/-- User permission modes all set `pteUser`. -/
def IsUserPermMode (permMode : Nat) : Prop :=
  permMode = PERM_USER_RX ∨ permMode = PERM_USER_RO_NX ∨ permMode = PERM_USER_RW_NX

/-- A PTE satisfies W^X iff whenever the Writable bit is set, the NX (No-Execute) bit is also set. -/
def pteSatisfiesWX (flags : UInt64) : Prop :=
  (flags &&& pteWritable) ≠ 0 → (flags &&& pteNx) ≠ 0

/-- Theorem 1 (VMM W^X Safety): Every PTE produced by `pteFlagsForPerm` satisfies W^X. -/
theorem vmm_wx_invariant (permMode : Nat) (flags : UInt64)
    (h : pteFlagsForPerm permMode = some flags) :
    pteSatisfiesWX flags := by
  unfold pteFlagsForPerm at h
  split at h
  · cases h; unfold pteSatisfiesWX; decide
  · split at h
    · cases h; unfold pteSatisfiesWX; decide
    · split at h
      · cases h; unfold pteSatisfiesWX; decide
      · split at h
        · cases h; unfold pteSatisfiesWX; decide
        · split at h
          · cases h; unfold pteSatisfiesWX; decide
          · split at h
            · cases h; unfold pteSatisfiesWX; decide
            · split at h
              · cases h; unfold pteSatisfiesWX; decide
              · cases h

/-- Theorem 2 (VMM RWX Rejection): Both forbidden RWX modes are unconditionally rejected. -/
theorem vmm_rwx_rejected :
    pteFlagsForPerm PERM_RWX_FORBIDDEN = none := by
  decide

/-- User-mode RWX is likewise rejected. -/
theorem vmm_user_rwx_rejected :
    pteFlagsForPerm PERM_USER_RWX_FORBIDDEN = none := by
  decide

/-- All 9 permission-mode translations are pinned to the exact `vmm.fmx` flag formulas. -/
theorem vmm_all_nine_modes_exact :
    pteFlagsForPerm PERM_RX = some ptePresent ∧
    pteFlagsForPerm PERM_RO_NX = some (ptePresent ||| pteNx) ∧
    pteFlagsForPerm PERM_RW_NX = some (ptePresent ||| pteWritable ||| pteNx) ∧
    pteFlagsForPerm PERM_RWX_FORBIDDEN = none ∧
    pteFlagsForPerm PERM_USER_RX = some (ptePresent ||| pteUser) ∧
    pteFlagsForPerm PERM_USER_RO_NX = some (ptePresent ||| pteUser ||| pteNx) ∧
    pteFlagsForPerm PERM_USER_RW_NX =
      some (ptePresent ||| pteUser ||| pteWritable ||| pteNx) ∧
    pteFlagsForPerm PERM_USER_RWX_FORBIDDEN = none ∧
    pteFlagsForPerm PERM_MMIO_UC_NX =
      some (ptePresent ||| pteWritable ||| ptePwt ||| ptePcd ||| pteNx) := by
  decide

/-- Kernel permission modes never set the `pteUser` bit. -/
theorem vmm_kernel_modes_no_user (permMode : Nat) (flags : UInt64)
    (hmode : IsKernelPermMode permMode)
    (h : pteFlagsForPerm permMode = some flags) :
    (flags &&& pteUser) = 0 := by
  rcases hmode with rfl | rfl | rfl | rfl <;>
    simp [pteFlagsForPerm] at h <;>
    cases h <;>
    decide

/-- User permission modes always set the `pteUser` bit. -/
theorem vmm_user_modes_set_user (permMode : Nat) (flags : UInt64)
    (hmode : IsUserPermMode permMode)
    (h : pteFlagsForPerm permMode = some flags) :
    (flags &&& pteUser) = pteUser := by
  rcases hmode with rfl | rfl | rfl <;>
    simp [pteFlagsForPerm] at h <;>
    cases h <;>
    decide

/-- MMIO uncached mode sets `ptePcd`, `ptePwt`, and `pteNx` (and is non-writable-unsafe). -/
theorem vmm_mmio_sets_pcd_pwt_nx :
    pteFlagsForPerm PERM_MMIO_UC_NX =
      some (ptePresent ||| pteWritable ||| ptePwt ||| ptePcd ||| pteNx) ∧
    ((ptePresent ||| pteWritable ||| ptePwt ||| ptePcd ||| pteNx) &&& ptePcd) ≠ 0 ∧
    ((ptePresent ||| pteWritable ||| ptePwt ||| ptePcd ||| pteNx) &&& ptePwt) ≠ 0 ∧
    ((ptePresent ||| pteWritable ||| ptePwt ||| ptePcd ||| pteNx) &&& pteNx) ≠ 0 := by
  decide


/-! ### `vmmMap2m`: Complete `fermix_vmm_map_2m` check/write model (`fermix-os#62`) -/

def isUserPermModeB (permMode : Nat) : Bool :=
  permMode = PERM_USER_RX || permMode = PERM_USER_RO_NX || permMode = PERM_USER_RW_NX

/-- Result of executing the `fermix_vmm_map_2m` path.  `pml4Entry`/`pdptEntry` are the
intermediate page-table entries that carry `USER` for user mappings; `leafEntry` carries the
leaf permission flags plus the PS (2 MiB huge-page) bit.  `physAddr` records the aligned
physical base accepted by the parameter checks (checked against the 52-bit mask). -/
structure VmmMap2mResult where
  status : Int
  allowUser : Bool
  pml4Entry : UInt64
  pdptEntry : UInt64
  leafEntry : UInt64
  physAddr : Nat
  deriving DecidableEq, Repr

def vmm2mAlign : Nat := 2097152
def vmmPhysAddrLimit : Nat := 4503599627370496 -- 1 << 52

def vmmMap2m (virt phys permMode : Nat) : VmmMap2mResult :=
  if permMode = PERM_RWX_FORBIDDEN ∨ permMode = PERM_USER_RWX_FORBIDDEN then
    { status := -3, allowUser := false, pml4Entry := 0, pdptEntry := 0,
      leafEntry := 0, physAddr := 0 }
  else
    match pteFlagsForPerm permMode with
    | none =>
      { status := -4, allowUser := false, pml4Entry := 0, pdptEntry := 0,
        leafEntry := 0, physAddr := 0 }
    | some leafFlags =>
      if virt % vmm2mAlign ≠ 0 ∨ phys % vmm2mAlign ≠ 0 ∨ phys ≥ vmmPhysAddrLimit then
        { status := -1, allowUser := false, pml4Entry := 0, pdptEntry := 0,
          leafEntry := 0, physAddr := 0 }
      else
        let user := isUserPermModeB permMode
        let inter : UInt64 := ptePresent ||| pteWritable ||| (if user then pteUser else 0)
        { status := 0
          allowUser := user
          pml4Entry := inter
          pdptEntry := inter
          leafEntry := leafFlags ||| ptePs2m
          physAddr := phys }

private theorem uint64_or_ps_writable (x : UInt64) :
    ((x ||| ptePs2m) &&& pteWritable) = (x &&& pteWritable) := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, UInt64.toBitVec_or, ptePs2m, pteWritable]
  rw [BitVec.and_or_distrib_right]
  simp

private theorem uint64_or_ps_nx (x : UInt64) :
    ((x ||| ptePs2m) &&& pteNx) = (x &&& pteNx) := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, UInt64.toBitVec_or, ptePs2m, pteNx]
  rw [BitVec.and_or_distrib_right]
  simp

private theorem uint64_or_ps_ps (x : UInt64) :
    ((x ||| ptePs2m) &&& ptePs2m) = ptePs2m := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, UInt64.toBitVec_or, ptePs2m]
  rw [BitVec.and_or_distrib_right]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or]

private theorem uint64_or_ps_user (x : UInt64) :
    ((x ||| ptePs2m) &&& pteUser) = (x &&& pteUser) := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, UInt64.toBitVec_or, ptePs2m, pteUser]
  rw [BitVec.and_or_distrib_right]
  simp

/-- Characterisation of every successful `vmmMap2m` execution. -/
private theorem vmmMap2m_success (virt phys permMode : Nat)
    (h : (vmmMap2m virt phys permMode).status = 0) :
    ∃ leafFlags : UInt64,
      pteFlagsForPerm permMode = some leafFlags ∧
      (vmmMap2m virt phys permMode).allowUser = isUserPermModeB permMode ∧
      (vmmMap2m virt phys permMode).pml4Entry =
        (ptePresent ||| pteWritable |||
          (if isUserPermModeB permMode then pteUser else 0)) ∧
      (vmmMap2m virt phys permMode).pdptEntry =
        (ptePresent ||| pteWritable |||
          (if isUserPermModeB permMode then pteUser else 0)) ∧
      (vmmMap2m virt phys permMode).leafEntry = (leafFlags ||| ptePs2m) := by
  unfold vmmMap2m at h
  by_cases hrwx : permMode = PERM_RWX_FORBIDDEN ∨ permMode = PERM_USER_RWX_FORBIDDEN
  · simp [hrwx] at h
  · simp [hrwx] at h
    cases hflags : pteFlagsForPerm permMode with
    | none =>
      simp [hflags] at h
    | some leafFlags =>
      simp [hflags] at h
      by_cases hguard : virt % vmm2mAlign ≠ 0 ∨ phys % vmm2mAlign ≠ 0 ∨
          phys ≥ vmmPhysAddrLimit
      · simp [hguard] at h
      · simp [hguard] at h
        refine ⟨leafFlags, rfl, ?_⟩
        simp [vmmMap2m, hrwx, hflags, hguard]

/-- Both supervisor and user RWX modes are rejected with `-3` before any table write. -/
theorem vmm_map_2m_rejects_both_rwx (virt phys : Nat) :
    (vmmMap2m virt phys PERM_RWX_FORBIDDEN).status = -3 ∧
    (vmmMap2m virt phys PERM_USER_RWX_FORBIDDEN).status = -3 := by
  simp [vmmMap2m, PERM_RWX_FORBIDDEN, PERM_USER_RWX_FORBIDDEN]

/-- Any successful 2 MiB mapping has the PS bit set on its leaf entry and preserves W^X. -/
theorem vmm_map_2m_leaf_wx_with_ps (virt phys permMode : Nat)
    (h : (vmmMap2m virt phys permMode).status = 0) :
    ((vmmMap2m virt phys permMode).leafEntry &&& ptePs2m) = ptePs2m ∧
    pteSatisfiesWX (vmmMap2m virt phys permMode).leafEntry := by
  obtain ⟨leafFlags, hflags, _, _, _, hleaf⟩ := vmmMap2m_success virt phys permMode h
  rw [hleaf]
  constructor
  · exact uint64_or_ps_ps leafFlags
  · have hwx : pteSatisfiesWX leafFlags := vmm_wx_invariant permMode leafFlags hflags
    unfold pteSatisfiesWX at hwx ⊢
    rw [uint64_or_ps_writable, uint64_or_ps_nx]
    exact hwx

/-- A successful user-mode 2 MiB mapping propagates the USER bit through PML4/PDPT/leaf. -/
theorem vmm_map_2m_user_propagates_to_intermediates (virt phys permMode : Nat)
    (hmode : IsUserPermMode permMode)
    (h : (vmmMap2m virt phys permMode).status = 0) :
    ((vmmMap2m virt phys permMode).pml4Entry &&& pteUser) ≠ 0 ∧
    ((vmmMap2m virt phys permMode).pdptEntry &&& pteUser) ≠ 0 ∧
    ((vmmMap2m virt phys permMode).leafEntry &&& pteUser) ≠ 0 := by
  have huser : isUserPermModeB permMode = true := by
    rcases hmode with rfl | rfl | rfl <;> decide
  obtain ⟨leafFlags, hflags, _, hpml4, hpdpt, hleaf⟩ :=
    vmmMap2m_success virt phys permMode h
  have hleafUser : (leafFlags &&& pteUser) = pteUser :=
    vmm_user_modes_set_user permMode leafFlags hmode hflags
  rw [hpml4, hpdpt, hleaf, huser]
  refine ⟨?_, ?_, ?_⟩
  · simp [ptePresent, pteWritable, pteUser]
  · simp [ptePresent, pteWritable, pteUser]
  · rw [uint64_or_ps_user, hleafUser]
    decide

/-- Kernel-mode 2 MiB mappings keep USER clear on every intermediate table and leaf entry. -/
theorem vmm_map_2m_supervisor_keeps_user_zero (virt phys permMode : Nat)
    (hmode : IsKernelPermMode permMode)
    (h : (vmmMap2m virt phys permMode).status = 0) :
    ((vmmMap2m virt phys permMode).pml4Entry &&& pteUser) = 0 ∧
    ((vmmMap2m virt phys permMode).pdptEntry &&& pteUser) = 0 ∧
    ((vmmMap2m virt phys permMode).leafEntry &&& pteUser) = 0 := by
  have hnotuser : isUserPermModeB permMode = false := by
    rcases hmode with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨leafFlags, hflags, _, hpml4, hpdpt, hleaf⟩ :=
    vmmMap2m_success virt phys permMode h
  have hleafUser : (leafFlags &&& pteUser) = 0 :=
    vmm_kernel_modes_no_user permMode leafFlags hmode hflags
  rw [hpml4, hpdpt, hleaf, hnotuser]
  refine ⟨?_, ?_, ?_⟩
  · simp [ptePresent, pteWritable, pteUser]
  · simp [ptePresent, pteWritable, pteUser]
  · rw [uint64_or_ps_user, hleafUser]

/-! ## 2. Host-Bridge Cross-Guest Isolation (`fermix-os/kernel/src/host_bridge.fmx`) -/

def bridgeMaxGuests    : Nat := 4
def bridgeMaxChannels  : Nat := 8
def bridgeMaxPayload   : Nat := 64
def scopeNone          : Nat := 0
def scopeGuestShare    : Nat := 1
def scopeClipboard     : Nat := 2
def scopeDisplay       : Nat := 4
def scopeNetAudio      : Nat := 8
def scopeAllValid      : Nat := 15
def opHandshake        : Nat := 1
def opShareRead        : Nat := 10
def opShareWrite       : Nat := 11
def opClipboardSync    : Nat := 20
def opDisplayCommit    : Nat := 30
def opNetForward       : Nat := 40
def opAmbientHostRoot  : Nat := 99
def bridgeOk             : Int := 0
def bridgeErrCapDenied   : Int := -6
def bridgeErrNoAmbientRoot : Int := -8
def bridgeErrBadLen      : Int := -10
def bridgeErrNotReady    : Int := -11

/-- Abstract multi-guest Host-Bridge state matching the safety-relevant fields of
`HostBridgeState` in `fermix-os/kernel/src/host_bridge.fmx`. -/
structure HostBridgeState where
  guestUsed        : Nat → Bool
  guestScopeMask   : Nat → Nat
  guestHandshake   : Nat → Bool
  channelUsed      : Nat → Bool
  channelGuest     : Nat → Nat
  channelScope     : Nat → Nat

/-- Explicit per-opcode required scope bit (zero ambient authority). -/
def requiredScopeForOpcode (opcode : Nat) : Nat :=
  if opcode = opShareRead ∨ opcode = opShareWrite then
    scopeGuestShare
  else if opcode = opClipboardSync then
    scopeClipboard
  else if opcode = opDisplayCommit then
    scopeDisplay
  else if opcode = opNetForward then
    scopeNetAudio
  else
    scopeNone

/-- Authorize a Host-Bridge request only when guest, channel, ownership, and scope all line up. -/
def bridgeChannelAuthorizes (st : HostBridgeState) (guestId channelId : Nat) : Bool :=
  st.guestUsed guestId &&
  st.channelUsed channelId &&
  (st.channelGuest channelId == guestId) &&
  (st.channelScope channelId &&& st.guestScopeMask guestId) == st.channelScope channelId

/-- Frame validation result mirroring `validate_frame` (fail-closed codes). -/
def validateBridgeFrame (st : HostBridgeState) (guestId channelId opcode payloadLen : Nat) : Int :=
  if opcode = opAmbientHostRoot then
    bridgeErrNoAmbientRoot
  else if payloadLen > bridgeMaxPayload then
    bridgeErrBadLen
  else if !st.guestUsed guestId then
    bridgeErrCapDenied
  else if !st.channelUsed channelId then
    bridgeErrCapDenied
  else if st.channelGuest channelId ≠ guestId then
    bridgeErrCapDenied
  else if opcode = opHandshake then
    bridgeOk
  else if !st.guestHandshake guestId then
    bridgeErrNotReady
  else
    let req := requiredScopeForOpcode opcode
    if req = scopeNone then
      bridgeErrCapDenied
    else if (st.channelScope channelId &&& req) ≠ req ||
            (st.guestScopeMask guestId &&& req) ≠ req then
      bridgeErrCapDenied
    else
      bridgeOk

/-- `OP_AMBIENT_HOST_ROOT` is unconditionally rejected, regardless of guest/channel/scope. -/
theorem host_bridge_ambient_root_rejected
    (st : HostBridgeState) (guestId channelId payloadLen : Nat) :
    validateBridgeFrame st guestId channelId opAmbientHostRoot payloadLen =
      bridgeErrNoAmbientRoot := by
  simp [validateBridgeFrame]

/-- Cross-guest channel isolation: a channel owned by `guestA` is rejected for any distinct
`guestB`, even if `guestB` is a registered guest and the channel is active. -/
theorem host_bridge_cross_guest_channel_denied
    (st : HostBridgeState) (guestA guestB channelId opcode payloadLen : Nat)
    (hne : guestA ≠ guestB)
    (hguestB : st.guestUsed guestB = true)
    (hchan : st.channelUsed channelId = true)
    (howner : st.channelGuest channelId = guestA)
    (hnotroot : opcode ≠ opAmbientHostRoot)
    (hlen : payloadLen ≤ bridgeMaxPayload) :
    validateBridgeFrame st guestB channelId opcode payloadLen = bridgeErrCapDenied := by
  have hownerNe : st.channelGuest channelId ≠ guestB := by
    rw [howner]
    exact fun h => hne h
  have hlenNot : ¬ payloadLen > bridgeMaxPayload := by omega
  simp [validateBridgeFrame, hnotroot, hlenNot, hguestB, hchan, hownerNe]

/-- Authorized frames must belong to an active, used guest and a used channel owned by that
same guest (no cross-guest channel hijack). -/
theorem host_bridge_authorized_owner
    (st : HostBridgeState) (guestId channelId opcode payloadLen : Nat)
    (h : validateBridgeFrame st guestId channelId opcode payloadLen = bridgeOk) :
    st.guestUsed guestId = true ∧
    st.channelUsed channelId = true ∧
    st.channelGuest channelId = guestId := by
  unfold validateBridgeFrame at h
  by_cases hroot : opcode = opAmbientHostRoot
  · simp [hroot] at h
    exact absurd h (by decide)
  · simp [hroot] at h
    by_cases hlen : payloadLen > bridgeMaxPayload
    · simp [hlen] at h
      exact absurd h (by decide)
    · simp [hlen] at h
      by_cases hguest : st.guestUsed guestId = false
      · simp [hguest] at h
        exact absurd h (by decide)
      · simp [hguest] at h
        by_cases hchan : st.channelUsed channelId = false
        · simp [hchan] at h
          exact absurd h (by decide)
        · simp [hchan] at h
          by_cases howner : st.channelGuest channelId = guestId
          · simp [howner] at h
            have hg : st.guestUsed guestId = true := by
              cases hgv : st.guestUsed guestId <;> simp_all
            have hc : st.channelUsed channelId = true := by
              cases hcv : st.channelUsed channelId <;> simp_all
            exact ⟨hg, hc, howner⟩
          · simp [howner] at h
            exact absurd h (by decide)

/-- Bridge authorization implies explicit scope alignment between channel and guest. -/
theorem host_bridge_authorizes_scope_subset
    (st : HostBridgeState) (guestId channelId : Nat)
    (h : bridgeChannelAuthorizes st guestId channelId = true) :
    st.guestUsed guestId = true ∧
    st.channelUsed channelId = true ∧
    st.channelGuest channelId = guestId ∧
    (st.channelScope channelId &&& st.guestScopeMask guestId) = st.channelScope channelId := by
  unfold bridgeChannelAuthorizes at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hg, hc⟩, howner⟩, hscope⟩
  exact ⟨hg, hc, howner, hscope⟩

/-! ## 3. SPSC Lock-Free Ring Buffer (`fermix-os/kernel/src/spsc.fmx`) -/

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

/-! ## 4. PMM Physical Frame Allocator (`fermix-os/kernel/src/pmm.fmx`) -/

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
