import FermixFormal.Types
import FermixFormal.CapAttenuation

/-!
# `FermixFormal.CapKernelBridge` — Implementation-Level Formal Bridge (`fmx-lean-v2`)

Direct 1-to-1 executable Lean 4 extraction of the freestanding pure-Fermix
`bridge/cap_kernel.fmx` (`fermix-os#11` pure-capability `CapTable` kernel)
together with four machine-checked security theorems proven directly on the
extracted implementation:

1. `cap_attenuate_monotonic`: monotonic rights attenuation across all `UInt32` masks.
2. `cap_verify_mul_overflow_safe`: checked slot index multiplication never wraps around.
3. `cap_verify_ok_sound`: returning `CapError.Ok` guarantees live object generation
   (`obj_gens[obj_id] = handle_gen`, O(1) generational revocation) and bitwise rights subset.
4. `cap_derive_no_escalation`: returning `CapError.Ok` from `cap_validate_derive`
   guarantees parent validity and strictly monotonic child rights (zero privilege escalation).

Mechanically synced with `bridge/cap_kernel.fmx` via `bridge/fmx_to_lean.py --check`
and differentially cross-checked across 20,000 adversarial vectors against the
GCC-compiled freestanding C99 binary (`bridge/verify_bridge.py`).
-/

namespace FermixFormal.CapKernelBridge

-- BEGIN EXTRACTED (bridge/fmx_to_lean.py --sync)

def checkedMulU32 (a b : UInt32) : Option UInt32 :=
  let p : Nat := a.toNat * b.toNat
  if p < UInt32.size then some (UInt32.ofNat p) else none

def checkedAddU32 (a b : UInt32) : Option UInt32 :=
  let s : Nat := a.toNat + b.toNat
  if s < UInt32.size then some (UInt32.ofNat s) else none

inductive CapError where
  | Ok
  | InvalidHandle
  | RightsEscalation
  | PermissionDenied
  | Revoked
  | SlotOutOfBounds
  | Overflow
  deriving DecidableEq, Repr, BEq

instance : Inhabited CapError := ⟨CapError.Ok⟩

def CapError.toNat : CapError → Nat
  | .Ok => 0
  | .InvalidHandle => 1
  | .RightsEscalation => 2
  | .PermissionDenied => 3
  | .Revoked => 4
  | .SlotOutOfBounds => 5
  | .Overflow => 6

structure CapCheckResult where
  err : CapError
  obj_id : UInt32
  effective_rights : UInt32
  deriving DecidableEq, Repr, BEq

instance : Inhabited CapCheckResult := ⟨{ err := default, obj_id := default, effective_rights := default }⟩

def cap_attenuate (parent_rights : UInt32) (requested_rights : UInt32) : UInt32 :=
  parent_rights &&& requested_rights

def cap_is_monotonic_subset (child_rights : UInt32) (parent_rights : UInt32) : UInt32 :=
  if (child_rights &&& parent_rights) == child_rights then
    1
  else
    0

def cap_table_verify (slots : Array UInt32) (obj_gens : Array UInt32) (slot_idx : UInt32) (handle_gen : UInt32) (required_rights : UInt32) : CapCheckResult :=
  let res : CapCheckResult := default
  match checkedMulU32 (slot_idx) (4) with
  | none =>
      let res := { res with err := CapError.Overflow }
      res
  | some base =>
      match checkedAddU32 (base) (4) with
      | none =>
          let res := { res with err := CapError.Overflow }
          res
      | some end_idx =>
          let total_words : UInt32 := (UInt32.ofNat slots.size)
          if end_idx > total_words then
            let res := { res with err := CapError.SlotOutOfBounds }
            res
          else
            let active : UInt32 := (slots.getD (base).toNat 0)
            if active == 0 then
              let res := { res with err := CapError.InvalidHandle }
              res
            else
              let obj_id : UInt32 := (slots.getD (base + 1).toNat 0)
              let rights_mask : UInt32 := (slots.getD (base + 2).toNat 0)
              let slot_gen : UInt32 := (slots.getD (base + 3).toNat 0)
              if slot_gen != handle_gen then
                let res := { res with err := CapError.Revoked }
                res
              else
                let obj_count : UInt32 := (UInt32.ofNat obj_gens.size)
                if obj_id >= obj_count then
                  let res := { res with err := CapError.InvalidHandle }
                  res
                else
                  let current_obj_gen : UInt32 := (obj_gens.getD (obj_id).toNat 0)
                  if current_obj_gen != handle_gen then
                    let res := { res with err := CapError.Revoked }
                    res
                  else
                    if (required_rights &&& rights_mask) != required_rights then
                      let res := { res with err := CapError.PermissionDenied }
                      let res := { res with obj_id := obj_id }
                      let res := { res with effective_rights := rights_mask }
                      res
                    else
                      let res := { res with err := CapError.Ok }
                      let res := { res with obj_id := obj_id }
                      let res := { res with effective_rights := rights_mask }
                      res

def cap_validate_derive (slots : Array UInt32) (obj_gens : Array UInt32) (parent_slot : UInt32) (parent_gen : UInt32) (requested_rights : UInt32) : CapCheckResult :=
  let parent_res : CapCheckResult := (cap_table_verify slots obj_gens parent_slot parent_gen 0)
  match parent_res.err with
  | CapError.Ok =>
      let out : CapCheckResult := default
      if (cap_is_monotonic_subset requested_rights parent_res.effective_rights) == 0 then
        let out := { out with err := CapError.RightsEscalation }
        let out := { out with obj_id := parent_res.obj_id }
        let out := { out with effective_rights := parent_res.effective_rights }
        out
      else
        let out := { out with err := CapError.Ok }
        let out := { out with obj_id := parent_res.obj_id }
        let out := { out with effective_rights := requested_rights }
        out
  | CapError.InvalidHandle =>
      parent_res
  | CapError.RightsEscalation =>
      parent_res
  | CapError.PermissionDenied =>
      parent_res
  | CapError.Revoked =>
      parent_res
  | CapError.SlotOutOfBounds =>
      parent_res
  | CapError.Overflow =>
      parent_res

-- END EXTRACTED (bridge/fmx_to_lean.py --sync)

/-- Theorem 1: Monotonic attenuation holds for all `2^64` pairs of `UInt32` rights masks. -/
theorem cap_attenuate_monotonic (parent_rights req_rights : UInt32) :
    (cap_attenuate parent_rights req_rights &&& parent_rights) =
      cap_attenuate parent_rights req_rights := by
  unfold cap_attenuate
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_and]
  rw [BitVec.and_comm parent_rights.toBitVec req_rights.toBitVec]
  rw [BitVec.and_assoc]
  rw [BitVec.and_self]

/-- Theorem 2: Overflowing slot index multiplication always returns `CapError.Overflow`. -/
theorem cap_verify_mul_overflow_safe
    (slots obj_gens : Array UInt32)
    (slot_idx handle_gen req : UInt32)
    (h_ovf : slot_idx.toNat * 4 ≥ UInt32.size) :
    (cap_table_verify slots obj_gens slot_idx handle_gen req).err = CapError.Overflow := by
  unfold cap_table_verify checkedMulU32
  have hnot : ¬ (slot_idx.toNat * 4 < UInt32.size) := by omega
  simp [hnot]

/-- Theorem 3: Returning `CapError.Ok` guarantees live object generation (O(1) revocation)
and bitwise permission subset. -/
theorem cap_verify_ok_sound
    (slots obj_gens : Array UInt32)
    (slot_idx handle_gen req : UInt32)
    (h_ok : (cap_table_verify slots obj_gens slot_idx handle_gen req).err = CapError.Ok) :
    let r := cap_table_verify slots obj_gens slot_idx handle_gen req
    obj_gens.getD r.obj_id.toNat 0 = handle_gen ∧
    (req &&& r.effective_rights) = req := by
  unfold cap_table_verify at h_ok ⊢
  cases hmul : checkedMulU32 slot_idx 4 with
  | none => simp [hmul] at h_ok
  | some base =>
    simp only [hmul] at h_ok ⊢
    cases hadd : checkedAddU32 base 4 with
    | none => simp [hadd] at h_ok
    | some end_idx =>
      simp only [hadd] at h_ok ⊢
      split at h_ok
      · simp at h_ok
      · split at h_ok
        · simp at h_ok
        · split at h_ok
          · simp at h_ok
          · split at h_ok
            · simp at h_ok
            · split at h_ok
              · simp at h_ok
              · split at h_ok
                · simp at h_ok
                · rename_i h1 h2 h3 h4 h5 h6
                  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
                  constructor
                  · simpa [bne_iff_ne, ne_eq, Decidable.not_not] using h5
                  · simpa [bne_iff_ne, ne_eq, Decidable.not_not] using h6

/-- Theorem 4: Capability derivation returning `CapError.Ok` can never escalate rights
beyond the parent's effective rights mask. -/
theorem cap_derive_no_escalation
    (slots obj_gens : Array UInt32)
    (parent_slot parent_gen req_rights : UInt32)
    (h_ok : (cap_validate_derive slots obj_gens parent_slot parent_gen req_rights).err = CapError.Ok) :
    let parent_res := cap_table_verify slots obj_gens parent_slot parent_gen 0
    parent_res.err = CapError.Ok ∧
    (req_rights &&& parent_res.effective_rights) = req_rights := by
  unfold cap_validate_derive at h_ok
  cases herr : (cap_table_verify slots obj_gens parent_slot parent_gen 0).err with
  | Ok =>
    simp [herr] at h_ok
    split at h_ok
    · simp at h_ok
    · rename_i hsub
      constructor
      · exact herr
      · unfold cap_is_monotonic_subset at hsub
        split at hsub
        · rename_i heq
          simpa [beq_iff_eq] using heq
        · simp at hsub
  | InvalidHandle => simp [herr] at h_ok
  | RightsEscalation => simp [herr] at h_ok
  | PermissionDenied => simp [herr] at h_ok
  | Revoked => simp [herr] at h_ok
  | SlotOutOfBounds => simp [herr] at h_ok
  | Overflow => simp [herr] at h_ok

/-! ## Compile-Time 4-Effect ↔ Runtime 8-Bit Kernel Rights Mask Bridge

Maps the four compile-time Fermix effects (`FermixFormal.Cap`: `ffi`, `mem`, `asm`, `spawn`)
to an exact, pairwise-disjoint partition of the 8 canonical kernel permission bits defined in
`FermixFormal.CapAttenuation.Perm` (`fermix#209`):

- `Cap.asm`   ↦ `RING0_EXEC | BRIDGE_CTL` (bits `0..1`, `0x03`)
- `Cap.mem`   ↦ `GUEST_MEM`               (bit  `2`,    `0x04`)
- `Cap.ffi`   ↦ `IO | NET | FS`           (bits `3..5`, `0x38`)
- `Cap.spawn` ↦ `IPC_BOUNDED | COMPUTE`   (bits `6..7`, `0xC0`)

The union equals `CapAttenuation.Perm.allNamed` (`0xFF`). Holding only `[.ffi]`, `[.mem]`,
`[.spawn]`, or any `CapSet` lacking `.asm` NEVER grants `RING0_EXEC` or `BRIDGE_CTL`.
Runtime PQ/hybrid signing and untrusted-`raw(Asm)` ceilings from `CapAttenuation` compose
cleanly on top so even `.asm` cannot retain `RING0_EXEC | BRIDGE_CTL` without valid core signing.
-/

/-- Ring-0 privileged execution permission bit (matches `CapAttenuation.Perm.RING0_EXEC`, bit 0). -/
def kRightRing0Exec : UInt32 := (1 : UInt32) <<< 0

/-- Bridge control plane permission bit (matches `CapAttenuation.Perm.BRIDGE_CTL`, bit 1). -/
def kRightBridgeCtl : UInt32 := (1 : UInt32) <<< 1

/-- Guest memory access permission bit (matches `CapAttenuation.Perm.GUEST_MEM`, bit 2). -/
def kRightGuestMem : UInt32 := (1 : UInt32) <<< 2

/-- General I/O permission bit (matches `CapAttenuation.Perm.IO`, bit 3). -/
def kRightIo : UInt32 := (1 : UInt32) <<< 3

/-- Network access permission bit (matches `CapAttenuation.Perm.NET`, bit 4). -/
def kRightNet : UInt32 := (1 : UInt32) <<< 4

/-- Filesystem access permission bit (matches `CapAttenuation.Perm.FS`, bit 5). -/
def kRightFs : UInt32 := (1 : UInt32) <<< 5

/-- Bounded IPC permission bit (matches `CapAttenuation.Perm.IPC_BOUNDED`, bit 6). -/
def kRightIpcBounded : UInt32 := (1 : UInt32) <<< 6

/-- Pure compute permission bit (matches `CapAttenuation.Perm.COMPUTE`, bit 7). -/
def kRightCompute : UInt32 := (1 : UInt32) <<< 7

/-- Union of all 8 named kernel rights bits (`0xFF`, matching `CapAttenuation.Perm.allNamed`). -/
def kRightAllNamed : UInt32 :=
  kRightRing0Exec ||| kRightBridgeCtl ||| kRightGuestMem ||| kRightIo |||
  kRightNet ||| kRightFs ||| kRightIpcBounded ||| kRightCompute

/-- Privileged kernel / bridge bit pair (`RING0_EXEC | BRIDGE_CTL`, `0x03`). -/
def kRightPrivilegedMask : UInt32 :=
  kRightRing0Exec ||| kRightBridgeCtl

/-- Complete list of all 4 compile-time Fermix effects. -/
def allEffects : FermixFormal.CapSet := [.ffi, .mem, .asm, .spawn]

/-- Explicit mapping from a compile-time `FermixFormal.Cap` effect to its 8-bit `UInt32`
kernel rights mask (pairwise-disjoint exact partition of `kRightAllNamed`). -/
def effectToKernelMask : FermixFormal.Cap → UInt32
  | .asm   => kRightRing0Exec ||| kRightBridgeCtl
  | .mem   => kRightGuestMem
  | .ffi   => kRightIo ||| kRightNet ||| kRightFs
  | .spawn => kRightIpcBounded ||| kRightCompute

/-- Fold a compile-time `CapSet` into its combined 8-bit `UInt32` kernel rights mask. -/
def capSetToKernelMask (cs : FermixFormal.CapSet) : UInt32 :=
  cs.foldr (fun c acc => effectToKernelMask c ||| acc) 0

/-- Embed a `UInt32` kernel rights mask into `CapAttenuation.Perm` (`BitVec 64`). -/
def kernelMaskToPerm (m : UInt32) : CapAttenuation.Perm :=
  BitVec.ofNat 64 m.toNat

/-- Map a compile-time `CapSet` directly to `CapAttenuation.Perm`. -/
def capSetToPerm (cs : FermixFormal.CapSet) : CapAttenuation.Perm :=
  kernelMaskToPerm (capSetToKernelMask cs)

/-- Every compile-time effect maps to a nonzero kernel rights mask (exhaustiveness). -/
theorem effectToKernelMask_exhaustive (c : FermixFormal.Cap) :
    effectToKernelMask c ≠ 0 := by
  cases c <;> decide

/-- Exact bit-for-bit alignment between `kRightAllNamed` and `CapAttenuation.Perm.allNamed`. -/
theorem kRightAllNamed_eq_perm_allNamed :
    kernelMaskToPerm kRightAllNamed = CapAttenuation.Perm.allNamed := by
  decide

/-- Exact bit-for-bit alignment between `kRightPrivilegedMask` and
`CapAttenuation.privilegedKernelMask`. -/
theorem kRightPrivilegedMask_eq_perm :
    kernelMaskToPerm kRightPrivilegedMask = CapAttenuation.privilegedKernelMask := by
  decide

/-- Every single effect's mask stays strictly within the 8 named kernel bits (`0xFF`). -/
theorem effectToKernelMask_within_named (c : FermixFormal.Cap) :
    (effectToKernelMask c &&& kRightAllNamed) = effectToKernelMask c := by
  cases c <;> decide

/-- Distinct compile-time effects map to pairwise-disjoint bit ranges in the 8-bit mask. -/
theorem effectToKernelMask_pairwise_disjoint (c1 c2 : FermixFormal.Cap) (hne : c1 ≠ c2) :
    (effectToKernelMask c1 &&& effectToKernelMask c2) = 0 := by
  cases c1 <;> cases c2 <;> first | exact absurd rfl hne | decide

/-- The union of all 4 compile-time effects covers all 8 canonical kernel bits (`0xFF`). -/
theorem capSetToKernelMask_all_eq_allNamed :
    capSetToKernelMask allEffects = kRightAllNamed := by
  decide

/-- Any `CapSet` mask stays strictly within the 8 named bits (`0xFF`). -/
theorem capSetToKernelMask_within_named (cs : FermixFormal.CapSet) :
    (capSetToKernelMask cs &&& kRightAllNamed) = capSetToKernelMask cs := by
  induction cs with
  | nil => decide
  | cons c rest ih =>
    simp only [capSetToKernelMask, List.foldr_cons] at ih ⊢
    apply UInt32.eq_of_toBitVec_eq
    have hc : ((effectToKernelMask c).toBitVec &&& kRightAllNamed.toBitVec) =
        (effectToKernelMask c).toBitVec :=
      congrArg UInt32.toBitVec (effectToKernelMask_within_named c)
    have hr : ((List.foldr (fun c acc => effectToKernelMask c ||| acc) 0 rest).toBitVec &&&
        kRightAllNamed.toBitVec) =
        (List.foldr (fun c acc => effectToKernelMask c ||| acc) 0 rest).toBitVec :=
      congrArg UInt32.toBitVec ih
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at hc hr ⊢
    rw [BitVec.and_comm, BitVec.and_or_distrib_left, BitVec.and_comm kRightAllNamed.toBitVec,
      BitVec.and_comm kRightAllNamed.toBitVec, hc, hr]

private theorem effect_subset_capSetMask (c : FermixFormal.Cap) (cs : FermixFormal.CapSet)
    (hmem : c ∈ cs) :
    (effectToKernelMask c &&& capSetToKernelMask cs) = effectToKernelMask c := by
  induction cs with
  | nil => cases hmem
  | cons d rest ih =>
    simp only [List.mem_cons] at hmem
    simp only [capSetToKernelMask, List.foldr_cons] at ih ⊢
    apply UInt32.eq_of_toBitVec_eq
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_left]
    rcases hmem with rfl | hrest
    · rw [BitVec.and_self]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_or, BitVec.getLsbD_and]
      grind
    · have hr : ((effectToKernelMask c).toBitVec &&&
          (List.foldr (fun c acc => effectToKernelMask c ||| acc) 0 rest).toBitVec) =
          (effectToKernelMask c).toBitVec :=
        congrArg UInt32.toBitVec (ih hrest)
      rw [hr]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_or, BitVec.getLsbD_and]
      grind

private theorem cap_contains_imp_mem (cs : FermixFormal.CapSet) (c : FermixFormal.Cap)
    (h : cs.contains c = true) : c ∈ cs := by
  induction cs with
  | nil => simp at h
  | cons d rest ih =>
    simp only [List.contains_cons, Bool.or_eq_true] at h
    rcases h with heq | hrest
    · have : c = d := by
        cases c <;> cases d <;> first | rfl | exact absurd heq (by decide)
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem d (ih hrest)

/-- **Monotonicity (bitwise form)**: Compile-time capability subset implies bitwise subset
of mapped 8-bit kernel rights masks. -/
theorem capSetToKernelMask_mono_bitwise (a b : FermixFormal.CapSet)
    (hsub : FermixFormal.CapSet.subset a b = true) :
    (capSetToKernelMask a &&& capSetToKernelMask b) = capSetToKernelMask a := by
  induction a with
  | nil =>
    apply UInt32.eq_of_toBitVec_eq
    simp only [capSetToKernelMask, List.foldr_nil, UInt32.toBitVec_and,
      show UInt32.toBitVec 0 = 0#32 from rfl, BitVec.zero_and]
  | cons c rest ih =>
    simp only [FermixFormal.CapSet.subset, List.all_cons, Bool.and_eq_true] at hsub
    have hrest : (capSetToKernelMask rest &&& capSetToKernelMask b) = capSetToKernelMask rest :=
      ih hsub.2
    have hmem : c ∈ b := cap_contains_imp_mem b c hsub.1
    have hc := effect_subset_capSetMask c b hmem
    simp only [capSetToKernelMask, List.foldr_cons] at hrest hc ⊢
    apply UInt32.eq_of_toBitVec_eq
    have hc_bv := congrArg UInt32.toBitVec hc
    have hr_bv := congrArg UInt32.toBitVec hrest
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at hc_bv hr_bv ⊢
    rw [BitVec.and_comm, BitVec.and_or_distrib_left,
      BitVec.and_comm (List.foldr (fun c acc => effectToKernelMask c ||| acc) 0 b).toBitVec,
      BitVec.and_comm (List.foldr (fun c acc => effectToKernelMask c ||| acc) 0 b).toBitVec,
      hc_bv, hr_bv]

/-- **Monotonicity (kernel bridge form)**: Connects `CapSet.subset` directly to
`cap_is_monotonic_subset` from the extracted `cap_kernel.fmx` implementation. -/
theorem capSetToKernelMask_mono (a b : FermixFormal.CapSet)
    (hsub : FermixFormal.CapSet.subset a b = true) :
    cap_is_monotonic_subset (capSetToKernelMask a) (capSetToKernelMask b) = 1 := by
  unfold cap_is_monotonic_subset
  rw [capSetToKernelMask_mono_bitwise a b hsub]
  simp

/-- Attenuating a parent `CapSet` mask to any subset `a ⊆ b` preserves `a`'s exact mask. -/
theorem cap_attenuate_effect_subset (a b : FermixFormal.CapSet)
    (hsub : FermixFormal.CapSet.subset a b = true) :
    cap_attenuate (capSetToKernelMask b) (capSetToKernelMask a) = capSetToKernelMask a := by
  unfold cap_attenuate
  apply UInt32.eq_of_toBitVec_eq
  have hm := congrArg UInt32.toBitVec (capSetToKernelMask_mono_bitwise a b hsub)
  simp only [UInt32.toBitVec_and] at hm ⊢
  rw [BitVec.and_comm, hm]

/-- **Zero implicit privilege escalation for `[.ffi]`** (e.g. `main` with `using(IO)` alone):
`[.ffi]` NEVER grants `RING0_EXEC`, `BRIDGE_CTL`, or `GUEST_MEM`. -/
theorem ffi_only_no_privileged_bits :
    (capSetToKernelMask [.ffi] &&& (kRightPrivilegedMask ||| kRightGuestMem)) = 0 := by
  decide

/-- **Zero implicit privilege escalation for `[.mem]`**:
`[.mem]` alone NEVER grants `RING0_EXEC` or `BRIDGE_CTL`. -/
theorem mem_only_no_ring0_or_bridge :
    (capSetToKernelMask [.mem] &&& kRightPrivilegedMask) = 0 := by
  decide

/-- **Zero implicit privilege escalation for `[.spawn]`**:
`[.spawn]` alone NEVER grants `RING0_EXEC`, `BRIDGE_CTL`, `GUEST_MEM`, `IO`, `NET`, or `FS`. -/
theorem spawn_only_no_privileged_or_io_bits :
    (capSetToKernelMask [.spawn] &&&
      (kRightPrivilegedMask ||| kRightGuestMem ||| kRightIo ||| kRightNet ||| kRightFs)) = 0 := by
  decide

/-- General theorem: ANY compile-time `CapSet` without `.asm` leaves both `RING0_EXEC`
and `BRIDGE_CTL` strictly zero. -/
theorem non_asm_no_ring0_or_bridge (cs : FermixFormal.CapSet)
    (hno : FermixFormal.Cap.asm ∉ cs) :
    (capSetToKernelMask cs &&& kRightPrivilegedMask) = 0 := by
  induction cs with
  | nil => decide
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at hno
    have hr := ih hno.2
    have hc : (effectToKernelMask c &&& kRightPrivilegedMask) = 0 := by
      cases c with
      | asm => exact absurd rfl hno.1
      | mem => decide
      | ffi => decide
      | spawn => decide
    simp only [capSetToKernelMask, List.foldr_cons] at hr ⊢
    apply UInt32.eq_of_toBitVec_eq
    have hc_bv := congrArg UInt32.toBitVec hc
    have hr_bv := congrArg UInt32.toBitVec hr
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at hc_bv hr_bv ⊢
    rw [BitVec.and_comm, BitVec.and_or_distrib_left,
      BitVec.and_comm kRightPrivilegedMask.toBitVec,
      BitVec.and_comm kRightPrivilegedMask.toBitVec, hc_bv, hr_bv,
      show UInt32.toBitVec 0 = 0#32 from rfl, BitVec.or_zero]

/-- Attenuation over `[.ffi]` alone can never produce `RING0_EXEC` or `BRIDGE_CTL` for any
requested `UInt32` mask. -/
theorem cap_attenuate_ffi_blocks_ring0_bridge (req : UInt32) :
    (cap_attenuate (capSetToKernelMask [.ffi]) req &&& kRightPrivilegedMask) = 0 := by
  unfold cap_attenuate
  apply UInt32.eq_of_toBitVec_eq
  have hmono := congrArg UInt32.toBitVec (cap_attenuate_monotonic (capSetToKernelMask [.ffi]) req)
  have hffi : ((capSetToKernelMask [.ffi]).toBitVec &&& kRightPrivilegedMask.toBitVec) = 0#32 := by
    decide
  simp only [cap_attenuate, UInt32.toBitVec_and] at hmono ⊢
  rw [← hmono, BitVec.and_assoc, hffi, BitVec.and_zero]
  rfl

/-- Deriving a child handle from a parent slot whose effective rights are bounded by a
non-`.asm` `CapSet` can never grant `RING0_EXEC` or `BRIDGE_CTL`. -/
theorem cap_derive_from_non_asm_blocks_ring0_bridge
    (slots obj_gens : Array UInt32)
    (parent_slot parent_gen req_rights : UInt32)
    (cs : FermixFormal.CapSet)
    (hno : FermixFormal.Cap.asm ∉ cs)
    (hbound : ((cap_table_verify slots obj_gens parent_slot parent_gen 0).effective_rights &&&
      capSetToKernelMask cs) =
      (cap_table_verify slots obj_gens parent_slot parent_gen 0).effective_rights)
    (h_ok : (cap_validate_derive slots obj_gens parent_slot parent_gen req_rights).err = CapError.Ok) :
    (req_rights &&& kRightPrivilegedMask) = 0 := by
  have ⟨_, hsub⟩ := cap_derive_no_escalation slots obj_gens parent_slot parent_gen req_rights h_ok
  have hno_bv := congrArg UInt32.toBitVec (non_asm_no_ring0_or_bridge cs hno)
  have hb_bv := congrArg UInt32.toBitVec hbound
  have hs_bv := congrArg UInt32.toBitVec hsub
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_and] at hno_bv hb_bv hs_bv ⊢
  rw [← hs_bv, BitVec.and_assoc, ← hb_bv, BitVec.and_assoc, hno_bv,
    show UInt32.toBitVec 0 = 0#32 from rfl, BitVec.and_zero, BitVec.and_zero]

/-- End-to-end bridge connecting compile-time `CapSet` with `CapAttenuation.attenuate`:
even for `allEffects` (including `.asm`), invalid, non-core-signed, or untrusted-`raw(Asm)`
evidence leaves `RING0_EXEC` and `BRIDGE_CTL` strictly `0#64`. -/
theorem capSet_attenuate_untrusted_blocks_ring0_bridge
    (cs : FermixFormal.CapSet) (ev : CapAttenuation.TrustEvidence) (r : CapAttenuation.Cap)
    (h : (!ev.isCoreSigned || ev.hasUntrustedAsm) = true) :
    let out := CapAttenuation.attenuate ⟨capSetToPerm cs, .global⟩ ev r
    (out.perm &&& CapAttenuation.Perm.RING0_EXEC) = 0#64 ∧
    (out.perm &&& CapAttenuation.Perm.BRIDGE_CTL) = 0#64 :=
  CapAttenuation.attenuate_ring0_bridge_isolated ⟨capSetToPerm cs, .global⟩ ev r h

end FermixFormal.CapKernelBridge
