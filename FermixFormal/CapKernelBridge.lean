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

end FermixFormal.CapKernelBridge
