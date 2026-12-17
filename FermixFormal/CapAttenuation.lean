/-!
# `FermixFormal.CapAttenuation` — Monotonic Capability Attenuation Lattice & PQ/Hybrid Signing Gate

Formalizes the monotonic capability attenuation lattice `C = Perm × Scope` and core
post-quantum / hybrid signing eligibility gate specified in `fermix-lang/fermix#209`:

1. **Permission bitmask lattice (`Perm`)**:
   - 64-bit permission bitmask with the 8 canonical permissions from `fermix#209`:
     `RING0_EXEC`, `BRIDGE_CTL`, `GUEST_MEM`, `IO`, `NET`, `FS`, `IPC_BOUNDED`, `COMPUTE`.
   - Meet `&&&` (`Perm.inter`) and subset order `Perm.le a b := (a &&& b) = a` form a
     bounded meet-semilattice (`Perm.empty = 0#64`, `Perm.all = ~~~0#64`).
2. **Flat 3-level scope lattice (`Scope`)**:
   - `global | guest (gid : Nat) | none` with `guest a ∩ guest b = if a = b then guest a else none`,
     `global ∩ s = s`, and `none ∩ s = none`.
   - Forms a bounded meet-semilattice with partial order `Scope.le`.
3. **Product capability lattice (`Cap := Perm × Scope`)**:
   - Componentwise `Cap.inter` and `Cap.le` inherit all bounded meet-semilattice laws.
4. **Core PQ/hybrid signing eligibility & trust ceiling (`SigAlgClass`, `TrustEvidence`, `ceiling`)**:
   - Only `coreHybrid` (`0x0003` `Ed25519 + ML-DSA-65`, `0x0005` `SM2(SM3) + ML-DSA-65`),
     `corePq` (`0x0002` `ML-DSA-65`), and `coreRootHash` (`0x0004` `SLH-DSA-SHA2-128s`,
     `0x0006` `SLH-DSA-SM3-128s`) are kernel-eligible (`isCoreKernelEligible = true`).
   - Low-privilege legacy classical interop (`legacyClassical`: `0x0101` `ECDSA-P256-Raw`,
     `0x0102` `RSA-PSS-3072`, `0x0103` `SM2-SM3-Raw` in the `0x0100–0x01FF` band for legacy HSM/TPM/UKey/enterprise),
     org/compliance extensions (`extensionNonCore`: `0x8000–0xFFFF`), and rejected/unknown/
     unsigned artifacts (`rejectedOrUnsigned`) are strictly ineligible
     (`isCoreKernelEligible = false`, stripped of `RING0_EXEC | BRIDGE_CTL`, capped at Ring 3-B).
   - Untrusted `raw(Asm)` collapses the ceiling to `(COMPUTE | IPC_BOUNDED, Scope.none)`.
5. **Machine-verified security theorems (zero `sorry`, zero custom axioms)**:
   - `attenuate_le_parent` & `attenuateChain_le_parent`: single-hop and multi-hop monotonicity.
   - `attenuateChain_untrusted_asm_collapse`: transitive `raw(Asm)` taint collapse across any hop.
   - `scope_inter_cross_guest` & `attenuate_cross_guest_*_none`: cross-guest scope orthogonality.
   - `attenuate_ring0_bridge_isolated` & corollaries: Ring 0 / Bridge strong isolation, including
     unconditional rejection of `extensionNonCore`, `rejectedOrUnsigned`, and invalid signatures
     even from a `(Perm.all, Scope.global)` parent.
-/

namespace FermixFormal.CapAttenuation

/-! ## 1. Permission Bitmask Lattice (`Perm`) -/

/-- 64-bit capability permission bitmask. -/
abbrev Perm := BitVec 64

namespace Perm

/-- Ring-0 privileged execution permission (bit 0). -/
def RING0_EXEC : Perm := BitVec.ofNat 64 (1 <<< 0)

/-- Bridge control plane permission (bit 1). -/
def BRIDGE_CTL : Perm := BitVec.ofNat 64 (1 <<< 1)

/-- Guest memory access permission (bit 2). -/
def GUEST_MEM : Perm := BitVec.ofNat 64 (1 <<< 2)

/-- General I/O permission (bit 3). -/
def IO : Perm := BitVec.ofNat 64 (1 <<< 3)

/-- Network access permission (bit 4). -/
def NET : Perm := BitVec.ofNat 64 (1 <<< 4)

/-- Filesystem access permission (bit 5). -/
def FS : Perm := BitVec.ofNat 64 (1 <<< 5)

/-- Bounded inter-process communication permission (bit 6). -/
def IPC_BOUNDED : Perm := BitVec.ofNat 64 (1 <<< 6)

/-- Pure compute permission (bit 7). -/
def COMPUTE : Perm := BitVec.ofNat 64 (1 <<< 7)

/-- Bottom permission mask (no permissions). -/
def empty : Perm := 0#64

/-- Top permission mask (all 64 bits set). -/
def all : Perm := ~~~(0#64)

/-- Union of all 8 named `#209` permission bits (`0xFF`). -/
def allNamed : Perm :=
  RING0_EXEC ||| BRIDGE_CTL ||| GUEST_MEM ||| IO ||| NET ||| FS ||| IPC_BOUNDED ||| COMPUTE

/-- Meet (bitwise intersection) of two permission masks. -/
def inter (a b : Perm) : Perm := a &&& b

/-- Subset partial order on permission masks: `a ⊆ b` iff `a &&& b = a`. -/
def le (a b : Perm) : Prop := (a &&& b) = a

/-- Decidable check whether all bits of `flag` are present in `p`. -/
def has (p flag : Perm) : Bool := (p &&& flag) == flag

/-- Decidable check whether `p` has none of the bits in `flag`. -/
def lacks (p flag : Perm) : Bool := (p &&& flag) == 0#64

theorem inter_comm (a b : Perm) : inter a b = inter b a :=
  BitVec.and_comm a b

theorem inter_assoc (a b c : Perm) : inter (inter a b) c = inter a (inter b c) :=
  BitVec.and_assoc a b c

theorem inter_idem (a : Perm) : inter a a = a :=
  BitVec.and_self

theorem le_refl (a : Perm) : le a a :=
  BitVec.and_self

theorem le_antisymm {a b : Perm} (hab : le a b) (hba : le b a) : a = b := by
  unfold le at hab hba
  rw [← hab, BitVec.and_comm, hba]

theorem le_trans {a b c : Perm} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  rw [← hab, BitVec.and_assoc, hbc]

theorem inter_le_left (a b : Perm) : le (inter a b) a := by
  unfold le inter
  rw [BitVec.and_comm a b, BitVec.and_assoc, BitVec.and_self]

theorem inter_le_right (a b : Perm) : le (inter a b) b := by
  unfold le inter
  rw [BitVec.and_assoc, BitVec.and_self]

theorem le_inter {x a b : Perm} (hxa : le x a) (hxb : le x b) : le x (inter a b) := by
  unfold le at hxa hxb ⊢
  unfold inter
  rw [← BitVec.and_assoc, hxa, hxb]

theorem le_top (a : Perm) : le a all := by
  unfold le all
  exact BitVec.and_allOnes

theorem bot_le (a : Perm) : le empty a := by
  unfold le empty
  exact BitVec.zero_and

theorem inter_top (a : Perm) : inter a all = a :=
  BitVec.and_allOnes

theorem inter_bot (a : Perm) : inter a empty = empty :=
  BitVec.and_zero

/-- Disjointness is downward-closed under `Perm.le`. -/
theorem disjoint_of_le {a b mask : Perm} (hle : le a b) (hdisj : (b &&& mask) = 0#64) :
    (a &&& mask) = 0#64 := by
  unfold le at hle
  rw [← hle, BitVec.and_assoc, hdisj, BitVec.and_zero]

end Perm

/-! ## 2. Flat 3-Level Scope Lattice (`Scope`) -/

/-- Flat 3-level capability scope lattice: `global > guest gid > none`. -/
inductive Scope where
  | global
  | guest (gid : Nat)
  | none
  deriving DecidableEq, Repr, BEq

namespace Scope

/-- Meet (intersection) on the flat 3-level scope lattice. -/
def inter : Scope → Scope → Scope
  | .global, s => s
  | s, .global => s
  | .guest a, .guest b => if a = b then .guest a else .none
  | .none, _ => .none
  | _, .none => .none

/-- Partial order on the flat 3-level scope lattice: `none ≤ guest gid ≤ global`. -/
def le : Scope → Scope → Prop
  | _, .global => True
  | .none, _ => True
  | .guest a, .guest b => a = b
  | .global, .guest _ => False
  | .global, .none => False
  | .guest _, .none => False

theorem le_iff_inter_eq (a b : Scope) : le a b ↔ inter a b = a := by
  cases a <;> cases b <;> simp [le, inter]

theorem inter_comm (a b : Scope) : inter a b = inter b a := by
  cases a <;> cases b <;> simp [inter]
  rename_i x y
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

theorem inter_global_left (s : Scope) : inter .global s = s := by
  cases s <;> rfl

theorem inter_global_right (s : Scope) : inter s .global = s := by
  cases s <;> rfl

theorem inter_none_left (s : Scope) : inter .none s = .none := by
  cases s <;> rfl

theorem inter_none_right (s : Scope) : inter s .none = .none := by
  cases s <;> rfl

theorem inter_assoc (a b c : Scope) : inter (inter a b) c = inter a (inter b c) := by
  cases a with
  | global => simp only [inter_global_left]
  | none => simp only [inter_none_left]
  | guest x =>
    cases b with
    | global => simp only [inter_global_right, inter_global_left]
    | none => simp only [inter_none_right, inter_none_left]
    | guest y =>
      cases c with
      | global => simp only [inter_global_right]
      | none => simp only [inter_none_right]
      | guest z =>
        simp only [inter]
        by_cases hxy : x = y
        · subst hxy
          by_cases hxz : x = z <;> simp [hxz]
        · by_cases hyz : y = z
          · subst hyz; simp [hxy]
          · simp [hxy, hyz]

theorem inter_idem (a : Scope) : inter a a = a := by
  cases a <;> simp [inter]

theorem le_refl (a : Scope) : le a a := by
  cases a <;> simp [le]

theorem le_antisymm {a b : Scope} (hab : le a b) (hba : le b a) : a = b := by
  cases a <;> cases b <;> simp [le] at hab hba ⊢
  exact hab

theorem le_trans {a b c : Scope} (hab : le a b) (hbc : le b c) : le a c := by
  cases a <;> cases b <;> cases c <;> simp [le] at hab hbc ⊢
  exact hab.trans hbc

theorem inter_le_left (a b : Scope) : le (inter a b) a := by
  cases a <;> cases b <;> simp [inter, le]
  rename_i x y
  by_cases h : x = y <;> simp [h]

theorem inter_le_right (a b : Scope) : le (inter a b) b := by
  rw [inter_comm]
  exact inter_le_left b a

theorem le_inter {x a b : Scope} (hxa : le x a) (hxb : le x b) : le x (inter a b) := by
  cases x with
  | none => cases inter a b <;> trivial
  | global => cases a <;> cases b <;> simp [le, inter] at hxa hxb ⊢
  | guest gx =>
    cases a <;> cases b <;> simp [le, inter] at hxa hxb ⊢
    · exact hxb
    · exact hxa
    · subst hxa; subst hxb; simp

theorem le_global (a : Scope) : le a .global := by
  cases a <;> simp [le]

theorem none_le (a : Scope) : le .none a := by
  cases a <;> simp [le]

theorem le_none_iff {a : Scope} : le a .none ↔ a = .none := by
  cases a <;> simp [le]

/-- Cross-guest orthogonality: distinct guest IDs have empty (`none`) intersection. -/
theorem inter_cross_guest {a b : Nat} (hne : a ≠ b) :
    inter (.guest a) (.guest b) = .none := by
  simp [inter, hne]

end Scope

/-! ## 3. Product Capability Lattice (`Cap := Perm × Scope`) -/

/-- Capability element in the product lattice `C = Perm × Scope`. -/
structure Cap where
  perm : Perm
  scope : Scope
  deriving DecidableEq, Repr, BEq

namespace Cap

/-- Top capability `(Perm.all, Scope.global)`. -/
def top : Cap := ⟨Perm.all, .global⟩

/-- Bottom capability `(Perm.empty, Scope.none)`. -/
def bot : Cap := ⟨Perm.empty, .none⟩

/-- Componentwise meet on `Perm × Scope`. -/
def inter (a b : Cap) : Cap :=
  ⟨Perm.inter a.perm b.perm, Scope.inter a.scope b.scope⟩

/-- Componentwise partial order on `Perm × Scope`. -/
def le (a b : Cap) : Prop :=
  Perm.le a.perm b.perm ∧ Scope.le a.scope b.scope

theorem inter_comm (a b : Cap) : inter a b = inter b a := by
  cases a; cases b
  simp only [inter, Perm.inter_comm, Scope.inter_comm]

theorem inter_assoc (a b c : Cap) : inter (inter a b) c = inter a (inter b c) := by
  cases a; cases b; cases c
  simp only [inter, Perm.inter_assoc, Scope.inter_assoc]

theorem inter_idem (a : Cap) : inter a a = a := by
  cases a
  simp only [inter, Perm.inter_idem, Scope.inter_idem]

theorem le_refl (a : Cap) : le a a :=
  ⟨Perm.le_refl a.perm, Scope.le_refl a.scope⟩

theorem le_antisymm {a b : Cap} (hab : le a b) (hba : le b a) : a = b := by
  cases a; cases b
  congr
  · exact Perm.le_antisymm hab.1 hba.1
  · exact Scope.le_antisymm hab.2 hba.2

theorem le_trans {a b c : Cap} (hab : le a b) (hbc : le b c) : le a c :=
  ⟨Perm.le_trans hab.1 hbc.1, Scope.le_trans hab.2 hbc.2⟩

theorem inter_le_left (a b : Cap) : le (inter a b) a :=
  ⟨Perm.inter_le_left a.perm b.perm, Scope.inter_le_left a.scope b.scope⟩

theorem inter_le_right (a b : Cap) : le (inter a b) b :=
  ⟨Perm.inter_le_right a.perm b.perm, Scope.inter_le_right a.scope b.scope⟩

theorem le_inter {x a b : Cap} (hxa : le x a) (hxb : le x b) : le x (inter a b) :=
  ⟨Perm.le_inter hxa.1 hxb.1, Scope.le_inter hxa.2 hxb.2⟩

theorem le_top (a : Cap) : le a top :=
  ⟨Perm.le_top a.perm, Scope.le_global a.scope⟩

theorem bot_le (a : Cap) : le bot a :=
  ⟨Perm.bot_le a.perm, Scope.none_le a.scope⟩

end Cap

/-! ## 4. Locked PQ/Hybrid Signing Policy & Trust Ceiling (`fermix#209`) -/

/-- Cryptographic signature algorithm classification under the locked `#209` policy. -/
inductive SigAlgClass where
  /-- `0x0003` (`Ed25519 + ML-DSA-65`) / `0x0005` (`SM2(SM3) + ML-DSA-65`) (core kernel-eligible). -/
  | coreHybrid
  /-- `0x0002`: Pure PQ `ML-DSA-65` (core kernel-eligible). -/
  | corePq
  /-- `0x0004` (`SLH-DSA-SHA2-128s`) / `0x0006` (`SLH-DSA-SM3-128s`) (core kernel-eligible). -/
  | coreRootHash
  /-- `0x0101` (`ECDSA-P256-Raw`) / `0x0102` (`RSA-PSS-3072`) / `0x0103` (`SM2-SM3-Raw`) in the `0x0100–0x01FF` band:
  plain classical low-privilege interop tier for legacy HSM/TPM/enterprise infrastructure
  (never kernel/bridge eligible; strictly stripped of `RING0_EXEC | BRIDGE_CTL`, capped at Ring 3-B). -/
  | legacyClassical
  /-- `0x8000–0xFFFF`: Organization/compliance extension plugin (never kernel-eligible). -/
  | extensionNonCore
  /-- Rejected/deprecated algorithms, unknown algorithm IDs, or unsigned artifacts. -/
  | rejectedOrUnsigned
  deriving DecidableEq, Repr, BEq

/-- Core PQ/hybrid kernel signing eligibility predicate: strictly `true` only for
`coreHybrid`, `corePq`, and `coreRootHash` (strictly `false` for `legacyClassical`,
`extensionNonCore`, and `rejectedOrUnsigned`). -/
def SigAlgClass.isCoreKernelEligible : SigAlgClass → Bool
  | .coreHybrid => true
  | .corePq => true
  | .coreRootHash => true
  | .legacyClassical => false
  | .extensionNonCore => false
  | .rejectedOrUnsigned => false

/-- Evidence attached to a capability-attenuation hop (no relaxed/bypass mode). -/
structure TrustEvidence where
  sigAlg : SigAlgClass
  sigValid : Bool
  hasUntrustedAsm : Bool
  declaredCaps : Cap
  deriving DecidableEq, Repr, BEq

/-- A hop is core-signed iff its signature verified and uses a kernel-eligible PQ/hybrid algorithm. -/
def TrustEvidence.isCoreSigned (ev : TrustEvidence) : Bool :=
  ev.sigValid && ev.sigAlg.isCoreKernelEligible

/-- Capability ceiling enforced on any module/hop containing untrusted `raw(Asm)`. -/
def untrustedAsmCeiling : Cap :=
  ⟨Perm.COMPUTE ||| Perm.IPC_BOUNDED, .none⟩

/-- Privileged kernel and bridge permission bits gated by core PQ/hybrid signing. -/
def privilegedKernelMask : Perm :=
  Perm.RING0_EXEC ||| Perm.BRIDGE_CTL

/-- Trust-evidence capability ceiling:
- Untrusted `raw(Asm)` collapses to `(COMPUTE | IPC_BOUNDED, Scope.none)`.
- Valid core PQ/hybrid signature grants up to `ev.declaredCaps`.
- Otherwise, `RING0_EXEC` and `BRIDGE_CTL` are unconditionally stripped. -/
def ceiling (ev : TrustEvidence) : Cap :=
  if ev.hasUntrustedAsm then
    untrustedAsmCeiling
  else if ev.isCoreSigned then
    ev.declaredCaps
  else
    ⟨ev.declaredCaps.perm &&& ~~~privilegedKernelMask, ev.declaredCaps.scope⟩

/-- Single-hop capability attenuation operator: `p ∩ ceiling(ev) ∩ r`. -/
def attenuate (p : Cap) (ev : TrustEvidence) (r : Cap) : Cap :=
  Cap.inter (Cap.inter p (ceiling ev)) r

/-- Multi-hop capability attenuation chain along `(evidence, request)` hops. -/
def attenuateChain (p : Cap) : List (TrustEvidence × Cap) → Cap
  | [] => p
  | (ev, r) :: rest => attenuateChain (attenuate p ev r) rest

/-! ## 5. Machine-Verified Security Theorems -/

/-! ### 5.1 Monotonicity -/

/-- **Theorem 1a (Single-Hop Monotonicity)**: `attenuate p ev r ≤ p`. -/
theorem attenuate_le_parent (p : Cap) (ev : TrustEvidence) (r : Cap) :
    Cap.le (attenuate p ev r) p := by
  unfold attenuate
  exact Cap.le_trans (Cap.inter_le_left _ _) (Cap.inter_le_left _ _)

/-- Single-hop attenuation never exceeds the trust ceiling. -/
theorem attenuate_le_ceiling (p : Cap) (ev : TrustEvidence) (r : Cap) :
    Cap.le (attenuate p ev r) (ceiling ev) := by
  unfold attenuate
  exact Cap.le_trans (Cap.inter_le_left _ _) (Cap.inter_le_right _ _)

/-- Single-hop attenuation never exceeds the requested capability. -/
theorem attenuate_le_request (p : Cap) (ev : TrustEvidence) (r : Cap) :
    Cap.le (attenuate p ev r) r := by
  unfold attenuate
  exact Cap.inter_le_right _ _

/-- **Theorem 1b (Multi-Hop Monotonicity)**: arbitrarily deep attenuation chains are monotonic. -/
theorem attenuateChain_le_parent (p : Cap) (hops : List (TrustEvidence × Cap)) :
    Cap.le (attenuateChain p hops) p := by
  induction hops generalizing p with
  | nil => exact Cap.le_refl p
  | cons hd rest ih =>
    rcases hd with ⟨ev, r⟩
    exact Cap.le_trans (ih (attenuate p ev r)) (attenuate_le_parent p ev r)

/-! ### 5.2 Transitive `raw(Asm)` Taint Collapse -/

/-- A single hop with untrusted `raw(Asm)` collapses the result below `untrustedAsmCeiling`. -/
theorem attenuate_untrusted_asm_le (p : Cap) (ev : TrustEvidence) (r : Cap)
    (hasm : ev.hasUntrustedAsm = true) :
    Cap.le (attenuate p ev r) untrustedAsmCeiling := by
  have hceil : ceiling ev = untrustedAsmCeiling := by
    simp [ceiling, hasm]
  rw [← hceil]
  exact attenuate_le_ceiling p ev r

/-- **Theorem 2 (Transitive `raw(Asm)` Taint Collapse)**:
If any hop in `hops` has `hasUntrustedAsm = true`, the entire chain collapses to at most
`(COMPUTE ||| IPC_BOUNDED, Scope.none)`, so no downstream hop can ever regain privileged
permissions or any `guest`/`global` scope. -/
theorem attenuateChain_untrusted_asm_collapse (p : Cap) (hops : List (TrustEvidence × Cap))
    (htaint : ∃ h ∈ hops, h.1.hasUntrustedAsm = true) :
    Cap.le (attenuateChain p hops) untrustedAsmCeiling := by
  induction hops generalizing p with
  | nil =>
    rcases htaint with ⟨_, hmem, _⟩
    cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨ev, r⟩
    rcases htaint with ⟨h, hmem, hasm⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact Cap.le_trans (attenuateChain_le_parent (attenuate p ev r) rest)
        (attenuate_untrusted_asm_le p ev r hasm)
    · exact ih (attenuate p ev r) ⟨h, hrest, hasm⟩

/-- Corollary: Under untrusted `raw(Asm)` taint anywhere in the chain, scope is strictly `none`
and all 6 non-compute/non-IPC permissions (`RING0_EXEC`, `BRIDGE_CTL`, `GUEST_MEM`, `IO`,
`NET`, `FS`) are cleared to `0#64`. -/
theorem attenuateChain_untrusted_asm_strips_all_privileged
    (p : Cap) (hops : List (TrustEvidence × Cap))
    (htaint : ∃ h ∈ hops, h.1.hasUntrustedAsm = true) :
    let out := attenuateChain p hops
    out.scope = .none ∧
    (out.perm &&& Perm.RING0_EXEC) = 0#64 ∧
    (out.perm &&& Perm.BRIDGE_CTL) = 0#64 ∧
    (out.perm &&& Perm.GUEST_MEM) = 0#64 ∧
    (out.perm &&& Perm.IO) = 0#64 ∧
    (out.perm &&& Perm.NET) = 0#64 ∧
    (out.perm &&& Perm.FS) = 0#64 := by
  have hle := attenuateChain_untrusted_asm_collapse p hops htaint
  refine ⟨Scope.le_none_iff.mp hle.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Perm.disjoint_of_le hle.1 (by decide)
  · exact Perm.disjoint_of_le hle.1 (by decide)
  · exact Perm.disjoint_of_le hle.1 (by decide)
  · exact Perm.disjoint_of_le hle.1 (by decide)
  · exact Perm.disjoint_of_le hle.1 (by decide)
  · exact Perm.disjoint_of_le hle.1 (by decide)

/-! ### 5.3 Cross-Guest Orthogonality -/

/-- **Theorem 3a (Cross-Guest Scope Orthogonality)**:
Distinct guest scopes intersect to `Scope.none`. -/
theorem scope_inter_cross_guest {a b : Nat} (hne : a ≠ b) :
    Scope.inter (.guest a) (.guest b) = .none :=
  Scope.inter_cross_guest hne

/-- **Theorem 3b (Cross-Guest Request Attenuation)**:
Attenuating a `guest a`-scoped parent with a `guest b`-scoped request (`a ≠ b`) yields `none`. -/
theorem attenuate_cross_guest_request_none (p : Cap) (ev : TrustEvidence) (r : Cap)
    {a b : Nat} (hp : p.scope = .guest a) (hr : r.scope = .guest b) (hne : a ≠ b) :
    (attenuate p ev r).scope = .none := by
  unfold attenuate Cap.inter
  simp only [hp, hr]
  rw [Scope.inter_comm (.guest a) (ceiling ev).scope, Scope.inter_assoc,
      Scope.inter_cross_guest hne, Scope.inter_none_right]

/-- **Theorem 3c (Cross-Guest Ceiling Attenuation)**:
Attenuating a `guest a`-scoped parent through a `guest b`-scoped ceiling (`a ≠ b`) yields `none`. -/
theorem attenuate_cross_guest_ceiling_none (p : Cap) (ev : TrustEvidence) (r : Cap)
    {a b : Nat} (hp : p.scope = .guest a) (hc : (ceiling ev).scope = .guest b) (hne : a ≠ b) :
    (attenuate p ev r).scope = .none := by
  unfold attenuate Cap.inter
  simp only [hp, hc, Scope.inter_cross_guest hne, Scope.inter_none_left]

/-- Once scope is `Scope.none`, no subsequent hops can ever restore a non-`none` scope. -/
theorem attenuateChain_none_scope_absorbs (p : Cap) (hops : List (TrustEvidence × Cap))
    (hp : p.scope = .none) :
    (attenuateChain p hops).scope = .none := by
  have hs := (attenuateChain_le_parent p hops).2
  rw [hp] at hs
  exact Scope.le_none_iff.mp hs

/-! ### 5.4 Ring 0 / Bridge Strong Isolation & Non-Core Crypto Rejection -/

private theorem stripped_mask_disjoint_ring0 (m : Perm) :
    ((m &&& ~~~privilegedKernelMask) &&& Perm.RING0_EXEC) = 0#64 := by
  rw [BitVec.and_assoc]
  have h : (~~~privilegedKernelMask &&& Perm.RING0_EXEC) = 0#64 := by decide
  rw [h, BitVec.and_zero]

private theorem stripped_mask_disjoint_bridge (m : Perm) :
    ((m &&& ~~~privilegedKernelMask) &&& Perm.BRIDGE_CTL) = 0#64 := by
  rw [BitVec.and_assoc]
  have h : (~~~privilegedKernelMask &&& Perm.BRIDGE_CTL) = 0#64 := by decide
  rw [h, BitVec.and_zero]

/-- Whenever evidence is not core-signed or carries untrusted `raw(Asm)`, the ceiling
has neither `RING0_EXEC` nor `BRIDGE_CTL`. -/
theorem ceiling_strips_ring0_bridge (ev : TrustEvidence)
    (h : (!ev.isCoreSigned || ev.hasUntrustedAsm) = true) :
    ((ceiling ev).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((ceiling ev).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  unfold ceiling
  by_cases hasm : ev.hasUntrustedAsm = true
  · simp only [hasm, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  · have hasmF : ev.hasUntrustedAsm = false := Bool.eq_false_iff.mpr hasm
    simp only [hasmF, Bool.or_false, Bool.not_eq_true'] at h
    simp only [hasmF, Bool.false_eq_true, ↓reduceIte, h]
    exact ⟨stripped_mask_disjoint_ring0 ev.declaredCaps.perm,
           stripped_mask_disjoint_bridge ev.declaredCaps.perm⟩

/-- **Theorem 4 (Ring 0 / Bridge Strong Isolation)**:
For any parent capability `p` (including `(Perm.all, Scope.global)`) and any request `r`,
if `!ev.isCoreSigned || ev.hasUntrustedAsm`, then both `RING0_EXEC` and `BRIDGE_CTL` bits
in `(attenuate p ev r).perm` are strictly `0#64` (and their bit positions 0 and 1 are `false`). -/
theorem attenuate_ring0_bridge_isolated (p : Cap) (ev : TrustEvidence) (r : Cap)
    (h : (!ev.isCoreSigned || ev.hasUntrustedAsm) = true) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  have hceil := ceiling_strips_ring0_bridge ev h
  have hle := (attenuate_le_ceiling p ev r).1
  exact ⟨Perm.disjoint_of_le hle hceil.1, Perm.disjoint_of_le hle hceil.2⟩

/-- Bit-level form of Ring 0 / Bridge isolation: `getLsbD 0 = false` and `getLsbD 1 = false`. -/
theorem attenuate_ring0_bridge_bits_false (p : Cap) (ev : TrustEvidence) (r : Cap)
    (h : (!ev.isCoreSigned || ev.hasUntrustedAsm) = true) :
    (attenuate p ev r).perm.getLsbD 0 = false ∧
    (attenuate p ev r).perm.getLsbD 1 = false := by
  have ⟨hr0, hbr⟩ := attenuate_ring0_bridge_isolated p ev r h
  constructor
  · have h0 := congrArg (fun bv : BitVec 64 => bv.getLsbD 0) hr0
    simpa [Perm.RING0_EXEC] using h0
  · have h1 := congrArg (fun bv : BitVec 64 => bv.getLsbD 1) hbr
    simpa [Perm.BRIDGE_CTL] using h1

/-- Corollary 4a: Low-privilege legacy classical interop tier (`0x0101` `ECDSA-P256-Raw`,
`0x0102` `RSA-PSS-3072`, `0x0103` `SM2-SM3-Raw`, `legacyClassical`) can never obtain `RING0_EXEC` or
`BRIDGE_CTL`, even with `sigValid = true` and `p = Cap.top` (capped at Ring 3-B). -/
theorem attenuate_legacy_classical_no_ring0_bridge
    (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .legacyClassical) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  apply attenuate_ring0_bridge_isolated p ev r
  simp [TrustEvidence.isCoreSigned, halg, SigAlgClass.isCoreKernelEligible]

/-- Corollary 4b: Organization/compliance extension plugins (`0x8000–0xFFFF`, `extensionNonCore`)
can never obtain `RING0_EXEC` or `BRIDGE_CTL`, even with `sigValid = true` and `p = Cap.top`. -/
theorem attenuate_extension_non_core_no_ring0_bridge
    (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .extensionNonCore) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  apply attenuate_ring0_bridge_isolated p ev r
  simp [TrustEvidence.isCoreSigned, halg, SigAlgClass.isCoreKernelEligible]

/-- Corollary 4b: Rejected classical (P-256 / standalone Ed25519 / RSA / SM2), unknown, or
unsigned artifacts (`rejectedOrUnsigned`) can never obtain `RING0_EXEC` or `BRIDGE_CTL`. -/
theorem attenuate_rejected_or_unsigned_no_ring0_bridge
    (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .rejectedOrUnsigned) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  apply attenuate_ring0_bridge_isolated p ev r
  simp [TrustEvidence.isCoreSigned, halg, SigAlgClass.isCoreKernelEligible]

/-- Corollary 4c: An invalid signature (`sigValid = false`) can never obtain `RING0_EXEC`
or `BRIDGE_CTL`, even when claiming a core PQ/hybrid algorithm. -/
theorem attenuate_invalid_sig_no_ring0_bridge
    (p : Cap) (ev : TrustEvidence) (r : Cap)
    (hinv : ev.sigValid = false) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  apply attenuate_ring0_bridge_isolated p ev r
  simp [TrustEvidence.isCoreSigned, hinv]

/-- Corollary 4d: Explicit specialization to the maximal root parent `(Perm.all, Scope.global)`. -/
theorem attenuate_top_untrusted_no_ring0_bridge
    (ev : TrustEvidence) (r : Cap)
    (h : (!ev.isCoreSigned || ev.hasUntrustedAsm) = true) :
    ((attenuate Cap.top ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate Cap.top ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 :=
  attenuate_ring0_bridge_isolated Cap.top ev r h

/-! ## 6. Concrete Kernel-Verified Witnesses -/

/-- Positive witness: a valid `coreHybrid` (`Ed25519 + ML-DSA-65`) signed kernel module
retains `RING0_EXEC` and `BRIDGE_CTL` under `Cap.top`. -/
theorem coreHybrid_kernel_eligible_witness :
    let ev : TrustEvidence :=
      { sigAlg := .coreHybrid
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := ⟨Perm.RING0_EXEC ||| Perm.BRIDGE_CTL ||| Perm.COMPUTE, .global⟩ }
    let out := attenuate Cap.top ev Cap.top
    Perm.has out.perm Perm.RING0_EXEC = true ∧
    Perm.has out.perm Perm.BRIDGE_CTL = true ∧
    out.scope = .global := by
  decide

/-- Negative witness: a valid `legacyClassical` (`0x0101` `ECDSA-P256-Raw` / `0x0102` `RSA-PSS-3072` / `0x0103` `SM2-SM3-Raw`)
artifact cannot retain `RING0_EXEC` or `BRIDGE_CTL` even from `Cap.top` (capped at Ring 3-B). -/
theorem legacyClassical_rejected_for_ring0_witness :
    let ev : TrustEvidence :=
      { sigAlg := .legacyClassical
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top }
    let out := attenuate Cap.top ev Cap.top
    Perm.lacks out.perm Perm.RING0_EXEC = true ∧
    Perm.lacks out.perm Perm.BRIDGE_CTL = true ∧
    Perm.has out.perm Perm.COMPUTE = true := by
  decide

/-- Negative witness: a valid `extensionNonCore` (`0x8000–0xFFFF`) org plugin cannot retain
`RING0_EXEC` or `BRIDGE_CTL` even when requesting `Cap.top` from a `Cap.top` parent. -/
theorem extensionNonCore_rejected_for_ring0_witness :
    let ev : TrustEvidence :=
      { sigAlg := .extensionNonCore
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top }
    let out := attenuate Cap.top ev Cap.top
    Perm.lacks out.perm Perm.RING0_EXEC = true ∧
    Perm.lacks out.perm Perm.BRIDGE_CTL = true ∧
    Perm.has out.perm Perm.COMPUTE = true := by
  decide

/-- Negative witness: multi-hop chain tainted by `raw(Asm)` in hop 1 cannot recover
`RING0_EXEC`, `GUEST_MEM`, or `Scope.global` in hop 2 even with a valid `corePq` signature. -/
theorem multihop_raw_asm_taint_witness :
    let evTainted : TrustEvidence :=
      { sigAlg := .coreHybrid
      , sigValid := true
      , hasUntrustedAsm := true
      , declaredCaps := Cap.top }
    let evClean : TrustEvidence :=
      { sigAlg := .corePq
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top }
    let out := attenuateChain Cap.top [(evTainted, Cap.top), (evClean, Cap.top)]
    out = untrustedAsmCeiling := by
  decide

/-- Negative witness: cross-guest attenuation between Guest 1 and Guest 2 collapses scope to `none`. -/
theorem cross_guest_isolation_witness :
    let p : Cap := ⟨Perm.GUEST_MEM ||| Perm.COMPUTE, .guest 1⟩
    let ev : TrustEvidence :=
      { sigAlg := .coreRootHash
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := ⟨Perm.GUEST_MEM ||| Perm.COMPUTE, .global⟩ }
    let r : Cap := ⟨Perm.GUEST_MEM ||| Perm.COMPUTE, .guest 2⟩
    (attenuate p ev r).scope = .none := by
  decide

end FermixFormal.CapAttenuation
