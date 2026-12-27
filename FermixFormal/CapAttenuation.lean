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
   - Only `coreHybrid` (`0x0003` `Ed25519 + ML-DSA-65`, `0x0005` `SM2(SM3) + ML-DSA-65`,
     `0x0008` `ECDSA-P384 + ML-DSA-87`, `0x0009` `Ed448 + ML-DSA-87`),
     `corePq` (`0x0002` `ML-DSA-65`, `0x0007` `ML-DSA-87`), and `coreRootHash`
     (`0x0004` `SLH-DSA-SHA2-128s`, `0x0006` `SLH-DSA-SM3-128s`) are kernel-eligible
     (`isCoreKernelEligible = true`).
   - Low-privilege legacy classical interop (`legacyClassical`: `0x0101` `ECDSA-P256-Raw`
     [deprecated / default-disabled unless explicitly opted in],
     `0x0102` `RSA-PSS-3072`, `0x0103` `SM2-SM3-Raw` in the `0x0100–0x01FF` band for legacy
     HSM/TPM/enterprise/UKet infrastructure),
     org/compliance extensions (`extensionNonCore`: `0x8000–0xFFFF` org/private slots), and
     rejected/unknown/unsigned artifacts (`rejectedOrUnsigned`) are strictly ineligible
     (`isCoreKernelEligible = false`, stripped of `RING0_EXEC | BRIDGE_CTL`, capped at Ring 3).
   - Fail-closed admission: whenever `!ev.sigValid`, `ev.sigAlg = .rejectedOrUnsigned`, or
     the `(alg_id, hash_id)` binding is incompatible / the declared `hashAlg` disagrees with
     `hash_id`, `ceiling ev = Cap.bot` (`⟨Perm.empty, Scope.none⟩`). All ceiling outputs mask
     out the reserved unnamed permission bits `8..63` (`Perm.reservedMask`).
   - Untrusted `raw(Asm)` collapses the ceiling to `(COMPUTE | IPC_BOUNDED, Scope.none)`.
   - Numeric `UInt16 → SigAlgClass` (`classifySigAlg`), `UInt8 → HashAlg`
     (`classifyHashAlg`), and `algHashCompatible : UInt16 → UInt8 → Bool` classifiers map
     every reserved/unassigned ID or cross-family `(alg_id, hash_id)` pair fail-closed.
5. **Machine-verified security theorems (zero `sorry`, zero custom axioms)**:
   - `attenuate_le_parent` & `attenuateChain_le_parent`: single-hop and multi-hop monotonicity.
   - `attenuateChain_untrusted_asm_collapse`: transitive `raw(Asm)` taint collapse across any hop.
   - `scope_inter_cross_guest` & `attenuate_cross_guest_*_none`: cross-guest scope orthogonality.
   - `ceiling_fail_closed_bot`, `attenuate_invalid_sig_eq_bot`,
     `attenuate_rejected_or_unsigned_eq_bot`: fail-closed rejection to `Cap.bot`.
   - `ceiling_perm_reserved_clear` & `attenuate_perm_reserved_clear`: reserved bits `8..63`
     are unconditionally cleared from ceiling and attenuation outputs.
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

/-- Reserved unnamed upper permission bits `8..63` (`~~~0xFF`). -/
def reservedMask : Perm := ~~~allNamed

/-- Masking to the 8 named permission bits clears every reserved bit `8..63`. -/
theorem and_allNamed_reservedMask (m : Perm) :
    ((m &&& allNamed) &&& reservedMask) = 0#64 := by
  rw [BitVec.and_assoc]
  have h : (allNamed &&& reservedMask) = 0#64 := by decide
  rw [h, BitVec.and_zero]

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
  /-- `0x0003` (`Ed25519 + ML-DSA-65`) / `0x0005` (`SM2(SM3) + ML-DSA-65`) /
  `0x0008` (`ECDSA-P384 + ML-DSA-87`) / `0x0009` (`Ed448 + ML-DSA-87`) (core kernel-eligible). -/
  | coreHybrid
  /-- `0x0002` (`ML-DSA-65`) / `0x0007` (`ML-DSA-87`): Pure PQ (core kernel-eligible). -/
  | corePq
  /-- `0x0004` (`SLH-DSA-SHA2-128s`) / `0x0006` (`SLH-DSA-SM3-128s`) (core kernel-eligible). -/
  | coreRootHash
  /-- `0x0101` (`ECDSA-P256-Raw`, deprecated/default-disabled) / `0x0102` (`RSA-PSS-3072`) / `0x0103` (`SM2-SM3-Raw`)
  in the `0x0100–0x01FF` band: plain classical low-privilege interop tier for legacy
  HSM/TPM/enterprise/UKet infrastructure (never kernel/bridge eligible; strictly stripped of
  `RING0_EXEC | BRIDGE_CTL`, capped at Ring 3). -/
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

/-- Inline digest algorithm classification under ABI `1.0.0-beta.2` (`hash_id : u8`). -/
inductive HashAlg where
  /-- `0x01`: `SHA-256` (international default). -/
  | sha256
  /-- `0x02`: `SM3` (GB/T 32905 / ISO/IEC 10118-3). -/
  | sm3
  /-- Unknown, unassigned, or policy-disallowed hash IDs fail closed. -/
  | rejectedOrUnsigned
  deriving DecidableEq, Repr, BEq

/-- Whether a hash algorithm ID is accepted by the core inline digest registry. -/
def HashAlg.isAccepted : HashAlg → Bool
  | .sha256 => true
  | .sm3 => true
  | .rejectedOrUnsigned => false

/-- Numeric `hash_id : u8` classifier; reserved/unassigned IDs fail closed. -/
def classifyHashAlg (id : UInt8) : HashAlg :=
  if id.toNat = 0x01 then .sha256
  else if id.toNat = 0x02 then .sm3
  else .rejectedOrUnsigned

/-- Numeric `alg_id : u16` classifier for the ABI `1.0.0-beta.2` (`FMX1`) inline signing
registry; reserved, unassigned, or excluded IDs fail closed to `.rejectedOrUnsigned`. -/
def classifySigAlg (id : UInt16) : SigAlgClass :=
  if id.toNat = 0x0002 then .corePq
  else if id.toNat = 0x0003 then .coreHybrid
  else if id.toNat = 0x0004 then .coreRootHash
  else if id.toNat = 0x0005 then .coreHybrid
  else if id.toNat = 0x0006 then .coreRootHash
  else if id.toNat = 0x0007 then .corePq
  else if id.toNat = 0x0008 then .coreHybrid
  else if id.toNat = 0x0009 then .coreHybrid
  else if id.toNat = 0x0101 then .legacyClassical
  else if id.toNat = 0x0102 then .legacyClassical
  else if id.toNat = 0x0103 then .legacyClassical
  else if 0x8000 ≤ id.toNat then .extensionNonCore
  else .rejectedOrUnsigned

/-- Allowed `(alg_id, hash_id)` bindings mirroring `ALLOWED_HASH_IDS` in the `#209` ABI
registry: SM3-only families reject SHA-256 transcripts and SHA-256-only families reject SM3,
preventing cross-hash downgrade. Every unknown algorithm/hash pair fails closed. -/
def algHashCompatible (algId : UInt16) (hashId : UInt8) : Bool :=
  if algId.toNat = 0x0002 then
    hashId.toNat = 0x01 || hashId.toNat = 0x02
  else if algId.toNat = 0x0003 then
    hashId.toNat = 0x01 || hashId.toNat = 0x02
  else if algId.toNat = 0x0004 then
    hashId.toNat = 0x01
  else if algId.toNat = 0x0005 then
    hashId.toNat = 0x02
  else if algId.toNat = 0x0006 then
    hashId.toNat = 0x02
  else if algId.toNat = 0x0007 then
    hashId.toNat = 0x01 || hashId.toNat = 0x02
  else if algId.toNat = 0x0008 then
    hashId.toNat = 0x01
  else if algId.toNat = 0x0009 then
    hashId.toNat = 0x01
  else if algId.toNat = 0x0101 then
    hashId.toNat = 0x01
  else if algId.toNat = 0x0102 then
    hashId.toNat = 0x01
  else if algId.toNat = 0x0103 then
    hashId.toNat = 0x02
  else
    false

/-- Evidence attached to a capability-attenuation hop (no relaxed/bypass mode). -/
structure TrustEvidence where
  sigAlg : SigAlgClass
  sigValid : Bool
  hasUntrustedAsm : Bool
  declaredCaps : Cap
  /-- Raw `alg_id : u16` from the inline signing envelope. -/
  algId : UInt16 := 0x0003
  /-- Raw `hash_id : u8` from the inline signing envelope. -/
  hashId : UInt8 := 0x01
  /-- Classified inline digest algorithm; must agree with `hashId`. -/
  hashAlg : HashAlg := .sha256
  deriving DecidableEq, Repr, BEq

/-- Fail-closed `(sigAlg, alg_id, hash_id, hashAlg)` binding check: the classified `hashAlg` must be
accepted, must match `hash_id`, `sigAlg` must match `classifySigAlg ev.algId` (preventing
algorithm-confusion privilege escalation), and `(alg_id, hash_id)` must be an allowed registry pair. -/
def TrustEvidence.algHashBound (ev : TrustEvidence) : Bool :=
  ev.hashAlg.isAccepted &&
  decide (ev.hashAlg = classifyHashAlg ev.hashId) &&
  decide (ev.sigAlg = classifySigAlg ev.algId) &&
  algHashCompatible ev.algId ev.hashId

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
- Invalid signatures (`!ev.sigValid`) and `rejectedOrUnsigned` artifacts fail closed to `Cap.bot`.
- Untrusted `raw(Asm)` collapses to `(COMPUTE | IPC_BOUNDED, Scope.none)`.
- Valid core PQ/hybrid signature grants up to `ev.declaredCaps`, masked to named bits `0..7`.
- Otherwise, `RING0_EXEC` and `BRIDGE_CTL` are unconditionally stripped.
- Every returned permission mask clears reserved upper bits `8..63` (`Perm.reservedMask`). -/
def ceiling (ev : TrustEvidence) : Cap :=
  if !ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound then
    Cap.bot
  else if ev.hasUntrustedAsm then
    untrustedAsmCeiling
  else if ev.isCoreSigned then
    ⟨ev.declaredCaps.perm &&& Perm.allNamed, ev.declaredCaps.scope⟩
  else
    ⟨(ev.declaredCaps.perm &&& ~~~privilegedKernelMask) &&& Perm.allNamed,
      ev.declaredCaps.scope⟩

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
  have hceil : Cap.le (ceiling ev) untrustedAsmCeiling := by
    unfold ceiling
    by_cases hfail : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = true
    · simp only [hfail, ↓reduceIte]
      exact Cap.bot_le untrustedAsmCeiling
    · have hfailF : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = false :=
        Bool.eq_false_iff.mpr hfail
      simp only [hfailF, Bool.false_eq_true, ↓reduceIte, hasm]
      exact Cap.le_refl untrustedAsmCeiling
  exact Cap.le_trans (attenuate_le_ceiling p ev r) hceil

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

/-! ### 5.4 Fail-Closed Ceiling, Reserved-Bit Masking & Numeric Band Classification -/

/-- Fail-closed ceiling: invalid signatures and `rejectedOrUnsigned` artifacts return
`Cap.bot` (`⟨Perm.empty, Scope.none⟩`) regardless of `hasUntrustedAsm` or declared caps. -/
theorem ceiling_fail_closed_bot (ev : TrustEvidence)
    (h : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = true) :
    ceiling ev = Cap.bot := by
  unfold ceiling
  simp [h]

/-- Invalid signature (`sigValid = false`) forces `ceiling ev = Cap.bot`. -/
theorem ceiling_invalid_sig_bot (ev : TrustEvidence) (hinv : ev.sigValid = false) :
    ceiling ev = Cap.bot := by
  apply ceiling_fail_closed_bot
  simp [hinv]

/-- `rejectedOrUnsigned` algorithm class forces `ceiling ev = Cap.bot`. -/
theorem ceiling_rejected_or_unsigned_bot (ev : TrustEvidence)
    (halg : ev.sigAlg = .rejectedOrUnsigned) :
    ceiling ev = Cap.bot := by
  apply ceiling_fail_closed_bot
  simp [halg]

/-- Every ceiling output clears the reserved unnamed permission bits `8..63`. -/
theorem ceiling_perm_reserved_clear (ev : TrustEvidence) :
    ((ceiling ev).perm &&& Perm.reservedMask) = 0#64 := by
  unfold ceiling
  by_cases hfail : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = true
  · simp only [hfail, ↓reduceIte]
    decide
  · have hfailF : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = false :=
      Bool.eq_false_iff.mpr hfail
    by_cases hasm : ev.hasUntrustedAsm = true
    · simp only [hfailF, Bool.false_eq_true, ↓reduceIte, hasm]
      decide
    · have hasmF : ev.hasUntrustedAsm = false := Bool.eq_false_iff.mpr hasm
      by_cases hcore : ev.isCoreSigned = true
      · simp only [hfailF, Bool.false_eq_true, ↓reduceIte, hasmF, hcore]
        exact Perm.and_allNamed_reservedMask ev.declaredCaps.perm
      · have hcoreF : ev.isCoreSigned = false := Bool.eq_false_iff.mpr hcore
        simp only [hfailF, Bool.false_eq_true, ↓reduceIte, hasmF, hcoreF]
        exact Perm.and_allNamed_reservedMask
          (ev.declaredCaps.perm &&& ~~~privilegedKernelMask)

/-- Every attenuation output clears reserved unnamed permission bits `8..63`. -/
theorem attenuate_perm_reserved_clear (p : Cap) (ev : TrustEvidence) (r : Cap) :
    ((attenuate p ev r).perm &&& Perm.reservedMask) = 0#64 :=
  Perm.disjoint_of_le (attenuate_le_ceiling p ev r).1 (ceiling_perm_reserved_clear ev)

/-- Fail-closed attenuation: invalid/unsigned evidence collapses any attenuation to `Cap.bot`. -/
theorem attenuate_fail_closed_eq_bot (p : Cap) (ev : TrustEvidence) (r : Cap)
    (h : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = true) :
    attenuate p ev r = Cap.bot := by
  have hle_bot : Cap.le (attenuate p ev r) Cap.bot := by
    rw [← ceiling_fail_closed_bot ev h]
    exact attenuate_le_ceiling p ev r
  exact Cap.le_antisymm hle_bot (Cap.bot_le _)

/-- Attenuation with an invalid signature always yields `Cap.bot`. -/
theorem attenuate_invalid_sig_eq_bot (p : Cap) (ev : TrustEvidence) (r : Cap)
    (hinv : ev.sigValid = false) :
    attenuate p ev r = Cap.bot :=
  attenuate_fail_closed_eq_bot p ev r (by simp [hinv])

/-- Attenuation with a `rejectedOrUnsigned` algorithm always yields `Cap.bot`. -/
theorem attenuate_rejected_or_unsigned_eq_bot (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .rejectedOrUnsigned) :
    attenuate p ev r = Cap.bot :=
  attenuate_fail_closed_eq_bot p ev r (by simp [halg])

/-- `hash_id = 0x01` classifies as SHA-256. -/
theorem classifyHashAlg_01 : classifyHashAlg 0x01 = .sha256 := by decide

/-- `hash_id = 0x02` classifies as SM3. -/
theorem classifyHashAlg_02 : classifyHashAlg 0x02 = .sm3 := by decide

/-- Any unassigned `hash_id` fails closed to `.rejectedOrUnsigned`. -/
theorem classifyHashAlg_unassigned_fail_closed (id : UInt8)
    (h1 : id.toNat ≠ 0x01) (h2 : id.toNat ≠ 0x02) :
    classifyHashAlg id = .rejectedOrUnsigned := by
  simp [classifyHashAlg, h1, h2]

/-- Reserved/out-of-band `hash_id` values fail closed. -/
theorem classifyHashAlg_reserved_fail_closed (id : UInt8)
    (h : id.toNat < 0x01 ∨ 0x02 < id.toNat) :
    classifyHashAlg id = .rejectedOrUnsigned := by
  have h1 : id.toNat ≠ 0x01 := by rcases h with h | h <;> omega
  have h2 : id.toNat ≠ 0x02 := by rcases h with h | h <;> omega
  exact classifyHashAlg_unassigned_fail_closed id h1 h2

/-- `(0x0005, 0x01)` — SM2(SM3)+ML-DSA-65 with SHA-256 — is rejected fail-closed. -/
theorem algHashCompatible_0005_01 : algHashCompatible 0x0005 0x01 = false := by decide

/-- `(0x0004, 0x02)` — SLH-DSA-SHA2-128s with SM3 — is rejected fail-closed. -/
theorem algHashCompatible_0004_02 : algHashCompatible 0x0004 0x02 = false := by decide

/-- Positive bindings: `(0x0005, 0x02)` and `(0x0004, 0x01)` are permitted. -/
theorem algHashCompatible_0005_02 : algHashCompatible 0x0005 0x02 = true := by decide
theorem algHashCompatible_0004_01 : algHashCompatible 0x0004 0x01 = true := by decide

/-- Level-5 PQ & Hybrid (`0x0007–0x0009`) hash compatibility bindings (`fermix#252`). -/
theorem algHashCompatible_0007_01 : algHashCompatible 0x0007 0x01 = true := by decide
theorem algHashCompatible_0007_02 : algHashCompatible 0x0007 0x02 = true := by decide
theorem algHashCompatible_0008_01 : algHashCompatible 0x0008 0x01 = true := by decide
theorem algHashCompatible_0008_02 : algHashCompatible 0x0008 0x02 = false := by decide
theorem algHashCompatible_0009_01 : algHashCompatible 0x0009 0x01 = true := by decide
theorem algHashCompatible_0009_02 : algHashCompatible 0x0009 0x02 = false := by decide

/-- Unassigned algorithm IDs never admit any hash pairing. -/
theorem algHashCompatible_unassigned_fail_closed (algId : UInt16) (hashId : UInt8)
    (h : algId.toNat ≠ 0x0002 ∧ algId.toNat ≠ 0x0003 ∧ algId.toNat ≠ 0x0004 ∧
         algId.toNat ≠ 0x0005 ∧ algId.toNat ≠ 0x0006 ∧ algId.toNat ≠ 0x0007 ∧
         algId.toNat ≠ 0x0008 ∧ algId.toNat ≠ 0x0009 ∧ algId.toNat ≠ 0x0101 ∧
         algId.toNat ≠ 0x0102 ∧ algId.toNat ≠ 0x0103) :
    algHashCompatible algId hashId = false := by
  rcases h with ⟨h2, h3, h4, h5, h6, h7, h8, h9, h101, h102, h103⟩
  simp [algHashCompatible, h2, h3, h4, h5, h6, h7, h8, h9, h101, h102, h103]

/-- An incompatible `(alg_id, hash_id)` pair makes the evidence binding check fail closed. -/
theorem TrustEvidence.algHashBound_false_of_incompatible (ev : TrustEvidence)
    (h : algHashCompatible ev.algId ev.hashId = false) :
    ev.algHashBound = false := by
  simp [TrustEvidence.algHashBound, h]

/-- Incompatible `(alg_id, hash_id)` evidence collapses the ceiling to `Cap.bot`. -/
theorem ceiling_incompatible_alg_hash_bot (ev : TrustEvidence)
    (h : algHashCompatible ev.algId ev.hashId = false) :
    ceiling ev = Cap.bot := by
  apply ceiling_fail_closed_bot
  have hb : ev.algHashBound = false :=
    TrustEvidence.algHashBound_false_of_incompatible ev h
  simp [hb]

/-- Incompatible `(alg_id, hash_id)` evidence collapses attenuation to `Cap.bot`. -/
theorem attenuate_incompatible_alg_hash_eq_bot (p : Cap) (ev : TrustEvidence) (r : Cap)
    (h : algHashCompatible ev.algId ev.hashId = false) :
    attenuate p ev r = Cap.bot := by
  apply attenuate_fail_closed_eq_bot
  have hb : ev.algHashBound = false :=
    TrustEvidence.algHashBound_false_of_incompatible ev h
  simp [hb]

/-- Evidence whose declared `hashAlg` disagrees with `hash_id` fails closed. -/
theorem ceiling_hash_alg_mismatch_bot (ev : TrustEvidence)
    (h : classifyHashAlg ev.hashId ≠ ev.hashAlg) :
    ceiling ev = Cap.bot := by
  apply ceiling_fail_closed_bot
  have hb : ev.algHashBound = false := by
    have hdec : decide (ev.hashAlg = classifyHashAlg ev.hashId) = false :=
      decide_eq_false_iff_not.mpr (fun heq => h heq.symm)
    simp [TrustEvidence.algHashBound, hdec]
  simp [hb]

/-- Evidence whose declared `sigAlg` disagrees with `classifySigAlg ev.algId` fails closed
to `Cap.bot`, preventing algorithm-confusion privilege escalation. -/
theorem ceiling_sig_alg_mismatch_bot (ev : TrustEvidence)
    (h : classifySigAlg ev.algId ≠ ev.sigAlg) :
    ceiling ev = Cap.bot := by
  apply ceiling_fail_closed_bot
  have hb : ev.algHashBound = false := by
    have hdec : decide (ev.sigAlg = classifySigAlg ev.algId) = false :=
      decide_eq_false_iff_not.mpr (fun heq => h heq.symm)
    simp [TrustEvidence.algHashBound, hdec]
  simp [hb]

/-- Attenuation with mismatched `(sigAlg, algId)` always collapses to `Cap.bot` and can never
gain `RING0_EXEC` or `BRIDGE_CTL`. -/
theorem attenuate_sig_alg_mismatch_eq_bot (p : Cap) (ev : TrustEvidence) (r : Cap)
    (h : classifySigAlg ev.algId ≠ ev.sigAlg) :
    attenuate p ev r = Cap.bot ∧
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  have hbot : attenuate p ev r = Cap.bot := by
    apply attenuate_fail_closed_eq_bot
    have hb : ev.algHashBound = false := by
      have hdec : decide (ev.sigAlg = classifySigAlg ev.algId) = false :=
        decide_eq_false_iff_not.mpr (fun heq => h heq.symm)
      simp [TrustEvidence.algHashBound, hdec]
    simp [hb]
  rw [hbot]
  exact ⟨rfl, by decide, by decide⟩

/-- A rejected hash ID is never accepted by the core registry. -/
theorem HashAlg.rejected_not_accepted :
    HashAlg.rejectedOrUnsigned.isAccepted = false := rfl

/-- `0x0002` (`ML-DSA-65`) classifies as core PQ. -/
theorem classifySigAlg_0002 : classifySigAlg 0x0002 = .corePq := by decide

/-- `0x0003` (`Ed25519 + ML-DSA-65`) classifies as core hybrid. -/
theorem classifySigAlg_0003 : classifySigAlg 0x0003 = .coreHybrid := by decide

/-- `0x0004` (`SLH-DSA-SHA2-128s`) classifies as core root-hash. -/
theorem classifySigAlg_0004 : classifySigAlg 0x0004 = .coreRootHash := by decide

/-- `0x0005` (`SM2(SM3) + ML-DSA-65`) classifies as core hybrid. -/
theorem classifySigAlg_0005 : classifySigAlg 0x0005 = .coreHybrid := by decide

/-- `0x0006` (`SLH-DSA-SM3-128s`) classifies as core root-hash. -/
theorem classifySigAlg_0006 : classifySigAlg 0x0006 = .coreRootHash := by decide

/-- `0x0007` (`ML-DSA-87`, NIST Level 5) classifies as core PQ. -/
theorem classifySigAlg_0007 : classifySigAlg 0x0007 = .corePq := by decide

/-- `0x0008` (`ECDSA-P384 + ML-DSA-87`, NIST Level 5) classifies as core hybrid. -/
theorem classifySigAlg_0008 : classifySigAlg 0x0008 = .coreHybrid := by decide

/-- `0x0009` (`Ed448 + ML-DSA-87`, NIST Level 5) classifies as core hybrid. -/
theorem classifySigAlg_0009 : classifySigAlg 0x0009 = .coreHybrid := by decide

/-- `0x0101` (`ECDSA-P256-Raw`, deprecated / default-disabled) classifies as legacy classical. -/
theorem classifySigAlg_0101 : classifySigAlg 0x0101 = .legacyClassical := by decide

/-- `0x0102` (`RSA-PSS-3072`) classifies as legacy classical. -/
theorem classifySigAlg_0102 : classifySigAlg 0x0102 = .legacyClassical := by decide

/-- `0x0103` (`SM2-SM3-Raw`) classifies as legacy classical. -/
theorem classifySigAlg_0103 : classifySigAlg 0x0103 = .legacyClassical := by decide

/-- `0x0103` (`SM2-SM3-Raw`) is strictly ineligible for Ring 0 / Bridge. -/
theorem classifySigAlg_0103_not_core_eligible :
    (classifySigAlg 0x0103).isCoreKernelEligible = false := by decide

/-- Every org/private extension ID in `0x8000–0xFFFF` classifies as `extensionNonCore`. -/
theorem classifySigAlg_extensionBand (id : UInt16) (h : 0x8000 ≤ id.toNat) :
    classifySigAlg id = .extensionNonCore := by
  have h2 : id.toNat ≠ 0x0002 := by omega
  have h3 : id.toNat ≠ 0x0003 := by omega
  have h4 : id.toNat ≠ 0x0004 := by omega
  have h5 : id.toNat ≠ 0x0005 := by omega
  have h6 : id.toNat ≠ 0x0006 := by omega
  have h7 : id.toNat ≠ 0x0007 := by omega
  have h8 : id.toNat ≠ 0x0008 := by omega
  have h9 : id.toNat ≠ 0x0009 := by omega
  have h101 : id.toNat ≠ 0x0101 := by omega
  have h102 : id.toNat ≠ 0x0102 := by omega
  have h103 : id.toNat ≠ 0x0103 := by omega
  simp [classifySigAlg, h2, h3, h4, h5, h6, h7, h8, h9, h101, h102, h103, h]

/-- Any org/private extension ID is ineligible for Ring 0 / Bridge. -/
theorem classifySigAlg_extension_not_core_eligible (id : UInt16)
    (h : 0x8000 ≤ id.toNat) :
    (classifySigAlg id).isCoreKernelEligible = false := by
  rw [classifySigAlg_extensionBand id h]
  rfl

/-- All reserved/unassigned `alg_id` bands (`0x0000–0x0001`, `0x000A–0x0100`,
`0x0104–0x01FF`, `0x0200–0x7FFF`) fail closed to `.rejectedOrUnsigned`. -/
theorem classifySigAlg_unassigned_fail_closed (id : UInt16)
    (h : id.toNat < 0x0002 ∨
         (0x000A ≤ id.toNat ∧ id.toNat < 0x0101) ∨
         (0x0104 ≤ id.toNat ∧ id.toNat < 0x0200) ∨
         (0x0200 ≤ id.toNat ∧ id.toNat < 0x8000)) :
    classifySigAlg id = .rejectedOrUnsigned := by
  have h2 : id.toNat ≠ 0x0002 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h3 : id.toNat ≠ 0x0003 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h4 : id.toNat ≠ 0x0004 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h5 : id.toNat ≠ 0x0005 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h6 : id.toNat ≠ 0x0006 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h7 : id.toNat ≠ 0x0007 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h8 : id.toNat ≠ 0x0008 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h9 : id.toNat ≠ 0x0009 := by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h101 : id.toNat ≠ 0x0101 := by
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h102 : id.toNat ≠ 0x0102 := by
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h103 : id.toNat ≠ 0x0103 := by
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hlo : ¬(0x8000 ≤ id.toNat) := by
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  simp [classifySigAlg, h2, h3, h4, h5, h6, h7, h8, h9, h101, h102, h103, hlo]

/-- Every unassigned/reserved algorithm ID is ineligible for Ring 0 / Bridge. -/
theorem classifySigAlg_unassigned_not_core_eligible (id : UInt16)
    (h : id.toNat < 0x0002 ∨
         (0x000A ≤ id.toNat ∧ id.toNat < 0x0101) ∨
         (0x0104 ≤ id.toNat ∧ id.toNat < 0x0200) ∨
         (0x0200 ≤ id.toNat ∧ id.toNat < 0x8000)) :
    (classifySigAlg id).isCoreKernelEligible = false := by
  rw [classifySigAlg_unassigned_fail_closed id h]
  rfl

/-! ### 5.5 Ring 0 / Bridge Strong Isolation & Non-Core Crypto Rejection -/

private theorem stripped_mask_disjoint_ring0 (m : Perm) :
    (((m &&& ~~~privilegedKernelMask) &&& Perm.allNamed) &&& Perm.RING0_EXEC) = 0#64 := by
  rw [BitVec.and_assoc, BitVec.and_assoc]
  have h : (~~~privilegedKernelMask &&& (Perm.allNamed &&& Perm.RING0_EXEC)) = 0#64 := by
    decide
  rw [h, BitVec.and_zero]

private theorem stripped_mask_disjoint_bridge (m : Perm) :
    (((m &&& ~~~privilegedKernelMask) &&& Perm.allNamed) &&& Perm.BRIDGE_CTL) = 0#64 := by
  rw [BitVec.and_assoc, BitVec.and_assoc]
  have h : (~~~privilegedKernelMask &&& (Perm.allNamed &&& Perm.BRIDGE_CTL)) = 0#64 := by
    decide
  rw [h, BitVec.and_zero]

/-- Whenever evidence is not core-signed or carries untrusted `raw(Asm)`, the ceiling
has neither `RING0_EXEC` nor `BRIDGE_CTL`. -/
theorem ceiling_strips_ring0_bridge (ev : TrustEvidence)
    (h : (!ev.isCoreSigned || ev.hasUntrustedAsm) = true) :
    ((ceiling ev).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((ceiling ev).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  by_cases hfail : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = true
  · rw [ceiling_fail_closed_bot ev hfail]
    exact ⟨by decide, by decide⟩
  · have hfailF : (!ev.sigValid || ev.sigAlg = .rejectedOrUnsigned || !ev.algHashBound) = false :=
      Bool.eq_false_iff.mpr hfail
    unfold ceiling
    by_cases hasm : ev.hasUntrustedAsm = true
    · simp only [hfailF, Bool.false_eq_true, ↓reduceIte, hasm]
      exact ⟨by decide, by decide⟩
    · have hasmF : ev.hasUntrustedAsm = false := Bool.eq_false_iff.mpr hasm
      have hcoreF : ev.isCoreSigned = false := by
        cases hcs : ev.isCoreSigned
        · rfl
        · simp [hcs, hasmF] at h
      simp only [hfailF, Bool.false_eq_true, ↓reduceIte, hasmF, hcoreF]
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
`0x0102` `RSA-PSS-3072`, `0x0103` `SM2-SM3-Raw`, `legacyClassical`) can never obtain
`RING0_EXEC` or `BRIDGE_CTL`, even with `sigValid = true` and `p = Cap.top` (capped at Ring 3). -/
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

/-- Corollary 4c: Rejected classical (P-256 / standalone Ed25519 / RSA / SM2), unknown, or
unsigned artifacts (`rejectedOrUnsigned`) can never obtain `RING0_EXEC` or `BRIDGE_CTL`. -/
theorem attenuate_rejected_or_unsigned_no_ring0_bridge
    (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .rejectedOrUnsigned) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  apply attenuate_ring0_bridge_isolated p ev r
  simp [TrustEvidence.isCoreSigned, halg, SigAlgClass.isCoreKernelEligible]

/-- Corollary 4d: An invalid signature (`sigValid = false`) can never obtain `RING0_EXEC`
or `BRIDGE_CTL`, even when claiming a core PQ/hybrid algorithm. -/
theorem attenuate_invalid_sig_no_ring0_bridge
    (p : Cap) (ev : TrustEvidence) (r : Cap)
    (hinv : ev.sigValid = false) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 := by
  apply attenuate_ring0_bridge_isolated p ev r
  simp [TrustEvidence.isCoreSigned, hinv]

/-- Corollary 4e: Explicit specialization to the maximal root parent `(Perm.all, Scope.global)`. -/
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

/-- Negative witness: a valid `legacyClassical` (`0x0102` `RSA-PSS-3072` with SHA-256)
artifact cannot retain `RING0_EXEC` or `BRIDGE_CTL` even from `Cap.top` (capped at Ring 3). -/
theorem legacyClassical_rejected_for_ring0_witness :
    let ev : TrustEvidence :=
      { sigAlg := .legacyClassical
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top
      , algId := 0x0102
      , hashId := 0x01
      , hashAlg := .sha256 }
    let out := attenuate Cap.top ev Cap.top
    Perm.lacks out.perm Perm.RING0_EXEC = true ∧
    Perm.lacks out.perm Perm.BRIDGE_CTL = true ∧
    Perm.has out.perm Perm.COMPUTE = true := by
  decide

/-- Numeric-ID witness: `0x0103` (`SM2-SM3-Raw` with SM3 `0x02`) classifies as legacy classical,
remains strictly capped below Ring 0 / Bridge, and cannot retain reserved upper bits `8..63`. -/
theorem sm2Sm3Raw_0103_rejected_for_ring0_witness :
    let ev : TrustEvidence :=
      { sigAlg := classifySigAlg 0x0103
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top
      , algId := 0x0103
      , hashId := 0x02
      , hashAlg := .sm3 }
    let out := attenuate Cap.top ev Cap.top
    Perm.lacks out.perm Perm.RING0_EXEC = true ∧
    Perm.lacks out.perm Perm.BRIDGE_CTL = true ∧
    Perm.has out.perm Perm.COMPUTE = true ∧
    (out.perm &&& Perm.reservedMask) = 0#64 := by
  decide

/-- Fail-closed witness: invalid signature evidence returns `Cap.bot`. -/
theorem invalid_sig_fail_closed_witness :
    let ev : TrustEvidence :=
      { sigAlg := .coreHybrid
      , sigValid := false
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top }
    ceiling ev = Cap.bot ∧ attenuate Cap.top ev Cap.top = Cap.bot := by
  decide

/-- Fail-closed witness: `rejectedOrUnsigned` evidence returns `Cap.bot`. -/
theorem rejected_or_unsigned_fail_closed_witness :
    let ev : TrustEvidence :=
      { sigAlg := .rejectedOrUnsigned
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top }
    ceiling ev = Cap.bot ∧ attenuate Cap.top ev Cap.top = Cap.bot := by
  decide

/-- Negative witness: a valid `extensionNonCore` (`0x8001` in `0x8000–0xFFFF`) org plugin
fails closed to `Cap.bot` (no allowed `algHashCompatible` entry) and cannot retain
`RING0_EXEC` or `BRIDGE_CTL` even when requesting `Cap.top` from a `Cap.top` parent. -/
theorem extensionNonCore_rejected_for_ring0_witness :
    let ev : TrustEvidence :=
      { sigAlg := .extensionNonCore
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top
      , algId := 0x8001 }
    let out := attenuate Cap.top ev Cap.top
    out = Cap.bot ∧
    Perm.lacks out.perm Perm.RING0_EXEC = true ∧
    Perm.lacks out.perm Perm.BRIDGE_CTL = true := by
  decide

/-- Negative witness: multi-hop chain tainted by `raw(Asm)` in hop 1 cannot recover
`RING0_EXEC`, `GUEST_MEM`, or `Scope.global` in hop 2 even with a valid `corePq` (`0x0002`) signature. -/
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
      , declaredCaps := Cap.top
      , algId := 0x0002 }
    let out := attenuateChain Cap.top [(evTainted, Cap.top), (evClean, Cap.top)]
    out = untrustedAsmCeiling := by
  decide

/-- Negative witness: algorithm-confusion attack claiming `sigAlg := .coreHybrid` with a
non-core `algId` (`0x0103` `SM2-SM3-Raw` or `0x8001` org extension) fails closed to `Cap.bot`
and cannot gain `RING0_EXEC` or `BRIDGE_CTL` even from `Cap.top`. -/
theorem sigAlg_confusion_0103_and_8001_fail_closed_witness :
    let spoofLegacy : TrustEvidence :=
      { sigAlg := .coreHybrid
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top
      , algId := 0x0103
      , hashId := 0x02
      , hashAlg := .sm3 }
    let spoofExt : TrustEvidence :=
      { sigAlg := .coreHybrid
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top
      , algId := 0x8001
      , hashId := 0x01
      , hashAlg := .sha256 }
    ceiling spoofLegacy = Cap.bot ∧
    attenuate Cap.top spoofLegacy Cap.top = Cap.bot ∧
    Perm.lacks (attenuate Cap.top spoofLegacy Cap.top).perm Perm.RING0_EXEC = true ∧
    Perm.lacks (attenuate Cap.top spoofLegacy Cap.top).perm Perm.BRIDGE_CTL = true ∧
    ceiling spoofExt = Cap.bot ∧
    attenuate Cap.top spoofExt Cap.top = Cap.bot ∧
    Perm.lacks (attenuate Cap.top spoofExt Cap.top).perm Perm.RING0_EXEC = true ∧
    Perm.lacks (attenuate Cap.top spoofExt Cap.top).perm Perm.BRIDGE_CTL = true := by
  decide

/-- Negative witness: `0x0005` (`SM2(SM3)+ML-DSA-65`) bound to `hash_id = 0x01` (SHA-256)
fails closed to `Cap.bot` even with a valid signature and `Cap.top` declared capabilities. -/
theorem algHash_0005_01_fail_closed_witness :
    let ev : TrustEvidence :=
      { sigAlg := classifySigAlg 0x0005
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top
      , algId := 0x0005
      , hashId := 0x01
      , hashAlg := .sha256 }
    ceiling ev = Cap.bot ∧ attenuate Cap.top ev Cap.top = Cap.bot := by
  decide

/-- Negative witness: `0x0004` (`SLH-DSA-SHA2-128s`) bound to `hash_id = 0x02` (SM3)
fails closed to `Cap.bot` even with a valid signature and `Cap.top` declared capabilities. -/
theorem algHash_0004_02_fail_closed_witness :
    let ev : TrustEvidence :=
      { sigAlg := classifySigAlg 0x0004
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := Cap.top
      , algId := 0x0004
      , hashId := 0x02
      , hashAlg := .sm3 }
    ceiling ev = Cap.bot ∧ attenuate Cap.top ev Cap.top = Cap.bot := by
  decide

/-- Positive witness: `0x0005` with `hash_id = 0x02` (SM3) and `0x0004` with `hash_id = 0x01`
(SHA-256) satisfy the binding check. -/
theorem algHash_compatible_witness :
    algHashCompatible 0x0005 0x02 = true ∧
    algHashCompatible 0x0004 0x01 = true := by
  decide

/-- Negative witness: cross-guest attenuation between Guest 1 and Guest 2 collapses scope to `none`. -/
theorem cross_guest_isolation_witness :
    let p : Cap := ⟨Perm.GUEST_MEM ||| Perm.COMPUTE, .guest 1⟩
    let ev : TrustEvidence :=
      { sigAlg := .coreRootHash
      , sigValid := true
      , hasUntrustedAsm := false
      , declaredCaps := ⟨Perm.GUEST_MEM ||| Perm.COMPUTE, .global⟩
      , algId := 0x0004 }
    let r : Cap := ⟨Perm.GUEST_MEM ||| Perm.COMPUTE, .guest 2⟩
    (attenuate p ev r).scope = .none := by
  decide

end FermixFormal.CapAttenuation
