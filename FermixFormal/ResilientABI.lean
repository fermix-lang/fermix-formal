import FermixFormal.Types

/-!
# `FermixFormal.ResilientABI` — `"FMX1"` `resilient struct` Value Witness Table Layout Safety

Formalizes Fermix's `"FMX1"` Value Witness Table (VWT) ABI for `resilient struct` (ADR-01,
`fermix#30`, `fermix-os#2` K9):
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
-/

namespace FermixFormal.ResilientABI

/-- Little-endian 32-bit magic `"FMX1"` (`'F'=0x46, 'M'=0x4D, 'X'=0x58, '1'=0x31`). -/
def FMX1_MAGIC : BitVec 32 := 0x31584D46#32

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

end FermixFormal.ResilientABI
