/-!
# `FermixFormal.Interval` — Two's-complement `BitVec 64` (`-fwrapv`) interval soundness

Proves:
1. Bitwise mask narrowing `x &&& c ∈ [0, c]` for all `I64` `x` and `c ≥ 0` (ADR-13).
2. Abstract `Interval.bitAnd`, `|||`, and `^^^` soundness over `BitVec 64`.
3. Complete `-fwrapv` wrap-guarded interval arithmetic soundness (`add_wrap_sound`,
   `sub_wrap_sound`, `mul_wrap_sound`, `neg_wrap_sound`, ADR-12) and a concrete counterexample
   witness showing that Stage-0's unbounded saturating addition (`interval.rs:85-95`) is unsound.
4. Explicit overflow arithmetic (`checkedAdd`, `checkedSub`, `checkedMul`, `saturatingAdd`,
   `saturatingSub`, `saturatingMul`) specifications and correctness theorems over `BitVec 64`.
5. Dual-track `where` comparison verdict soundness (ADR-04).
-/

namespace FermixFormal.Interval

abbrev I64 := BitVec 64

def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := (2 ^ 63) - 1

/-- Closed integer interval `[lo, hi]` with optional endpoints (`none` = ±∞). -/
structure Interval where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq, Repr

def Interval.top : Interval := ⟨none, none⟩
def Interval.const (v : Int) : Interval := ⟨some v, some v⟩
def Interval.range (lo hi : Int) : Interval := ⟨some lo, some hi⟩

/-- Concretization `γ(iv)` over two's-complement 64-bit signed integers `I64`. -/
def Interval.contains (iv : Interval) (x : I64) : Prop :=
  (match iv.lo with | some a => a ≤ x.toInt | none => True) ∧
  (match iv.hi with | some b => x.toInt ≤ b | none => True)

theorem Interval.top_contains (x : I64) : Interval.top.contains x := ⟨trivial, trivial⟩

private theorem i64_msb_false_of_nonneg (x : I64) (hx : 0 ≤ x.toInt) : x.msb = false := by
  rw [BitVec.msb_eq_toInt]
  exact decide_eq_false (by omega)

private theorem i64_toInt_eq_toNat_of_msb_false (x : I64) (hm : x.msb = false) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.msb_eq_toNat] at hm
  have hlt : 2 * x.toNat < 2 ^ 64 := by
    have : ¬ (2 ^ 63 ≤ x.toNat) := by simpa using hm
    omega
  rw [BitVec.toInt_eq_toNat_cond]
  simp [hlt]

/-- Pure-kernel helper: `Nat.bitwise f a b ≤ a + b` whenever `f false false = false`. -/
private theorem nat_bitwise_le_add (f : Bool → Bool → Bool) (hf : f false false = false) :
    ∀ a b : Nat, Nat.bitwise f a b ≤ a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b
      unfold Nat.bitwise
      by_cases ha : a = 0
      · subst ha; simp only [↓reduceIte]; cases f false true <;> simp
      · simp only [ha, ↓reduceIte]
        by_cases hb : b = 0
        · subst hb; simp only [↓reduceIte]; cases f true false <;> simp
        · simp only [hb, ↓reduceIte]
          have hrec := ih (a / 2) (by omega) (b / 2)
          have hbit : (if f (decide (a % 2 = 1)) (decide (b % 2 = 1)) = true then 1 else 0) ≤
              a % 2 + b % 2 := by
            have : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases ‹a % 2 = 0 ∨ a % 2 = 1› with h1 | h1 <;>
              rcases ‹b % 2 = 0 ∨ b % 2 = 1› with h2 | h2 <;>
              simp only [h1, h2]
            · simp [hf]
            · split <;> omega
            · split <;> omega
            · split <;> omega
          cases hf_bit : f (decide (a % 2 = 1)) (decide (b % 2 = 1)) <;>
            simp [hf_bit] at hbit ⊢ <;> omega

/-- Bitwise mask narrowing (ADR-13): `0 ≤ (x &&& c).toInt ≤ c.toInt` for all `x : I64` and `c ≥ 0`. -/
theorem bit_and_nonneg_sound (x c : I64) (hc : 0 ≤ c.toInt) :
    0 ≤ (x &&& c).toInt ∧ (x &&& c).toInt ≤ c.toInt := by
  have hmsb : c.msb = false := i64_msb_false_of_nonneg c hc
  have hand_msb : (x &&& c).msb = false := by simp [BitVec.msb_and, hmsb]
  have hc_eq : c.toInt = (c.toNat : Int) := i64_toInt_eq_toNat_of_msb_false c hmsb
  have hand_eq : (x &&& c).toInt = ((x &&& c).toNat : Int) :=
    i64_toInt_eq_toNat_of_msb_false (x &&& c) hand_msb
  have hle_nat : (x &&& c).toNat ≤ c.toNat := by
    simp only [BitVec.toNat_and]
    exact Nat.and_le_right
  omega

/-- Ring-buffer bounds elimination corollary (`buf[i & mask]` with `0 ≤ mask < len`). -/
theorem bit_and_bounds_elim (i mask : I64) (len : Int)
    (hmask0 : 0 ≤ mask.toInt) (hmaskLen : mask.toInt < len) :
    0 ≤ (i &&& mask).toInt ∧ (i &&& mask).toInt < len := by
  have ⟨h0, hle⟩ := bit_and_nonneg_sound i mask hmask0
  omega

/-- Abstract bitwise AND (mirrors `crates/fermix-check/src/interval.rs:141-172`). -/
def Interval.bitAnd (a b : Interval) : Interval :=
  let aNonNeg := match a.lo with | some lo => lo ≥ 0 | none => false
  let bNonNeg := match b.lo with | some lo => lo ≥ 0 | none => false
  if !aNonNeg && !bNonNeg then
    Interval.top
  else
    let aHi := if aNonNeg then a.hi.filter (· ≥ 0) else none
    let bHi := if bNonNeg then b.hi.filter (· ≥ 0) else none
    let upper := match aHi, bHi with
      | some u1, some u2 => some (min u1 u2)
      | some u, none | none, some u => some u
      | none, none => none
    ⟨some 0, upper⟩

private theorem filter_nonneg_bound {opt : Option Int} {v u : Int}
    (hopt : match opt with | some b => v ≤ b | none => True)
    (hf : opt.filter (· ≥ 0) = some u) : v ≤ u := by
  cases opt with
  | none => simp [Option.filter] at hf
  | some b =>
      simp only [Option.filter] at hf
      by_cases hb : b ≥ 0
      · simp only [decide_eq_true hb, ↓reduceIte, Option.some.injEq] at hf
        subst hf; exact hopt
      · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte] at hf
        cases hf

/-- Soundness of `Interval.bitAnd` over two's-complement `BitVec 64`. -/
theorem bit_and_interval_sound (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.bitAnd b).contains (x &&& y) := by
  unfold Interval.bitAnd
  by_cases ha : (match a.lo with | some lo => decide (lo ≥ 0) | none => false) = true
  · have hx0 : 0 ≤ x.toInt := by
      cases hlo : a.lo with
      | none => simp [hlo] at ha
      | some lo =>
          simp [hlo] at ha
          have := hx.1; simp [hlo] at this; omega
    have ⟨hres0, hresX⟩ := bit_and_nonneg_sound y x hx0
    rw [BitVec.and_comm] at hres0 hresX
    by_cases hb : (match b.lo with | some lo => decide (lo ≥ 0) | none => false) = true
    · have hy0 : 0 ≤ y.toInt := by
        cases hlo : b.lo with
        | none => simp [hlo] at hb
        | some lo =>
            simp [hlo] at hb
            have := hy.1; simp [hlo] at this; omega
      have ⟨_, hresY⟩ := bit_and_nonneg_sound x y hy0
      simp only [ha, hb, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hres0, ?_⟩
      cases hfa : a.hi.filter (· ≥ 0) <;> cases hfb : b.hi.filter (· ≥ 0)
      · trivial
      · have := filter_nonneg_bound hy.2 hfb; omega
      · have := filter_nonneg_bound hx.2 hfa; omega
      · have h1 := filter_nonneg_bound hx.2 hfa
        have h2 := filter_nonneg_bound hy.2 hfb
        omega
    · simp only [ha, hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hres0, ?_⟩
      cases hfa : a.hi.filter (· ≥ 0) with
      | none => trivial
      | some ua => have := filter_nonneg_bound hx.2 hfa; omega
  · by_cases hb : (match b.lo with | some lo => decide (lo ≥ 0) | none => false) = true
    · have hy0 : 0 ≤ y.toInt := by
        cases hlo : b.lo with
        | none => simp [hlo] at hb
        | some lo =>
            simp [hlo] at hb
            have := hy.1; simp [hlo] at this; omega
      have ⟨hres0, hresY⟩ := bit_and_nonneg_sound x y hy0
      simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hres0, ?_⟩
      cases hfb : b.hi.filter (· ≥ 0) with
      | none => trivial
      | some ub => have := filter_nonneg_bound hy.2 hfb; omega
    · simp [ha, hb, Interval.top_contains]

theorem bit_or_nonneg_sound (x y : I64) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    0 ≤ (x ||| y).toInt ∧ (x ||| y).toInt ≤ x.toInt + y.toInt := by
  have hxmsb : x.msb = false := i64_msb_false_of_nonneg x hx
  have hymsb : y.msb = false := i64_msb_false_of_nonneg y hy
  have hormsb : (x ||| y).msb = false := by simp [BitVec.msb_or, hxmsb, hymsb]
  have hx_eq : x.toInt = (x.toNat : Int) := i64_toInt_eq_toNat_of_msb_false x hxmsb
  have hy_eq : y.toInt = (y.toNat : Int) := i64_toInt_eq_toNat_of_msb_false y hymsb
  have hor_eq : (x ||| y).toInt = ((x ||| y).toNat : Int) :=
    i64_toInt_eq_toNat_of_msb_false (x ||| y) hormsb
  have hle : (x ||| y).toNat ≤ x.toNat + y.toNat := by
    simp only [BitVec.toNat_or]
    exact nat_bitwise_le_add or rfl x.toNat y.toNat
  omega

theorem bit_xor_nonneg_sound (x y : I64) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    0 ≤ (x ^^^ y).toInt ∧ (x ^^^ y).toInt ≤ x.toInt + y.toInt := by
  have hxmsb : x.msb = false := i64_msb_false_of_nonneg x hx
  have hymsb : y.msb = false := i64_msb_false_of_nonneg y hy
  have hxormsb : (x ^^^ y).msb = false := by simp [BitVec.msb_xor, hxmsb, hymsb]
  have hx_eq : x.toInt = (x.toNat : Int) := i64_toInt_eq_toNat_of_msb_false x hxmsb
  have hy_eq : y.toInt = (y.toNat : Int) := i64_toInt_eq_toNat_of_msb_false y hymsb
  have hxor_eq : (x ^^^ y).toInt = ((x ^^^ y).toNat : Int) :=
    i64_toInt_eq_toNat_of_msb_false (x ^^^ y) hxormsb
  have hle : (x ^^^ y).toNat ≤ x.toNat + y.toNat := by
    simp only [BitVec.toNat_xor]
    exact nat_bitwise_le_add bne rfl x.toNat y.toNat
  omega

/-- Wrap-aware interval addition for `-fwrapv` `I64`: widens to `top` on potential wraparound. -/
def Interval.addWrapSound (a b : Interval) : Interval :=
  match a.lo, a.hi, b.lo, b.hi with
  | some l1, some h1, some l2, some h2 =>
      if I64_MIN ≤ l1 + l2 ∧ h1 + h2 ≤ I64_MAX then
        ⟨some (l1 + l2), some (h1 + h2)⟩
      else
        Interval.top
  | _, _, _, _ => Interval.top

theorem add_wrap_sound (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.addWrapSound b).contains (x + y) := by
  unfold Interval.addWrapSound
  cases halo : a.lo with
  | none => exact Interval.top_contains _
  | some l1 =>
    cases hahi : a.hi with
    | none => exact Interval.top_contains _
    | some h1 =>
      cases hblo : b.lo with
      | none => exact Interval.top_contains _
      | some l2 =>
        cases hbhi : b.hi with
        | none => exact Interval.top_contains _
        | some h2 =>
          by_cases hfit : I64_MIN ≤ l1 + l2 ∧ h1 + h2 ≤ I64_MAX
          · simp only [hfit]
            have hx1 := hx.1; have hx2 := hx.2; simp [halo, hahi] at hx1 hx2
            have hy1 := hy.1; have hy2 := hy.2; simp [hblo, hbhi] at hy1 hy2
            have hadd : (x + y).toInt = x.toInt + y.toInt := by
              rw [BitVec.toInt_add]
              rw [Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hfit <;> omega
            exact ⟨by simp [hadd]; omega, by simp [hadd]; omega⟩
          · simp only [hfit]
            exact Interval.top_contains _

/-- Wrap-aware interval subtraction for `-fwrapv` `I64`: widens to `top` on potential wraparound. -/
def Interval.subWrapSound (a b : Interval) : Interval :=
  match a.lo, a.hi, b.lo, b.hi with
  | some l1, some h1, some l2, some h2 =>
      if I64_MIN ≤ l1 - h2 ∧ h1 - l2 ≤ I64_MAX then
        ⟨some (l1 - h2), some (h1 - l2)⟩
      else
        Interval.top
  | _, _, _, _ => Interval.top

theorem sub_wrap_sound (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.subWrapSound b).contains (x - y) := by
  unfold Interval.subWrapSound
  cases halo : a.lo with
  | none => exact Interval.top_contains _
  | some l1 =>
    cases hahi : a.hi with
    | none => exact Interval.top_contains _
    | some h1 =>
      cases hblo : b.lo with
      | none => exact Interval.top_contains _
      | some l2 =>
        cases hbhi : b.hi with
        | none => exact Interval.top_contains _
        | some h2 =>
          by_cases hfit : I64_MIN ≤ l1 - h2 ∧ h1 - l2 ≤ I64_MAX
          · simp only [hfit]
            have hx1 := hx.1; have hx2 := hx.2; simp [halo, hahi] at hx1 hx2
            have hy1 := hy.1; have hy2 := hy.2; simp [hblo, hbhi] at hy1 hy2
            have hsub : (x - y).toInt = x.toInt - y.toInt := by
              rw [BitVec.toInt_sub]
              rw [Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hfit <;> omega
            exact ⟨by simp [hsub]; omega, by simp [hsub]; omega⟩
          · simp only [hfit]
            exact Interval.top_contains _

/-- Pure-kernel helper: bilinear corner bounds for `Int` multiplication over `[l1, h1] × [l2, h2]`. -/
private theorem int_mul_bounds {l1 h1 l2 h2 x y : Int}
    (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y) (hy2 : y ≤ h2) :
    min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ x * y ∧
    x * y ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by
  have step1 : min (l1 * y) (h1 * y) ≤ x * y ∧ x * y ≤ max (l1 * y) (h1 * y) := by
    by_cases hy : 0 ≤ y
    · have h1le : l1 * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hx1 hy
      have h2le : x * y ≤ h1 * y := Int.mul_le_mul_of_nonneg_right hx2 hy
      omega
    · have hy' : 0 ≤ -y := by omega
      have h1le : l1 * (-y) ≤ x * (-y) := Int.mul_le_mul_of_nonneg_right hx1 hy'
      have h2le : x * (-y) ≤ h1 * (-y) := Int.mul_le_mul_of_nonneg_right hx2 hy'
      have e1 : l1 * (-y) = -(l1 * y) := Int.mul_neg l1 y
      have e2 : x * (-y) = -(x * y) := Int.mul_neg x y
      have e3 : h1 * (-y) = -(h1 * y) := Int.mul_neg h1 y
      omega
  have step2 : ∀ a : Int,
      min (a * l2) (a * h2) ≤ a * y ∧ a * y ≤ max (a * l2) (a * h2) := by
    intro a
    by_cases ha : 0 ≤ a
    · have h1le : a * l2 ≤ a * y := Int.mul_le_mul_of_nonneg_left hy1 ha
      have h2le : a * y ≤ a * h2 := Int.mul_le_mul_of_nonneg_left hy2 ha
      omega
    · have ha' : 0 ≤ -a := by omega
      have h1le : (-a) * l2 ≤ (-a) * y := Int.mul_le_mul_of_nonneg_left hy1 ha'
      have h2le : (-a) * y ≤ (-a) * h2 := Int.mul_le_mul_of_nonneg_left hy2 ha'
      have e1 : (-a) * l2 = -(a * l2) := Int.neg_mul a l2
      have e2 : (-a) * y = -(a * y) := Int.neg_mul a y
      have e3 : (-a) * h2 = -(a * h2) := Int.neg_mul a h2
      omega
  have hl := step2 l1
  have hh := step2 h1
  omega

/-- Wrap-aware interval multiplication for `-fwrapv` `I64`: computes corner bounds and widens to `top`
on potential wraparound. -/
def Interval.mulWrapSound (a b : Interval) : Interval :=
  match a.lo, a.hi, b.lo, b.hi with
  | some l1, some h1, some l2, some h2 =>
      let lo := min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2))
      let hi := max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2))
      if I64_MIN ≤ lo ∧ hi ≤ I64_MAX then
        ⟨some lo, some hi⟩
      else
        Interval.top
  | _, _, _, _ => Interval.top

theorem mul_wrap_sound (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.mulWrapSound b).contains (x * y) := by
  unfold Interval.mulWrapSound
  cases halo : a.lo with
  | none => exact Interval.top_contains _
  | some l1 =>
    cases hahi : a.hi with
    | none => exact Interval.top_contains _
    | some h1 =>
      cases hblo : b.lo with
      | none => exact Interval.top_contains _
      | some l2 =>
        cases hbhi : b.hi with
        | none => exact Interval.top_contains _
        | some h2 =>
          dsimp only
          split
          · rename_i hfit
            have hx1 := hx.1; have hx2 := hx.2; simp [halo, hahi] at hx1 hx2
            have hy1 := hy.1; have hy2 := hy.2; simp [hblo, hbhi] at hy1 hy2
            have ⟨hlo, hhi⟩ := int_mul_bounds hx1 hx2 hy1 hy2
            have hmul : (x * y).toInt = x.toInt * y.toInt := by
              rw [BitVec.toInt_mul]
              rw [Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hfit <;> omega
            exact ⟨by simp [hmul]; omega, by simp [hmul]; omega⟩
          · exact Interval.top_contains _

/-- Wrap-aware unary negation for `-fwrapv` `I64`: widens to `top` if `-I64_MIN` can occur. -/
def Interval.negWrapSound (a : Interval) : Interval :=
  match a.lo, a.hi with
  | some l1, some h1 =>
      if I64_MIN ≤ -h1 ∧ -l1 ≤ I64_MAX then
        ⟨some (-h1), some (-l1)⟩
      else
        Interval.top
  | _, _ => Interval.top

theorem neg_wrap_sound (a : Interval) (x : I64) (hx : a.contains x) :
    a.negWrapSound.contains (-x) := by
  unfold Interval.negWrapSound
  cases halo : a.lo with
  | none => exact Interval.top_contains _
  | some l1 =>
    cases hahi : a.hi with
    | none => exact Interval.top_contains _
    | some h1 =>
      dsimp only
      split
      · rename_i hfit
        have hx1 := hx.1; have hx2 := hx.2; simp [halo, hahi] at hx1 hx2
        have hneg : (-x).toInt = -x.toInt := by
          rw [BitVec.toInt_neg]
          rw [Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hfit <;> omega
        exact ⟨by simp [hneg]; omega, by simp [hneg]; omega⟩
      · exact Interval.top_contains _

/-- Counterexample witness for Stage-0 `interval.rs:85-95` unbounded `add` under `-fwrapv`. -/
theorem unbounded_add_unsound_under_fwrapv :
    let x : I64 := BitVec.ofInt 64 I64_MAX
    let y : I64 := BitVec.ofInt 64 1
    let ivX := Interval.range 1 I64_MAX
    let ivY := Interval.const 1
    let naiveSum := Interval.range (1 + 1) (I64_MAX + 1)
    ivX.contains x ∧ ivY.contains y ∧ ¬ naiveSum.contains (x + y) ∧ (x + y).toInt < 0 := by
  simp only [Interval.contains, Interval.range, Interval.const, I64_MAX]
  decide

/-! ## Explicit Overflow Arithmetic Specs (`checked_*` and `saturating_*`) -/

def checkedAdd (x y : I64) : Option I64 :=
  let s := x.toInt + y.toInt
  if I64_MIN ≤ s ∧ s ≤ I64_MAX then some (x + y) else none

def checkedSub (x y : I64) : Option I64 :=
  let d := x.toInt - y.toInt
  if I64_MIN ≤ d ∧ d ≤ I64_MAX then some (x - y) else none

def checkedMul (x y : I64) : Option I64 :=
  let p := x.toInt * y.toInt
  if I64_MIN ≤ p ∧ p ≤ I64_MAX then some (x * y) else none

theorem checked_add_spec (x y : I64) :
    (∀ r, checkedAdd x y = some r →
      r.toInt = x.toInt + y.toInt ∧ I64_MIN ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt ≤ I64_MAX) ∧
    (checkedAdd x y = none ↔ x.toInt + y.toInt < I64_MIN ∨ x.toInt + y.toInt > I64_MAX) := by
  unfold checkedAdd
  dsimp only
  split
  · rename_i hfit
    constructor
    · intro r hr
      injection hr with hr
      subst hr
      have hval : (x + y).toInt = x.toInt + y.toInt := by
        rw [BitVec.toInt_add, Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hfit <;> omega
      exact ⟨hval, hfit.1, hfit.2⟩
    · constructor
      · intro h; cases h
      · omega
  · rename_i hfit
    constructor
    · intro r hr; cases hr
    · constructor
      · intro _; omega
      · intro _; rfl

theorem checked_sub_spec (x y : I64) :
    (∀ r, checkedSub x y = some r →
      r.toInt = x.toInt - y.toInt ∧ I64_MIN ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ I64_MAX) ∧
    (checkedSub x y = none ↔ x.toInt - y.toInt < I64_MIN ∨ x.toInt - y.toInt > I64_MAX) := by
  unfold checkedSub
  dsimp only
  split
  · rename_i hfit
    constructor
    · intro r hr
      injection hr with hr
      subst hr
      have hval : (x - y).toInt = x.toInt - y.toInt := by
        rw [BitVec.toInt_sub, Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hfit <;> omega
      exact ⟨hval, hfit.1, hfit.2⟩
    · constructor
      · intro h; cases h
      · omega
  · rename_i hfit
    constructor
    · intro r hr; cases hr
    · constructor
      · intro _; omega
      · intro _; rfl

theorem checked_mul_spec (x y : I64) :
    (∀ r, checkedMul x y = some r →
      r.toInt = x.toInt * y.toInt ∧ I64_MIN ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ I64_MAX) ∧
    (checkedMul x y = none ↔ x.toInt * y.toInt < I64_MIN ∨ x.toInt * y.toInt > I64_MAX) := by
  unfold checkedMul
  dsimp only
  split
  · rename_i hfit
    constructor
    · intro r hr
      injection hr with hr
      subst hr
      have hval : (x * y).toInt = x.toInt * y.toInt := by
        rw [BitVec.toInt_mul, Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hfit <;> omega
      exact ⟨hval, hfit.1, hfit.2⟩
    · constructor
      · intro h; cases h
      · omega
  · rename_i hfit
    constructor
    · intro r hr; cases hr
    · constructor
      · intro _; omega
      · intro _; rfl

/-- Clamps an arbitrary mathematical integer to the signed 64-bit range `[I64_MIN, I64_MAX]`. -/
def clampI64 (n : Int) : I64 :=
  if n < I64_MIN then BitVec.ofInt 64 I64_MIN
  else if n > I64_MAX then BitVec.ofInt 64 I64_MAX
  else BitVec.ofInt 64 n

def saturatingAdd (x y : I64) : I64 := clampI64 (x.toInt + y.toInt)
def saturatingSub (x y : I64) : I64 := clampI64 (x.toInt - y.toInt)
def saturatingMul (x y : I64) : I64 := clampI64 (x.toInt * y.toInt)

private theorem clampI64_toInt (n : Int) :
    (clampI64 n).toInt = max I64_MIN (min I64_MAX n) := by
  unfold clampI64
  by_cases hlo : n < I64_MIN
  · simp only [hlo, ↓reduceIte]
    have hmin : (BitVec.ofInt 64 I64_MIN).toInt = I64_MIN := by
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [I64_MIN] <;> omega
    rw [hmin]
    simp only [I64_MIN, I64_MAX] at hlo ⊢
    omega
  · simp only [hlo, ↓reduceIte]
    by_cases hhi : n > I64_MAX
    · simp only [hhi, ↓reduceIte]
      have hmax : (BitVec.ofInt 64 I64_MAX).toInt = I64_MAX := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [I64_MAX] <;> omega
      rw [hmax]
      simp only [I64_MIN, I64_MAX] at hlo hhi ⊢
      omega
    · simp only [hhi, ↓reduceIte]
      have hmid : (BitVec.ofInt 64 n).toInt = n := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hlo hhi <;> omega
      rw [hmid]
      simp only [I64_MIN, I64_MAX] at hlo hhi ⊢
      omega

theorem saturating_add_spec (x y : I64) :
    (saturatingAdd x y).toInt = max I64_MIN (min I64_MAX (x.toInt + y.toInt)) :=
  clampI64_toInt (x.toInt + y.toInt)

theorem saturating_sub_spec (x y : I64) :
    (saturatingSub x y).toInt = max I64_MIN (min I64_MAX (x.toInt - y.toInt)) :=
  clampI64_toInt (x.toInt - y.toInt)

theorem saturating_mul_spec (x y : I64) :
    (saturatingMul x y).toInt = max I64_MIN (min I64_MAX (x.toInt * y.toInt)) :=
  clampI64_toInt (x.toInt * y.toInt)

/-! ## Dual-Track `where` Contract Verdict Soundness (ADR-04) -/

inductive CmpOp where
  | lt | le | eq | ne | ge | gt
  deriving DecidableEq, Repr

def CmpOp.evalConcrete (op : CmpOp) (x y : I64) : Bool :=
  match op with
  | .lt => decide (x.toInt < y.toInt)
  | .le => decide (x.toInt ≤ y.toInt)
  | .eq => decide (x.toInt = y.toInt)
  | .ne => decide (x.toInt ≠ y.toInt)
  | .ge => decide (x.toInt ≥ y.toInt)
  | .gt => decide (x.toInt > y.toInt)

inductive ContractVerdict where
  | proven
  | violated
  | unknown
  deriving DecidableEq, Repr

def evalLt (a b : Interval) : ContractVerdict :=
  match a.hi, b.lo with
  | some ah, some bl =>
      if ah < bl then .proven
      else match a.lo, b.hi with
        | some al, some bh => if al ≥ bh then .violated else .unknown
        | _, _ => .unknown
  | _, _ =>
      match a.lo, b.hi with
      | some al, some bh => if al ≥ bh then .violated else .unknown
      | _, _ => .unknown

def evalLe (a b : Interval) : ContractVerdict :=
  match a.hi, b.lo with
  | some ah, some bl =>
      if ah ≤ bl then .proven
      else match a.lo, b.hi with
        | some al, some bh => if al > bh then .violated else .unknown
        | _, _ => .unknown
  | _, _ =>
      match a.lo, b.hi with
      | some al, some bh => if al > bh then .violated else .unknown
      | _, _ => .unknown

def evalEq (a b : Interval) : ContractVerdict :=
  match a.lo, a.hi, b.lo, b.hi with
  | some al, some ah, some bl, some bh =>
      if al = ah ∧ bl = bh ∧ al = bl then .proven
      else if ah < bl ∨ bh < al then .violated
      else .unknown
  | _, some ah, some bl, _ => if ah < bl then .violated else .unknown
  | some al, _, _, some bh => if bh < al then .violated else .unknown
  | _, _, _, _ => .unknown

def evalCmp (op : CmpOp) (a b : Interval) : ContractVerdict :=
  match op with
  | .lt => evalLt a b
  | .le => evalLe a b
  | .gt => evalLt b a
  | .ge => evalLe b a
  | .eq => evalEq a b
  | .ne =>
      match evalEq a b with
      | .proven => .violated
      | .violated => .proven
      | .unknown => .unknown

private theorem evalLt_sound (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (evalLt a b = .proven → x.toInt < y.toInt) ∧
    (evalLt a b = .violated → ¬ (x.toInt < y.toInt)) := by
  rcases a with ⟨alo, ahi⟩
  rcases b with ⟨blo, bhi⟩
  cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
    simp only [Interval.contains, evalLt] at hx hy ⊢ <;> grind

private theorem evalLe_sound (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (evalLe a b = .proven → x.toInt ≤ y.toInt) ∧
    (evalLe a b = .violated → ¬ (x.toInt ≤ y.toInt)) := by
  rcases a with ⟨alo, ahi⟩
  rcases b with ⟨blo, bhi⟩
  cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
    simp only [Interval.contains, evalLe] at hx hy ⊢ <;> grind

private theorem evalEq_sound (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (evalEq a b = .proven → x.toInt = y.toInt) ∧
    (evalEq a b = .violated → x.toInt ≠ y.toInt) := by
  rcases a with ⟨alo, ahi⟩
  rcases b with ⟨blo, bhi⟩
  cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
    simp only [Interval.contains, evalEq] at hx hy ⊢ <;> grind

theorem eval_cmp_sound (op : CmpOp) (a b : Interval) (x y : I64)
    (hx : a.contains x) (hy : b.contains y) :
    (evalCmp op a b = .proven → op.evalConcrete x y = true) ∧
    (evalCmp op a b = .violated → op.evalConcrete x y = false) := by
  cases op with
  | lt =>
      have ⟨hp, hv⟩ := evalLt_sound a b x y hx hy
      exact ⟨fun h => decide_eq_true (hp h), fun h => decide_eq_false (hv h)⟩
  | le =>
      have ⟨hp, hv⟩ := evalLe_sound a b x y hx hy
      exact ⟨fun h => decide_eq_true (hp h), fun h => decide_eq_false (hv h)⟩
  | gt =>
      have ⟨hp, hv⟩ := evalLt_sound b a y x hy hx
      exact ⟨fun h => decide_eq_true (hp h), fun h => decide_eq_false (hv h)⟩
  | ge =>
      have ⟨hp, hv⟩ := evalLe_sound b a y x hy hx
      exact ⟨fun h => decide_eq_true (hp h), fun h => decide_eq_false (hv h)⟩
  | eq =>
      have ⟨hp, hv⟩ := evalEq_sound a b x y hx hy
      exact ⟨fun h => decide_eq_true (hp h), fun h => decide_eq_false (hv h)⟩
  | ne =>
      have ⟨hp, hv⟩ := evalEq_sound a b x y hx hy
      constructor
      · intro h
        cases hq : evalEq a b <;> simp [evalCmp, hq] at h
        exact decide_eq_true (hv hq)
      · intro h
        cases hq : evalEq a b <;> simp [evalCmp, hq] at h
        exact decide_eq_false (fun hne => hne (hp hq))


/-! ## Unsigned 64-Bit Subtraction Lower-Bound Soundness (`fermix-formal#26` U1) -/

abbrev U64 := BitVec 64

def U64_MAX : Nat := (2 ^ 64) - 1

/-- Closed unsigned 64-bit interval `[lo, hi]` with optional endpoints (`none` = unbounded / `Top`). -/
structure UIntInterval where
  lo : Option Nat
  hi : Option Nat
  deriving DecidableEq, Repr

def UIntInterval.top : UIntInterval := ⟨none, none⟩
def UIntInterval.const (v : Nat) : UIntInterval := ⟨some v, some v⟩
def UIntInterval.range (lo hi : Nat) : UIntInterval := ⟨some lo, some hi⟩

/-- Concretization `γ(iv)` over unsigned 64-bit integers `U64`. -/
def UIntInterval.contains (iv : UIntInterval) (x : U64) : Prop :=
  (match iv.lo with | some a => a ≤ x.toNat | none => True) ∧
  (match iv.hi with | some b => x.toNat ≤ b | none => True)

theorem UIntInterval.top_contains (x : U64) : UIntInterval.top.contains x := ⟨trivial, trivial⟩

/-- Abstract unsigned subtraction `x - k` (`k : Nat`):
when `lo(x) ≥ k` (and `lo ≤ hi ≤ U64_MAX`), no unsigned underflow can occur and the resulting
interval is safely shifted to `[lo - k, hi - k]`; otherwise (in particular whenever `lo(x) < k`),
unsigned underflow may wrap to `U64_MAX` and the interval MUST widen to `UIntInterval.top`. -/
def UIntInterval.subConstUnsigned (iv : UIntInterval) (k : Nat) : UIntInterval :=
  match iv.lo, iv.hi with
  | some lo, some hi =>
      if k ≤ lo ∧ lo ≤ hi ∧ hi ≤ U64_MAX then
        ⟨some (lo - k), some (hi - k)⟩
      else
        UIntInterval.top
  | _, _ => UIntInterval.top

/-- Pure-kernel non-underflow lemma: if `k ≤ x.toNat`, then 64-bit unsigned subtraction
`x - BitVec.ofNat 64 k` does not wrap and equals `x.toNat - k`. -/
theorem u64_sub_no_underflow (x : U64) (k : Nat) (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have hxlt : x.toNat < 2 ^ 64 := x.isLt
  have hklt : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hmodk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt hklt
  rw [hmodk]
  have hstep : (2 ^ 64 - k + x.toNat) % 2 ^ 64 = (2 ^ 64 + (x.toNat - k)) % 2 ^ 64 := by
    congr 1; omega
  rw [hstep, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Pure-kernel underflow wraparound lemma: if `0 < k < 2^64` and `x.toNat < k`,
then 64-bit unsigned subtraction `x - BitVec.ofNat 64 k` underflows to `2^64 + x.toNat - k`,
which strictly exceeds `x.toNat`. -/
theorem u64_sub_underflow_wraps (x : U64) (k : Nat)
    (hk_pos : 0 < k) (hk_lt : k < 2 ^ 64) (hlt : x.toNat < k) :
    (x - BitVec.ofNat 64 k).toNat = 2 ^ 64 + x.toNat - k ∧
    x.toNat < (x - BitVec.ofNat 64 k).toNat := by
  have hxlt : x.toNat < 2 ^ 64 := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hmodk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt hk_lt
  rw [hmodk]
  have hlt2 : 2 ^ 64 - k + x.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt2]
  omega

/-- Soundness of `UIntInterval.subConstUnsigned`: for every `x ∈ γ(iv)`,
`x - BitVec.ofNat 64 k ∈ γ(iv.subConstUnsigned k)`. -/
theorem unsigned_sub_const_sound (iv : UIntInterval) (x : U64) (k : Nat)
    (hx : iv.contains x) :
    (iv.subConstUnsigned k).contains (x - BitVec.ofNat 64 k) := by
  unfold UIntInterval.subConstUnsigned
  cases hlo : iv.lo with
  | none => exact UIntInterval.top_contains _
  | some lo =>
    cases hhi : iv.hi with
    | none => exact UIntInterval.top_contains _
    | some hi =>
      by_cases hguard : k ≤ lo ∧ lo ≤ hi ∧ hi ≤ U64_MAX
      · simp only [hguard]
        have hx1 := hx.1
        have hx2 := hx.2
        simp only [hlo, hhi] at hx1 hx2
        have hsub := u64_sub_no_underflow x k (by omega)
        exact ⟨by simp [hsub]; omega, by simp [hsub]; omega⟩
      · simp only [hguard]
        exact UIntInterval.top_contains _

/-- Exact shifted interval characterization when the non-underflow precondition `lo ≥ k` holds. -/
theorem unsigned_sub_const_shifted_of_ge (lo hi k : Nat)
    (hge : k ≤ lo) (hle : lo ≤ hi) (hmax : hi ≤ U64_MAX) :
    (UIntInterval.range lo hi).subConstUnsigned k = UIntInterval.range (lo - k) (hi - k) := by
  simp [UIntInterval.subConstUnsigned, UIntInterval.range, hge, hle, hmax]

/-- Necessary widening to `Top` whenever the lower-bound precondition fails (`lo < k`). -/
theorem unsigned_sub_const_top_of_lt (lo hi k : Nat) (hlt : lo < k) :
    (UIntInterval.range lo hi).subConstUnsigned k = UIntInterval.top := by
  have hnot : ¬ (k ≤ lo ∧ lo ≤ hi ∧ hi ≤ U64_MAX) := by omega
  simp [UIntInterval.subConstUnsigned, UIntInterval.range, hnot]

/-- Concrete Bug #8 counterexample (`fermix#133`, `fermix-formal#26`):
when `total_len ∈ [0, 64]` is guarded only on its upper bound without `total_len ≥ 1`,
`total_len = 0` causes `total_len - 1` to underflow to `U64_MAX` (strictly out of bounds `≥ 64`),
and `subConstUnsigned` MUST widen to `UIntInterval.top`. -/
theorem unsigned_sub_underflow_bug8_witness :
    let total_len : U64 := BitVec.ofNat 64 0
    let iv := UIntInterval.range 0 64
    iv.contains total_len ∧
    iv.subConstUnsigned 1 = UIntInterval.top ∧
    (total_len - BitVec.ofNat 64 1).toNat = U64_MAX ∧
    64 ≤ (total_len - BitVec.ofNat 64 1).toNat := by
  simp only [UIntInterval.contains, UIntInterval.range, UIntInterval.subConstUnsigned,
    UIntInterval.top, U64_MAX]
  decide


/-! ## Unsigned 64-Bit Logical Right-Shift Interval Soundness (`ROADMAP` Phase 2) -/

/-- Abstract unsigned logical right-shift `x >>> k` (`k : Nat`):
when `k < 64` and `lo ≤ hi ≤ U64_MAX`, logical right-shift is monotone (`⌊x / 2^k⌋`) and
safely maps `[lo, hi]` to `[lo >>> k, hi >>> k]`. When `k ≥ 64` (overshift / UB in C23 and
hardware shift masks) or any endpoint is `none`, widens conservatively to `UIntInterval.top`. -/
def UIntInterval.shrConstUnsigned (iv : UIntInterval) (k : Nat) : UIntInterval :=
  match iv.lo, iv.hi with
  | some lo, some hi =>
      if k < 64 ∧ lo ≤ hi ∧ hi ≤ U64_MAX then
        ⟨some (lo >>> k), some (hi >>> k)⟩
      else
        UIntInterval.top
  | _, _ => UIntInterval.top

/-- Pure-kernel bridge relating `BitVec 64` logical right-shift `x >>> k` to `Nat.shiftRight`. -/
theorem u64_ushiftRight_toNat (x : U64) (k : Nat) :
    (x >>> k).toNat = x.toNat >>> k := by
  simp [BitVec.toNat_ushiftRight]

/-- Soundness of `UIntInterval.shrConstUnsigned`: for every `x ∈ γ(iv)`,
`x >>> k ∈ γ(iv.shrConstUnsigned k)`. -/
theorem unsigned_shr_const_sound (iv : UIntInterval) (x : U64) (k : Nat)
    (hx : iv.contains x) :
    (iv.shrConstUnsigned k).contains (x >>> k) := by
  unfold UIntInterval.shrConstUnsigned
  cases hlo : iv.lo with
  | none => exact UIntInterval.top_contains _
  | some lo =>
    cases hhi : iv.hi with
    | none => exact UIntInterval.top_contains _
    | some hi =>
      by_cases hguard : k < 64 ∧ lo ≤ hi ∧ hi ≤ U64_MAX
      · simp only [hguard, UIntInterval.contains]
        have hx1 := hx.1
        have hx2 := hx.2
        simp only [hlo, hhi] at hx1 hx2
        rw [u64_ushiftRight_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_eq_div_pow]
        exact ⟨Nat.div_le_div_right hx1, Nat.div_le_div_right hx2⟩
      · simp only [hguard]
        exact UIntInterval.top_contains _

/-- Exact shifted interval characterization when `k < 64` and `lo ≤ hi ≤ U64_MAX`. -/
theorem unsigned_shr_const_exact_of_lt64 (lo hi k : Nat)
    (hk : k < 64) (hle : lo ≤ hi) (hmax : hi ≤ U64_MAX) :
    (UIntInterval.range lo hi).shrConstUnsigned k =
      UIntInterval.range (lo >>> k) (hi >>> k) := by
  simp [UIntInterval.shrConstUnsigned, UIntInterval.range, hk, hle, hmax]

/-- Conservative widening to `Top` whenever the shift count `k ≥ 64` (C23/hardware overshift). -/
theorem unsigned_shr_const_top_of_ge64 (lo hi k : Nat) (hge : 64 ≤ k) :
    (UIntInterval.range lo hi).shrConstUnsigned k = UIntInterval.top := by
  have hnot : ¬ (k < 64 ∧ lo ≤ hi ∧ hi ≤ U64_MAX) := by omega
  simp [UIntInterval.shrConstUnsigned, UIntInterval.range, hnot]

/-- Practical BCE corollary: if `x ∈ γ([lo, hi])` with `k < 64`, `lo ≤ hi ≤ U64_MAX`,
and `hi >>> k < len`, then `(x >>> k).toNat < len` (e.g., page/bucket index bounds elimination). -/
theorem unsigned_shr_pow2_bounds_elim (lo hi k len : Nat) (x : U64)
    (hk : k < 64) (hle : lo ≤ hi) (hmax : hi ≤ U64_MAX)
    (hx : (UIntInterval.range lo hi).contains x) (hhi : hi >>> k < len) :
    (x >>> k).toNat < len := by
  have hsound := unsigned_shr_const_sound (UIntInterval.range lo hi) x k hx
  rw [unsigned_shr_const_exact_of_lt64 lo hi k hk hle hmax] at hsound
  have hle_hi : (x >>> k).toNat ≤ hi >>> k := hsound.2
  omega

/-- Concrete overshift witness: although `BitVec.ushiftRight` evaluates `x >>> 64` to `0`,
C23/hardware overshift (`k ≥ 64`) is undefined/masked, so `shrConstUnsigned` MUST widen
`[0, 255] >>> 64` to `UIntInterval.top` rather than claiming a narrow zero bound. -/
theorem unsigned_shr_overshift_top_witness :
    let iv := UIntInterval.range 0 255
    iv.shrConstUnsigned 64 = UIntInterval.top ∧
    (BitVec.ofNat 64 255 >>> 64).toNat = 0 := by
  simp only [UIntInterval.shrConstUnsigned, UIntInterval.range, UIntInterval.top, U64_MAX]
  decide

end FermixFormal.Interval
