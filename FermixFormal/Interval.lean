/-!
# `FermixFormal.Interval` — Two's-complement `BitVec 64` (`-fwrapv`) interval soundness

Proves:
1. Bitwise mask narrowing `x &&& c ∈ [0, c]` for all `I64` `x` and `c ≥ 0` (ADR-13).
2. Abstract `Interval.bitAnd`, `|||`, and `^^^` soundness over `BitVec 64`.
3. Wrap-guarded addition soundness under `-fwrapv` (ADR-12) and a concrete counterexample
   witness showing that Stage-0's unbounded saturating addition (`interval.rs:85-95`) is unsound.
4. Dual-track `where` comparison verdict soundness (ADR-04).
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

end FermixFormal.Interval
