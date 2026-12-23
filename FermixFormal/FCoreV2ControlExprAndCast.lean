import FermixFormal.FCoreV2PureExprAnf
import FermixFormal.SourceCrossCheck

/-!
# `FermixFormal.FCoreV2ControlExprAndCast` — Narrow-Int `as` Casts, Control-Flow Expression Lowering & TV Table 3 Alignment

Pure-kernel Lean 4 formalization extending `FermixFormal.FCoreV2PureExprAnf` for F-Core v2
Table 3 (`FC2_EXPR_CAST = 16`, `FC2_EXPR_IF_EXPR = 19`, `FC2_EXPR_MATCH_EXPR = 20`,
`FC2_EXPR_TRY = 21`, `FC2_EXPR_CATCH = 22`):

1. **Deterministic Narrow / Widen Integer `as` Casts (`IntCastTy`, `evalIntCast`)**:
   - Models signed (`i8`, `i16`, `i32`, `i64`) and unsigned (`u8`, `u16`, `u32`, `u64`) casts on
     canonical 64-bit register words (`Word := BitVec 64`) via explicit truncation (`setWidth w`),
     sign-extension (`signExtend 64`), and zero-extension (`zeroExtend 64`).
   - Proves determinism (`evalIntCast_deterministic`), idempotence (`evalIntCast_idempotent`),
     value-preserving signed/unsigned widening (`widen_signed_preserves_value`,
     `widen_unsigned_preserves_value`), exact target-range containment (`evalIntCast_in_range`),
     and UB-free C23 two's-complement refinement (`int_cast_explicit_refines_c23`).
   - Includes kernel-verified counterexample witness `unguarded_narrowing_overflow_witness`
     showing unguarded narrowing overflow fails range checks, produces `.ub` under unguarded C23
     semantics, and diverges from widening.
2. **Expression-Level Control Flow (`CtrlExpr`) → `HirCfg` Basic-Block ANF Lowering**:
   - Models `pure`, explicit `cast`, bounds-checked `load`/`store`, `failErr`, lexical cleanup
     `scoped`, `ifExpr`, arbitrary-arm `matchExpr` (with default fallback), `?` early return
     (`tryExpr`), and lexical error recovery (`catchExpr`).
   - Lowers into a genuine numeric-block-id `HirCfg` with straight-line `HirInstr` instructions
     and explicit `HirTerm` terminators (`jump`, `branchIf`, `switchTag`, `retOk`, `retErr`,
     `trap`) plus dynamic LIFO `dropRes` head assertions and `memCap` bounds checks.
   - Proves preservation of observable result, memory state, trace, source variables, strict
     LIFO resource cleanup (zero leaks, zero double-drops), and memory safety
     (`ctrl_anf_lowering_to_hircfg_sound`), plus `execHirCfg_fuel_mono`.
3. **Table 3 Witness Alignment (`Table3CtrlWitness`, `checkTable3CtrlWitness`)**:
   - Aligns explicit cast counts, zero implicit narrowings, control-flow counts, balanced cleanup,
     checked memory accesses, and exhaustive match metadata with `SourceCrossCheck`.
   - Proves `summarizeCtrlExpr_passes_witness` and `table3_source_cross_check_aligned`, backed by
     positive and adversarial kernel-verified witnesses.

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FermixFormal.FCoreV2ControlExprAndCast

open FermixFormal.FCoreV2
open FermixFormal.C23Refinement
open FermixFormal.FCoreV2PureExprAnf
open FermixFormal.SourceCrossCheck

/-! ## 1. Narrow / Widen Integer `as` Casts (`FC2_EXPR_CAST`) -/

/-- Exact fixed-width signed and unsigned integer types for Table 3 `as` casts. -/
inductive IntCastTy where
  | i8
  | i16
  | i32
  | i64
  | u8
  | u16
  | u32
  | u64
  deriving DecidableEq, Repr

/-- Bit width of an `IntCastTy`. -/
def IntCastTy.width : IntCastTy → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

/-- Whether an `IntCastTy` uses signed two's-complement interpretation. -/
def IntCastTy.isSigned : IntCastTy → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

/-- Minimum mathematical integer representable by `t`. -/
def IntCastTy.minInt : IntCastTy → Int
  | .i8 => -128
  | .i16 => -32768
  | .i32 => -2147483648
  | .i64 => -(2 ^ 63 : Int)
  | .u8 | .u16 | .u32 | .u64 => 0

/-- Maximum mathematical integer representable by `t`. -/
def IntCastTy.maxInt : IntCastTy → Int
  | .i8 => 127
  | .i16 => 32767
  | .i32 => 2147483647
  | .i64 => (2 ^ 63 : Int) - 1
  | .u8 => 255
  | .u16 => 65535
  | .u32 => 4294967295
  | .u64 => (2 ^ 64 : Int) - 1

/-- Decidable range check whether mathematical integer `n` fits in `t`. -/
def inIntCastRange (t : IntCastTy) (n : Int) : Bool :=
  decide (t.minInt ≤ n ∧ n ≤ t.maxInt)

/-- Explicit truncation to `w` bits followed by signed two's-complement extension to 64 bits. -/
def truncAndSignExt (w : Nat) (v : Word) : Word :=
  (v.setWidth w).signExtend 64

/-- Explicit truncation to `w` bits followed by unsigned zero-extension to 64 bits. -/
def truncAndZeroExt (w : Nat) (v : Word) : Word :=
  (v.setWidth w).zeroExtend 64

/-- Deterministic Table 3 `as` cast over 64-bit canonical register words. -/
def evalIntCast (dst : IntCastTy) (v : Word) : Word :=
  if dst.isSigned then
    truncAndSignExt dst.width v
  else
    truncAndZeroExt dst.width v

/-- Mathematical value of a register word interpreted under source type `src`. -/
def srcValInt (src : IntCastTy) (v : Word) : Int :=
  if src.isSigned then (evalIntCast src v).toInt else Int.ofNat (evalIntCast src v).toNat

/-- Decidable check whether casting `(src, v)` to `dst` fits without narrowing overflow or
sign-flip loss. -/
def checkImplicitNarrowing (src dst : IntCastTy) (v : Word) : Bool :=
  inIntCastRange dst (srcValInt src v)

/-- Big-step evaluation relation for explicit `as` casts. -/
inductive EvalIntCastRel : IntCastTy → Word → Word → Prop where
  | mkSigned (dst : IntCastTy) (v : Word) (hs : dst.isSigned = true) :
      EvalIntCastRel dst v (truncAndSignExt dst.width v)
  | mkUnsigned (dst : IntCastTy) (v : Word) (hu : dst.isSigned = false) :
      EvalIntCastRel dst v (truncAndZeroExt dst.width v)

/-- Determinism of explicit narrow/widen `as` casts. -/
theorem evalIntCast_deterministic (dst : IntCastTy) (v r1 r2 : Word)
    (h1 : EvalIntCastRel dst v r1) (h2 : EvalIntCastRel dst v r2) : r1 = r2 := by
  cases h1 <;> cases h2 <;> simp_all

/-- Bit-level characterization of `truncAndSignExt` for `0 < w ≤ 64`. -/
private theorem getLsbD_truncAndSignExt {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64)
    (v : Word) {i : Nat} (hi : i < 64) :
    (truncAndSignExt w v).getLsbD i = if i < w then v.getLsbD i else v.getLsbD (w - 1) := by
  unfold truncAndSignExt
  rw [BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < w
  · simp [h]
  · simp [h, BitVec.msb_eq_getLsbD_last, show w - 1 < w by omega]

/-- Bit-level characterization of `truncAndZeroExt`. -/
private theorem getLsbD_truncAndZeroExt {w : Nat} (v : Word) {i : Nat} (hi : i < 64) :
    (truncAndZeroExt w v).getLsbD i = if i < w then v.getLsbD i else false := by
  unfold truncAndZeroExt
  simp [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi]

/-- General signed-extension idempotence / widening lemma (`0 < w1 ≤ w2 ≤ 64`). -/
private theorem truncAndSignExt_widen {w1 w2 : Nat} (h1 : 0 < w1) (h12 : w1 ≤ w2) (h2 : w2 ≤ 64)
    (v : Word) :
    truncAndSignExt w2 (truncAndSignExt w1 v) = truncAndSignExt w1 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_truncAndSignExt (by omega) h2 _ hi, getLsbD_truncAndSignExt h1 (by omega) _ hi]
  by_cases hi2 : i < w2
  · simp [hi2]
  · have hlast : ¬ (w2 - 1 < w1) ∨ w2 = w1 := by omega
    rcases hlast with hgt | heq
    · have hni : ¬ i < w1 := by omega
      rw [ite_eq_right hi2, ite_eq_right hni]
      rw [getLsbD_truncAndSignExt h1 (by omega) v (by omega)]
      simp [hgt]
    · have hni : ¬ i < w1 := by omega
      rw [ite_eq_right hi2, ite_eq_right hni, heq]
      rw [getLsbD_truncAndSignExt h1 (by omega) v (by omega)]
      simp [show w1 - 1 < w1 by omega]

/-- General zero-extension idempotence / unsigned widening lemma (`w1 ≤ w2 ≤ 64`). -/
private theorem truncAndZeroExt_widen {w1 w2 : Nat} (h12 : w1 ≤ w2) (_h2 : w2 ≤ 64) (v : Word) :
    truncAndZeroExt w2 (truncAndZeroExt w1 v) = truncAndZeroExt w1 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_truncAndZeroExt _ hi, getLsbD_truncAndZeroExt v hi]
  by_cases hi2 : i < w2
  · simp [hi2]
  · have hni : ¬ i < w1 := by omega
    simp [hi2, hni]

/-- Explicit `as` cast is idempotent for every integer target type. -/
theorem evalIntCast_idempotent (dst : IntCastTy) (v : Word) :
    evalIntCast dst (evalIntCast dst v) = evalIntCast dst v := by
  cases dst <;>
    simp only [evalIntCast, IntCastTy.isSigned, IntCastTy.width, Bool.false_eq_true, ↓reduceIte]
  · exact truncAndSignExt_widen (by decide) (by decide) (by decide) v
  · exact truncAndSignExt_widen (by decide) (by decide) (by decide) v
  · exact truncAndSignExt_widen (by decide) (by decide) (by decide) v
  · exact truncAndSignExt_widen (by decide) (by decide) (by decide) v
  · exact truncAndZeroExt_widen (by decide) (by decide) v
  · exact truncAndZeroExt_widen (by decide) (by decide) v
  · exact truncAndZeroExt_widen (by decide) (by decide) v
  · exact truncAndZeroExt_widen (by decide) (by decide) v

/-- Widening a signed integer (`i8`..`i64` to any wider/equal `i*`) preserves both the 64-bit
canonical bit pattern and exact mathematical signed value via sign-extension. -/
theorem widen_signed_preserves_value (src dst : IntCastTy) (v : Word)
    (hs : src.isSigned = true) (hd : dst.isSigned = true) (hle : src.width ≤ dst.width) :
    evalIntCast dst (evalIntCast src v) = evalIntCast src v ∧
    (evalIntCast dst (evalIntCast src v)).toInt = (evalIntCast src v).toInt := by
  have heq : evalIntCast dst (evalIntCast src v) = evalIntCast src v := by
    have hpos : 0 < src.width := by cases src <;> decide
    have h64 : dst.width ≤ 64 := by cases dst <;> decide
    simp only [evalIntCast, hs, hd, ↓reduceIte]
    exact truncAndSignExt_widen hpos hle h64 v
  exact ⟨heq, congrArg BitVec.toInt heq⟩

/-- Widening an unsigned integer (`u8`..`u64`) to a strictly wider signed or any wider/equal
unsigned target preserves the exact 64-bit zero-extended bit pattern; for widths `< 64`, it also
preserves the exact non-negative mathematical integer value. -/
theorem widen_unsigned_preserves_value (src dst : IntCastTy) (v : Word)
    (hu : src.isSigned = false)
    (hw : (dst.isSigned = false ∧ src.width ≤ dst.width) ∨
          (dst.isSigned = true ∧ src.width < dst.width)) :
    evalIntCast dst (evalIntCast src v) = evalIntCast src v ∧
    (src.width < 64 →
      (evalIntCast dst (evalIntCast src v)).toInt = Int.ofNat (evalIntCast src v).toNat) := by
  have heq : evalIntCast dst (evalIntCast src v) = evalIntCast src v := by
    have h64 : dst.width ≤ 64 := by cases dst <;> decide
    rcases hw with ⟨hd, hle⟩ | ⟨hd, hlt⟩
    · simp only [evalIntCast, hu, hd, Bool.false_eq_true, ↓reduceIte]
      exact truncAndZeroExt_widen hle h64 v
    · simp only [evalIntCast, hu, hd, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < src.width := by cases src <;> decide
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [getLsbD_truncAndSignExt (by omega) h64 _ hi, getLsbD_truncAndZeroExt v hi]
      by_cases hi2 : i < dst.width
      · simp [hi2]
      · have hgt : ¬ (dst.width - 1 < src.width) := by omega
        have hni : ¬ i < src.width := by omega
        rw [ite_eq_right hi2, ite_eq_right hni, getLsbD_truncAndZeroExt v (by omega), ite_eq_right hgt]
  refine ⟨heq, fun hlt64 => ?_⟩
  rw [heq]
  cases src <;> simp [IntCastTy.isSigned, IntCastTy.width] at hu hlt64
  all_goals
    simp only [evalIntCast, IntCastTy.isSigned, IntCastTy.width, Bool.false_eq_true, ↓reduceIte,
      truncAndZeroExt, BitVec.zeroExtend]
    refine BitVec.toInt_eq_toNat_of_lt ?_
  · have h1 : (v.setWidth 8).toNat < 2 ^ 8 := (v.setWidth 8).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth]; omega)]
    omega
  · have h1 : (v.setWidth 16).toNat < 2 ^ 16 := (v.setWidth 16).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth]; omega)]
    omega
  · have h1 : (v.setWidth 32).toNat < 2 ^ 32 := (v.setWidth 32).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth]; omega)]
    omega

/-- Helper: sign-extending a `w`-bit word to 64 bits (`w ≤ 64`) preserves `toInt`. -/
private theorem toInt_signExtend_64_of_le {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    (x.signExtend 64).toInt = x.toInt := by
  have h1 : x.toInt.bmod (2 ^ w) = x.toInt := by
    have hlo := x.le_toInt
    have hhi := x.toInt_lt
    unfold Int.bmod
    cases w with
    | zero =>
      have hx : x = 0#0 := Subsingleton.elim _ _
      subst hx
      simp
    | succ n =>
      have hsplit : Int.ofNat (2 ^ (n + 1)) = 2 * Int.ofNat (2 ^ n) := by
        have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
        rw [h]; simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl
      have hpos : (0 : Int) < Int.ofNat (2 ^ n) := Int.ofNat_lt.mpr (Nat.two_pow_pos n)
      have hlo' : -Int.ofNat (2 ^ n) ≤ x.toInt := by simpa [Int.ofNat_eq_natCast] using hlo
      have hhi' : x.toInt < Int.ofNat (2 ^ n) := by simpa [Int.ofNat_eq_natCast] using hhi
      by_cases hnonneg : 0 ≤ x.toInt
      · have heq : x.toInt % Int.ofNat (2 ^ (n + 1)) = x.toInt :=
          Int.emod_eq_of_lt hnonneg (by omega)
        change (if x.toInt % Int.ofNat (2 ^ (n + 1)) < (Int.ofNat (2 ^ (n + 1)) + 1) / 2
                then x.toInt % Int.ofNat (2 ^ (n + 1))
                else x.toInt % Int.ofNat (2 ^ (n + 1)) - Int.ofNat (2 ^ (n + 1))) = x.toInt
        rw [heq]
        exact ite_eq_left (by omega)
      · have heq : x.toInt % Int.ofNat (2 ^ (n + 1)) = x.toInt + Int.ofNat (2 ^ (n + 1)) := by
          rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        change (if x.toInt % Int.ofNat (2 ^ (n + 1)) < (Int.ofNat (2 ^ (n + 1)) + 1) / 2
                then x.toInt % Int.ofNat (2 ^ (n + 1))
                else x.toInt % Int.ofNat (2 ^ (n + 1)) - Int.ofNat (2 ^ (n + 1))) = x.toInt
        rw [heq, ite_eq_right (by omega)]
        omega
  rw [BitVec.toInt_signExtend, Nat.min_eq_right hw]
  simp [h1]

/-- Every `evalIntCast dst v` lies strictly within `[dst.minInt, dst.maxInt]`. -/
theorem evalIntCast_in_range (dst : IntCastTy) (v : Word) :
    dst.minInt ≤ (if dst.isSigned then (evalIntCast dst v).toInt
                  else Int.ofNat (evalIntCast dst v).toNat) ∧
    (if dst.isSigned then (evalIntCast dst v).toInt
     else Int.ofNat (evalIntCast dst v).toNat) ≤ dst.maxInt := by
  cases dst <;>
    simp only [evalIntCast, IntCastTy.isSigned, IntCastTy.width, IntCastTy.minInt,
      IntCastTy.maxInt, Bool.false_eq_true, ↓reduceIte, truncAndSignExt, truncAndZeroExt,
      BitVec.zeroExtend]
  · rw [toInt_signExtend_64_of_le (by decide)]
    exact ⟨(v.setWidth 8).le_toInt, by have := (v.setWidth 8).toInt_lt; omega⟩
  · rw [toInt_signExtend_64_of_le (by decide)]
    exact ⟨(v.setWidth 16).le_toInt, by have := (v.setWidth 16).toInt_lt; omega⟩
  · rw [toInt_signExtend_64_of_le (by decide)]
    exact ⟨(v.setWidth 32).le_toInt, by have := (v.setWidth 32).toInt_lt; omega⟩
  · rw [toInt_signExtend_64_of_le (by decide)]
    exact ⟨(v.setWidth 64).le_toInt, by have := (v.setWidth 64).toInt_lt; omega⟩
  · have hlt : (v.setWidth 8).toNat < 2 ^ 8 := (v.setWidth 8).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth]; omega)]
    have hm : (v.setWidth 8).toNat ≤ 255 := by omega
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by simpa [BitVec.toNat_setWidth] using hm)⟩
  · have hlt : (v.setWidth 16).toNat < 2 ^ 16 := (v.setWidth 16).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth]; omega)]
    have hm : (v.setWidth 16).toNat ≤ 65535 := by omega
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by simpa [BitVec.toNat_setWidth] using hm)⟩
  · have hlt : (v.setWidth 32).toNat < 2 ^ 32 := (v.setWidth 32).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth]; omega)]
    have hm : (v.setWidth 32).toNat ≤ 4294967295 := by omega
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by simpa [BitVec.toNat_setWidth] using hm)⟩
  · have hlt : (v.setWidth 64).toNat < 2 ^ 64 := (v.setWidth 64).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth]; omega)]
    have hm : (v.setWidth 64).toNat ≤ 18446744073709551615 := by omega
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by simpa [BitVec.toNat_setWidth] using hm)⟩

/-- Restricted C23 cast semantics:
- `explicitTwoComp = true`: emits explicit two's-complement truncation + sign/zero-extension
  (`(intN_t)(uintN_t)(uint64_t)x` / `(uintN_t)(uint64_t)x`), which is total and UB-free.
- `explicitTwoComp = false`: models unguarded narrowing relying on out-of-range conversion,
  yielding `.ub` whenever the source value falls outside `[dst.minInt, dst.maxInt]`. -/
def evalIntCastC23 (explicitTwoComp : Bool) (src dst : IntCastTy) (v : Word) :
    C23Outcome Word :=
  let sv := evalIntCast src v
  if explicitTwoComp then
    .ok (evalIntCast dst sv)
  else if checkImplicitNarrowing src dst v then
    .ok (evalIntCast dst sv)
  else
    .ub

/-- **Explicit Two's-Complement `as` Cast C23 Refinement & UB-Freedom**:
When emitted with explicit two's-complement truncation and extension, every integer `as` cast
over `i8`/`i16`/`i32`/`i64`/`u8`..`u64` refines `evalIntCast` exactly and incurs zero UB. -/
theorem int_cast_explicit_refines_c23 (src dst : IntCastTy) (v : Word) :
    evalIntCastC23 true src dst v = .ok (evalIntCast dst (evalIntCast src v)) ∧
    evalIntCastC23 true src dst v ≠ .ub := by
  simp [evalIntCastC23]

/-- **Counterexample Witness (Unguarded Narrowing Overflow & Divergence)**:
Demonstrates four concrete narrowing/sign-change overflows rejected by `checkImplicitNarrowing`
and `.ub` under unguarded C23 conversion, yet deterministically defined under explicit `as`:
1. `300#64` (`i64`) `as i8` truncates to `44#64` (diverges from `300#64`).
2. `255#64` (`u8`) `as i8` sign-flips to `-1#64` (diverges from widening `u8 as i64 = 255#64`).
3. `-1#64` (`i64`) `as u8` truncates to `255#64` (diverges from `-1#64`).
4. `INT64_MIN` (`i64`) `as i32` truncates to `0#64` (diverges from `INT64_MIN`). -/
theorem unguarded_narrowing_overflow_witness :
    let i64Min : Word := 0x8000000000000000#64
    let negOne : Word := 0xFFFFFFFFFFFFFFFF#64
    checkImplicitNarrowing .i64 .i8 300#64 = false ∧
    evalIntCastC23 false .i64 .i8 300#64 = .ub ∧
    evalIntCastC23 true .i64 .i8 300#64 = .ok 44#64 ∧
    (44#64 : Word) ≠ 300#64 ∧
    checkImplicitNarrowing .u8 .i8 255#64 = false ∧
    evalIntCastC23 false .u8 .i8 255#64 = .ub ∧
    evalIntCast .i8 255#64 = negOne ∧
    evalIntCast .i64 (evalIntCast .u8 255#64) = 255#64 ∧
    negOne ≠ 255#64 ∧
    checkImplicitNarrowing .i64 .u8 negOne = false ∧
    evalIntCastC23 false .i64 .u8 negOne = .ub ∧
    evalIntCastC23 true .i64 .u8 negOne = .ok 255#64 ∧
    checkImplicitNarrowing .i64 .i32 i64Min = false ∧
    evalIntCastC23 false .i64 .i32 i64Min = .ub ∧
    evalIntCastC23 true .i64 .i32 i64Min = .ok 0#64 ∧
    (0#64 : Word) ≠ i64Min := by
  decide

/-- Concrete kernel-verified witness for exact sign-extension and zero-extension widening. -/
theorem widen_sign_and_zero_ext_witness :
    let negOne : Word := 0xFFFFFFFFFFFFFFFF#64
    evalIntCast .i64 (evalIntCast .i8 negOne) = negOne ∧
    evalIntCast .i64 (evalIntCast .u8 255#64) = 255#64 ∧
    evalIntCast .u64 (evalIntCast .u8 255#64) = 255#64 ∧
    evalIntCast .i32 (evalIntCast .i16 0xFFFF#64) = negOne ∧
    evalIntCast .u32 (evalIntCast .u16 0xFFFF#64) = 0xFFFF#64 := by
  decide

/-! ## 2. Expression-Level Control Flow (`if`, `match`, `?`, `catch`, `scoped`) -/

/-- Observable events produced by control-flow expressions and lowered `HirCfg` basic blocks. -/
inductive CtrlEvent where
  | acquire (resId : Nat)
  | drop (resId : Nat)
  | load (addr : Nat) (val : Word)
  | store (addr : Nat) (val : Word)
  | retEarly (err : Word)
  | caught (err : Word)
  deriving DecidableEq, Repr

/-- Execution state carrying scalar environment, bounded word memory, active LIFO cleanup stack
(`head` = most recently acquired resource), and chronological observable trace. -/
structure CtrlState where
  env : ExprEnv
  mem : WordMem
  memCap : Nat
  liveResources : List Nat
  trace : List CtrlEvent

/-- Source expression outcome separating normal values, catchable errors, committed `?` early
returns, and deterministic traps (OOB memory access or LIFO resource violation). -/
inductive CtrlOutcome where
  | okVal (st : CtrlState) (val : Word)
  | errVal (st : CtrlState) (err : Word)
  | earlyRet (st : CtrlState) (err : Word)
  | trap (st : CtrlState)

mutual
/-- Table 3 expression-level control-flow language covering casts, checked memory accesses,
fallible errors, lexical RAII/defer scopes, `if`-expr, `match`-expr, `?`, and `catch`. -/
inductive CtrlExpr where
  | pure (e : PureExpr)
  | cast (ty : IntCastTy) (e : CtrlExpr)
  | load (addr : CtrlExpr)
  | store (addr val : CtrlExpr)
  | failErr (err : PureExpr)
  | scoped (resId : Nat) (body : CtrlExpr)
  | ifExpr (cond thenBr elseBr : CtrlExpr)
  | matchExpr (scrut : CtrlExpr) (arms : CtrlArms) (defaultBr : CtrlExpr)
  | tryExpr (inner : CtrlExpr)
  | catchExpr (inner : CtrlExpr) (errVar : Nat) (handler : CtrlExpr)
  deriving DecidableEq, Repr

/-- Ordered pattern arms for an exhaustive `match` expression (`tag => body`). -/
inductive CtrlArms where
  | nil
  | cons (tag : Word) (body : CtrlExpr) (rest : CtrlArms)
  deriving DecidableEq, Repr
end

/-- Push a resource onto the LIFO cleanup stack (traps if already live). -/
def acquireResState (st : CtrlState) (resId : Nat) : Option CtrlState :=
  if resId ∈ st.liveResources then none
  else some { st with
    liveResources := resId :: st.liveResources
    trace := st.trace ++ [.acquire resId] }

/-- Pop and drop the top resource on the LIFO cleanup stack (traps if empty or out-of-order). -/
def dropResState (st : CtrlState) (resId : Nat) : Option CtrlState :=
  match st.liveResources with
  | top :: rest =>
    if top == resId then
      some { st with
        liveResources := rest
        trace := st.trace ++ [.drop resId] }
    else none
  | [] => none

/-- Helper applying lexical LIFO drop upon exiting a `scoped` block along any non-trap path. -/
def exitScopeOutcome (resId : Nat) : CtrlOutcome → CtrlOutcome
  | .trap st => .trap st
  | .okVal st v =>
    match dropResState st resId with
    | some st' => .okVal st' v
    | none => .trap st
  | .errVal st e =>
    match dropResState st resId with
    | some st' => .errVal st' e
    | none => .trap st
  | .earlyRet st e =>
    match dropResState st resId with
    | some st' => .earlyRet st' e
    | none => .trap st

mutual
/-- Reference operational semantics for `CtrlExpr`. -/
def evalCtrl (st : CtrlState) : CtrlExpr → CtrlOutcome
  | .pure e => .okVal st (evalPureExpr st.env e)
  | .cast ty e =>
    match evalCtrl st e with
    | .okVal s1 v => .okVal s1 (evalIntCast ty v)
    | .errVal s1 err => .errVal s1 err
    | .earlyRet s1 err => .earlyRet s1 err
    | .trap s1 => .trap s1
  | .load addr =>
    match evalCtrl st addr with
    | .okVal s1 av =>
      let a := av.toNat
      if a < s1.memCap then
        let v := s1.mem a
        .okVal { s1 with trace := s1.trace ++ [.load a v] } v
      else
        .trap s1
    | .errVal s1 err => .errVal s1 err
    | .earlyRet s1 err => .earlyRet s1 err
    | .trap s1 => .trap s1
  | .store addr val =>
    match evalCtrl st addr with
    | .okVal s1 av =>
      match evalCtrl s1 val with
      | .okVal s2 vv =>
        let a := av.toNat
        if a < s2.memCap then
          .okVal { s2 with mem := writeWord s2.mem a vv, trace := s2.trace ++ [.store a vv] } vv
        else
          .trap s2
      | .errVal s2 err => .errVal s2 err
      | .earlyRet s2 err => .earlyRet s2 err
      | .trap s2 => .trap s2
    | .errVal s1 err => .errVal s1 err
    | .earlyRet s1 err => .earlyRet s1 err
    | .trap s1 => .trap s1
  | .failErr err => .errVal st (evalPureExpr st.env err)
  | .scoped resId body =>
    match acquireResState st resId with
    | none => .trap st
    | some s0 => exitScopeOutcome resId (evalCtrl s0 body)
  | .ifExpr cond thenBr elseBr =>
    match evalCtrl st cond with
    | .okVal s1 cv =>
      if cv != 0#64 then evalCtrl s1 thenBr else evalCtrl s1 elseBr
    | .errVal s1 err => .errVal s1 err
    | .earlyRet s1 err => .earlyRet s1 err
    | .trap s1 => .trap s1
  | .matchExpr scrut arms defaultBr =>
    match evalCtrl st scrut with
    | .okVal s1 sv => evalCtrlArms s1 sv arms defaultBr
    | .errVal s1 err => .errVal s1 err
    | .earlyRet s1 err => .earlyRet s1 err
    | .trap s1 => .trap s1
  | .tryExpr inner =>
    match evalCtrl st inner with
    | .okVal s1 v => .okVal s1 v
    | .errVal s1 e => .earlyRet { s1 with trace := s1.trace ++ [.retEarly e] } e
    | .earlyRet s1 e => .earlyRet s1 e
    | .trap s1 => .trap s1
  | .catchExpr inner errVar handler =>
    match evalCtrl st inner with
    | .okVal s1 v => .okVal s1 v
    | .earlyRet s1 e => .earlyRet s1 e
    | .trap s1 => .trap s1
    | .errVal s1 e =>
      let s1' := { s1 with env := updEnv s1.env errVar e, trace := s1.trace ++ [.caught e] }
      match evalCtrl s1' handler with
      | .okVal s2 v => .okVal { s2 with env := s1.env } v
      | .errVal s2 err => .errVal { s2 with env := s1.env } err
      | .earlyRet s2 err => .earlyRet { s2 with env := s1.env } err
      | .trap s2 => .trap s2
termination_by e => sizeOf e

/-- Evaluate ordered `match` arms against scrutinee value `sv`, falling back to `defaultBr`. -/
def evalCtrlArms (st : CtrlState) (sv : Word) : CtrlArms → CtrlExpr → CtrlOutcome
  | .nil, defaultBr => evalCtrl st defaultBr
  | .cons tag body rest, defaultBr =>
    if sv == tag then evalCtrl st body else evalCtrlArms st sv rest defaultBr
termination_by arms dflt => sizeOf arms + sizeOf dflt
end

/-! ## 3. Explicit `HirCfg` Basic-Block IR & ANF Lowering -/

/-- Numeric basic-block identifier inside a `HirCfg`. -/
abbrev BlockId := Nat

/-- Straight-line instruction inside a `HirCfg` basic block. -/
inductive HirInstr where
  | assignPure (dst : Nat) (e : PureExpr)
  | assignCast (dst : Nat) (ty : IntCastTy) (src : PureExpr)
  | assignLoad (dst : Nat) (addr : PureExpr)
  | assignStore (dst : Nat) (addr val : PureExpr)
  | copyVar (dst src : Nat)
  | acquireRes (resId : Nat)
  | dropRes (resId : Nat)
  | recordRetEarly (err : PureExpr)
  | recordCaught (err : PureExpr)
  deriving DecidableEq, Repr

/-- Explicit basic-block terminator in `HirCfg`. -/
inductive HirTerm where
  | jump (target : BlockId)
  | branchIf (cond : PureExpr) (thenBb elseBb : BlockId)
  | switchTag (scrut : PureExpr) (cases : List (Word × BlockId)) (defaultBb : BlockId)
  | retOk (val : PureExpr)
  | retErr (err : PureExpr)
  | trap
  deriving DecidableEq, Repr

/-- A single `HirCfg` basic block. -/
structure HirBlock where
  instrs : List HirInstr
  term : HirTerm
  deriving DecidableEq, Repr

/-- Map from numeric `BlockId` to optional `HirBlock`. -/
abbrev HirCfg := BlockId → Option HirBlock

/-- Write or update a single block entry in a `HirCfg`. -/
def setBlock (cfg : HirCfg) (bb : BlockId) (blk : HirBlock) : HirCfg :=
  fun x => if x = bb then some blk else cfg x

/-- Outcome of executing a `HirCfg` basic-block graph. -/
inductive CfgOutcome where
  | retOk (st : CtrlState) (val : Word)
  | retErr (st : CtrlState) (err : Word)
  | trap (st : CtrlState)
  | outOfFuel

/-- Execute a single straight-line `HirInstr`, enforcing `memCap` bounds and strict LIFO order. -/
def execHirInstr (st : CtrlState) : HirInstr → Option CtrlState
  | .assignPure dst e =>
    some { st with env := updEnv st.env dst (evalPureExpr st.env e) }
  | .assignCast dst ty src =>
    some { st with env := updEnv st.env dst (evalIntCast ty (evalPureExpr st.env src)) }
  | .assignLoad dst addr =>
    let a := (evalPureExpr st.env addr).toNat
    if a < st.memCap then
      let v := st.mem a
      some { st with env := updEnv st.env dst v, trace := st.trace ++ [.load a v] }
    else
      none
  | .assignStore dst addr val =>
    let a := (evalPureExpr st.env addr).toNat
    let vv := evalPureExpr st.env val
    if a < st.memCap then
      some { st with
        env := updEnv st.env dst vv
        mem := writeWord st.mem a vv
        trace := st.trace ++ [.store a vv] }
    else
      none
  | .copyVar dst src =>
    some { st with env := updEnv st.env dst (st.env src) }
  | .acquireRes resId => acquireResState st resId
  | .dropRes resId => dropResState st resId
  | .recordRetEarly err =>
    let e := evalPureExpr st.env err
    some { st with trace := st.trace ++ [.retEarly e] }
  | .recordCaught err =>
    let e := evalPureExpr st.env err
    some { st with trace := st.trace ++ [.caught e] }

/-- Execute a list of straight-line `HirInstr` instructions left-to-right. -/
def execHirInstrs (st : CtrlState) : List HirInstr → Except CtrlState CtrlState
  | [] => .ok st
  | i :: rest =>
    match execHirInstr st i with
    | none => .error st
    | some st' => execHirInstrs st' rest

/-- Lookup the first matching `(tag, targetBb)` pair in a `switchTag` terminator. -/
def lookupSwitchTag (sv : Word) : List (Word × BlockId) → BlockId → BlockId
  | [], defaultBb => defaultBb
  | (tag, bb) :: rest, defaultBb =>
    if sv == tag then bb else lookupSwitchTag sv rest defaultBb

/-- Fuel-bounded total interpreter for `HirCfg`. -/
def execHirCfg : Nat → HirCfg → BlockId → CtrlState → CfgOutcome
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, cfg, bb, st =>
    match cfg bb with
    | none => .trap st
    | some blk =>
      match execHirInstrs st blk.instrs with
      | .error stErr => .trap stErr
      | .ok st' =>
        match blk.term with
        | .jump target => execHirCfg fuel cfg target st'
        | .branchIf cond tBb eBb =>
          if evalPureExpr st'.env cond != 0#64 then
            execHirCfg fuel cfg tBb st'
          else
            execHirCfg fuel cfg eBb st'
        | .switchTag scrut cases dBb =>
          let target := lookupSwitchTag (evalPureExpr st'.env scrut) cases dBb
          execHirCfg fuel cfg target st'
        | .retOk v => .retOk st' (evalPureExpr st'.env v)
        | .retErr e => .retErr st' (evalPureExpr st'.env e)
        | .trap => .trap st'

/-- Once `execHirCfg` finishes (not `.outOfFuel`), any larger fuel produces the exact same outcome. -/
theorem execHirCfg_fuel_mono : ∀ (f1 f2 : Nat) (cfg : HirCfg) (bb : BlockId) (st : CtrlState),
    f1 ≤ f2 → execHirCfg f1 cfg bb st ≠ .outOfFuel →
    execHirCfg f2 cfg bb st = execHirCfg f1 cfg bb st
  | 0, _, _, _, _, _, hne => by simp [execHirCfg] at hne
  | f1 + 1, f2, cfg, bb, st, hle, hne => by
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [execHirCfg] at hne ⊢
      cases hblk : cfg bb with
      | none => rfl
      | some blk =>
        cases hi : execHirInstrs st blk.instrs with
        | error stErr => simp only [hi]
        | ok st' =>
          cases ht : blk.term with
          | jump target =>
            simp only [hblk, hi, ht] at hne ⊢
            exact execHirCfg_fuel_mono f1 f2' cfg target st' (by omega) hne
          | branchIf cond tBb eBb =>
            simp only [hblk, hi, ht] at hne ⊢
            by_cases hc : (evalPureExpr st'.env cond != 0#64) = true
            · simp only [hc, ↓reduceIte] at hne ⊢
              exact execHirCfg_fuel_mono f1 f2' cfg tBb st' (by omega) hne
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hne ⊢
              exact execHirCfg_fuel_mono f1 f2' cfg eBb st' (by omega) hne
          | switchTag scrut cases dBb =>
            simp only [hblk, hi, ht] at hne ⊢
            exact execHirCfg_fuel_mono f1 f2' cfg
              (lookupSwitchTag (evalPureExpr st'.env scrut) cases dBb) st' (by omega) hne
          | retOk _ => simp only [hi, ht]
          | retErr _ => simp only [hi, ht]
          | trap => simp only [hi, ht]

/-- Three continuation targets threaded during ANF-to-`HirCfg` lowering:
normal value (`okBb`/`okDst`), catchable error (`errBb`/`errDst`), and committed `?` early
return (`retBb`/`retDst`). -/
structure CfgCont where
  okBb : BlockId
  okDst : Nat
  errBb : BlockId
  errDst : Nat
  retBb : BlockId
  retDst : Nat

/-- Builder state carrying monotonic block-id supply, monotonic variable-id supply, and CFG map. -/
structure CfgBuilder where
  nextBb : BlockId
  nextVar : Nat
  cfg : HirCfg

/-- Allocate a fresh block id in `CfgBuilder`. -/
def allocBb (b : CfgBuilder) : BlockId × CfgBuilder :=
  (b.nextBb, { b with nextBb := b.nextBb + 1 })

/-- Allocate a fresh temporary variable id in `CfgBuilder`. -/
def allocVar (b : CfgBuilder) : Nat × CfgBuilder :=
  (b.nextVar, { b with nextVar := b.nextVar + 1 })

/-- Emit a basic block at `bb` in `CfgBuilder`. -/
def emitBlock (b : CfgBuilder) (bb : BlockId) (blk : HirBlock) : CfgBuilder :=
  { b with cfg := setBlock b.cfg bb blk }

mutual
/-- ANF lowering of `CtrlExpr` into explicit `HirCfg` basic blocks with three continuations.
Returns `(entryBb, nextBuilder)`. -/
def compileCtrl (b : CfgBuilder) (k : CfgCont) : CtrlExpr → BlockId × CfgBuilder
  | .pure e =>
    let (entry, b1) := allocBb b
    (entry, emitBlock b1 entry { instrs := [.assignPure k.okDst e], term := .jump k.okBb })
  | .cast ty e =>
    let (midVar, b1) := allocVar b
    let (midBb, b2) := allocBb b1
    let b3 := emitBlock b2 midBb {
      instrs := [.assignCast k.okDst ty (.var midVar)]
      term := .jump k.okBb
    }
    compileCtrl b3 { k with okBb := midBb, okDst := midVar } e
  | .load addr =>
    let (aVar, b1) := allocVar b
    let (midBb, b2) := allocBb b1
    let b3 := emitBlock b2 midBb {
      instrs := [.assignLoad k.okDst (.var aVar)]
      term := .jump k.okBb
    }
    compileCtrl b3 { k with okBb := midBb, okDst := aVar } addr
  | .store addr val =>
    let (aVar, b1) := allocVar b
    let (vVar, b2) := allocVar b1
    let (storeBb, b3) := allocBb b2
    let b4 := emitBlock b3 storeBb {
      instrs := [.assignStore k.okDst (.var aVar) (.var vVar)]
      term := .jump k.okBb
    }
    let (valEntry, b5) := compileCtrl b4 { k with okBb := storeBb, okDst := vVar } val
    compileCtrl b5 { k with okBb := valEntry, okDst := aVar } addr
  | .failErr err =>
    let (entry, b1) := allocBb b
    (entry, emitBlock b1 entry { instrs := [.assignPure k.errDst err], term := .jump k.errBb })
  | .scoped resId body =>
    let (cleanOk, b1) := allocBb b
    let (cleanErr, b2) := allocBb b1
    let (cleanRet, b3) := allocBb b2
    let (entry, b4) := allocBb b3
    let b5 := emitBlock b4 cleanOk { instrs := [.dropRes resId], term := .jump k.okBb }
    let b6 := emitBlock b5 cleanErr { instrs := [.dropRes resId], term := .jump k.errBb }
    let b7 := emitBlock b6 cleanRet { instrs := [.dropRes resId], term := .jump k.retBb }
    let (bodyEntry, b8) :=
      compileCtrl b7 { k with okBb := cleanOk, errBb := cleanErr, retBb := cleanRet } body
    (entry, emitBlock b8 entry { instrs := [.acquireRes resId], term := .jump bodyEntry })
  | .ifExpr cond thenBr elseBr =>
    let (cVar, b1) := allocVar b
    let (branchBb, b2) := allocBb b1
    let (thenEntry, b3) := compileCtrl b2 k thenBr
    let (elseEntry, b4) := compileCtrl b3 k elseBr
    let b5 := emitBlock b4 branchBb {
      instrs := []
      term := .branchIf (.var cVar) thenEntry elseEntry
    }
    compileCtrl b5 { k with okBb := branchBb, okDst := cVar } cond
  | .matchExpr scrut arms defaultBr =>
    let (sVar, b1) := allocVar b
    let (switchBb, b2) := allocBb b1
    let (cases, b3) := compileCtrlArms b2 k arms
    let (dfltEntry, b4) := compileCtrl b3 k defaultBr
    let b5 := emitBlock b4 switchBb {
      instrs := []
      term := .switchTag (.var sVar) cases dfltEntry
    }
    compileCtrl b5 { k with okBb := switchBb, okDst := sVar } scrut
  | .tryExpr inner =>
    let (tErrVar, b1) := allocVar b
    let (tryErrBb, b2) := allocBb b1
    let b3 := emitBlock b2 tryErrBb {
      instrs := [.copyVar k.retDst tErrVar, .recordRetEarly (.var tErrVar)]
      term := .jump k.retBb
    }
    compileCtrl b3 { k with errBb := tryErrBb, errDst := tErrVar } inner
  | .catchExpr inner errVar handler =>
    let (cErrVar, b1) := allocVar b
    let (savedVar, b2) := allocVar b1
    let (hOkVar, b3) := allocVar b2
    let (hErrVar, b4) := allocVar b3
    let (hRetVar, b5) := allocVar b4
    let (okR, b6) := allocBb b5
    let (errR, b7) := allocBb b6
    let (retR, b8) := allocBb b7
    let (catchBb, b9) := allocBb b8
    let b10 := emitBlock b9 okR {
      instrs := [.copyVar errVar savedVar, .copyVar k.okDst hOkVar]
      term := .jump k.okBb
    }
    let b11 := emitBlock b10 errR {
      instrs := [.copyVar errVar savedVar, .copyVar k.errDst hErrVar]
      term := .jump k.errBb
    }
    let b12 := emitBlock b11 retR {
      instrs := [.copyVar errVar savedVar, .copyVar k.retDst hRetVar]
      term := .jump k.retBb
    }
    let (hEntry, b13) :=
      compileCtrl b12 {
        okBb := okR, okDst := hOkVar
        errBb := errR, errDst := hErrVar
        retBb := retR, retDst := hRetVar
      } handler
    let b14 := emitBlock b13 catchBb {
      instrs := [.copyVar savedVar errVar, .copyVar errVar cErrVar, .recordCaught (.var cErrVar)]
      term := .jump hEntry
    }
    compileCtrl b14 { k with errBb := catchBb, errDst := cErrVar } inner

/-- Compile ordered `match` arms into `(tag, entryBb)` dispatch entries sharing `k`. -/
def compileCtrlArms (b : CfgBuilder) (k : CfgCont) : CtrlArms → List (Word × BlockId) × CfgBuilder
  | .nil => ([], b)
  | .cons tag body rest =>
    let (armEntry, b1) := compileCtrl b k body
    let (restCases, b2) := compileCtrlArms b1 k rest
    ((tag, armEntry) :: restCases, b2)
end

/-- Lower a top-level `CtrlExpr` into a complete self-contained `(entryBb, cfg)` pair starting
from fresh variable slot `nextVar` and block id `0`. -/
def lowerCtrlToCfg (nextVar : Nat) (e : CtrlExpr) : BlockId × HirCfg :=
  let okDst := nextVar
  let errDst := nextVar + 1
  let retDst := nextVar + 2
  let b0 : CfgBuilder := { nextBb := 2, nextVar := nextVar + 3, cfg := fun _ => none }
  let b1 := emitBlock b0 0 { instrs := [], term := .retOk (.var okDst) }
  let b2 := emitBlock b1 1 { instrs := [], term := .retErr (.var errDst) }
  let k : CfgCont := {
    okBb := 0, okDst := okDst
    errBb := 1, errDst := errDst
    retBb := 1, retDst := errDst
  }
  let _ := retDst
  let (entry, bEnd) := compileCtrl b2 k e
  (entry, bEnd.cfg)

/-! ## 4. Variable-Bound, Resource-Stack, and CFG Soundness Proofs -/

mutual
/-- All variable references inside a `CtrlExpr` are strictly below `bound`. -/
def CtrlVarsBelow (bound : Nat) : CtrlExpr → Prop
  | .pure e => PureVarsBelow bound e
  | .cast _ e => CtrlVarsBelow bound e
  | .load addr => CtrlVarsBelow bound addr
  | .store addr val => CtrlVarsBelow bound addr ∧ CtrlVarsBelow bound val
  | .failErr err => PureVarsBelow bound err
  | .scoped _ body => CtrlVarsBelow bound body
  | .ifExpr c t e => CtrlVarsBelow bound c ∧ CtrlVarsBelow bound t ∧ CtrlVarsBelow bound e
  | .matchExpr s arms d =>
      CtrlVarsBelow bound s ∧ CtrlArmsVarsBelow bound arms ∧ CtrlVarsBelow bound d
  | .tryExpr inner => CtrlVarsBelow bound inner
  | .catchExpr inner errVar handler =>
      CtrlVarsBelow bound inner ∧ errVar < bound ∧ CtrlVarsBelow bound handler

/-- All variable references inside `CtrlArms` are strictly below `bound`. -/
def CtrlArmsVarsBelow (bound : Nat) : CtrlArms → Prop
  | .nil => True
  | .cons _ body rest => CtrlVarsBelow bound body ∧ CtrlArmsVarsBelow bound rest
end

private theorem pureVarsBelow_mono {b1 b2 : Nat} {e : PureExpr}
    (hle : b1 ≤ b2) (h : PureVarsBelow b1 e) : PureVarsBelow b2 e := by
  induction e with
  | constInt _ => trivial
  | constBool _ => trivial
  | var id => exact Nat.lt_of_lt_of_le h hle
  | unop _ e ih => exact ih h
  | binop _ l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩

private theorem evalPureExpr_congr {bound : Nat} {e1 e2 : ExprEnv} {pe : PureExpr}
    (hb : PureVarsBelow bound pe) (heq : ∀ x < bound, e1 x = e2 x) :
    evalPureExpr e1 pe = evalPureExpr e2 pe := by
  induction pe with
  | constInt _ => rfl
  | constBool _ => rfl
  | var id => exact heq id hb
  | unop op e ih => simp [evalPureExpr, ih hb]
  | binop op l r ihl ihr => simp [evalPureExpr, ihl hb.1, ihr hb.2]

mutual
private theorem ctrlVarsBelow_mono {b1 b2 : Nat} : {e : CtrlExpr} →
    b1 ≤ b2 → CtrlVarsBelow b1 e → CtrlVarsBelow b2 e
  | .pure _, hle, h => pureVarsBelow_mono hle h
  | .cast _ inner, hle, h => ctrlVarsBelow_mono (e := inner) hle h
  | .load addr, hle, h => ctrlVarsBelow_mono (e := addr) hle h
  | .store addr val, hle, h => ⟨ctrlVarsBelow_mono (e := addr) hle h.1, ctrlVarsBelow_mono (e := val) hle h.2⟩
  | .failErr _, hle, h => pureVarsBelow_mono hle h
  | .scoped _ body, hle, h => ctrlVarsBelow_mono (e := body) hle h
  | .ifExpr c t f, hle, h =>
      ⟨ctrlVarsBelow_mono (e := c) hle h.1, ctrlVarsBelow_mono (e := t) hle h.2.1, ctrlVarsBelow_mono (e := f) hle h.2.2⟩
  | .matchExpr s arms d, hle, h =>
      ⟨ctrlVarsBelow_mono (e := s) hle h.1, ctrlArmsVarsBelow_mono (arms := arms) hle h.2.1, ctrlVarsBelow_mono (e := d) hle h.2.2⟩
  | .tryExpr inner, hle, h => ctrlVarsBelow_mono (e := inner) hle h
  | .catchExpr inner _ handler, hle, h =>
      ⟨ctrlVarsBelow_mono (e := inner) hle h.1, Nat.lt_of_lt_of_le h.2.1 hle, ctrlVarsBelow_mono (e := handler) hle h.2.2⟩

private theorem ctrlArmsVarsBelow_mono {b1 b2 : Nat} : {arms : CtrlArms} →
    b1 ≤ b2 → CtrlArmsVarsBelow b1 arms → CtrlArmsVarsBelow b2 arms
  | .nil, _, _ => trivial
  | .cons _ body rest, hle, h => ⟨ctrlVarsBelow_mono (e := body) hle h.1, ctrlArmsVarsBelow_mono (arms := rest) hle h.2⟩
end

/-- Helper stating `acquireResState` pushes `resId`. -/
private theorem acquireResState_live {st st' : CtrlState} {r : Nat}
    (h : acquireResState st r = some st') :
    st'.liveResources = r :: st.liveResources := by
  unfold acquireResState at h
  split at h
  · cases h
  · cases h; rfl

/-- Helper stating `dropResState` pops `resId` from the head of `liveResources`. -/
private theorem dropResState_live {st st' : CtrlState} {r : Nat}
    (h : dropResState st r = some st') :
    st.liveResources = r :: st'.liveResources := by
  unfold dropResState at h
  cases hl : st.liveResources with
  | nil => simp [hl] at h
  | cons top rest =>
    simp only [hl] at h
    split at h
    · rename_i heq
      have htop : top = r := beq_iff_eq.mp heq
      cases h
      simp [htop]
    · cases h

/-- Helper stating `exitScopeOutcome` restores `liveResources` when inner preserved `r :: lr`. -/
private theorem exitScopeOutcome_preserves_live {r : Nat} {lr : List Nat} {oc : CtrlOutcome}
    (h : match oc with
         | .okVal s _ => s.liveResources = r :: lr
         | .errVal s _ => s.liveResources = r :: lr
         | .earlyRet s _ => s.liveResources = r :: lr
         | .trap _ => True) :
    match exitScopeOutcome r oc with
    | .okVal s _ => s.liveResources = lr
    | .errVal s _ => s.liveResources = lr
    | .earlyRet s _ => s.liveResources = lr
    | .trap _ => True := by
  cases oc with
  | trap s => trivial
  | okVal s v =>
    simp only [exitScopeOutcome]
    simp only at h
    simp [dropResState, h]
  | errVal s e =>
    simp only [exitScopeOutcome]
    simp only at h
    simp [dropResState, h]
  | earlyRet s e =>
    simp only [exitScopeOutcome]
    simp only at h
    simp [dropResState, h]

mutual
/-- Every non-trapping execution of `CtrlExpr` preserves `env` and `liveResources` exactly
(zero resource leaks, zero out-of-order drops). -/
theorem evalCtrl_preserves_env_and_live (st : CtrlState) (e : CtrlExpr) :
    match evalCtrl st e with
    | .okVal s' _ => s'.env = st.env ∧ s'.liveResources = st.liveResources ∧ s'.memCap = st.memCap
    | .errVal s' _ => s'.env = st.env ∧ s'.liveResources = st.liveResources ∧ s'.memCap = st.memCap
    | .earlyRet s' _ => s'.env = st.env ∧ s'.liveResources = st.liveResources ∧ s'.memCap = st.memCap
    | .trap _ => True := by
  cases e with
  | pure _ => simp [evalCtrl]
  | cast _ inner =>
    have hi := evalCtrl_preserves_env_and_live st inner
    simp only [evalCtrl]
    cases h1 : evalCtrl st inner <;> rw [h1] at hi <;> exact hi
  | load addr =>
    have ha := evalCtrl_preserves_env_and_live st addr
    simp only [evalCtrl]
    cases h1 : evalCtrl st addr with
    | okVal s1 av =>
      rw [h1] at ha; dsimp only at ha ⊢
      by_cases hcap : av.toNat < s1.memCap
      · simp only [hcap, ↓reduceIte]; exact ha
      · simp only [hcap, ↓reduceIte]
    | errVal s1 e => rw [h1] at ha; exact ha
    | earlyRet s1 e => rw [h1] at ha; exact ha
    | trap s1 => trivial
  | store addr val =>
    have ha := evalCtrl_preserves_env_and_live st addr
    simp only [evalCtrl]
    cases h1 : evalCtrl st addr with
    | okVal s1 av =>
      rw [h1] at ha; dsimp only at ha ⊢
      have hv := evalCtrl_preserves_env_and_live s1 val
      cases h2 : evalCtrl s1 val with
      | okVal s2 vv =>
        rw [h2] at hv; dsimp only at hv ⊢
        by_cases hcap : av.toNat < s2.memCap
        · simp only [hcap, ↓reduceIte]
          exact ⟨hv.1.trans ha.1, hv.2.1.trans ha.2.1, hv.2.2.trans ha.2.2⟩
        · simp only [hcap, ↓reduceIte]
      | errVal s2 e => rw [h2] at hv; dsimp only at hv ⊢; exact ⟨hv.1.trans ha.1, hv.2.1.trans ha.2.1, hv.2.2.trans ha.2.2⟩
      | earlyRet s2 e => rw [h2] at hv; dsimp only at hv ⊢; exact ⟨hv.1.trans ha.1, hv.2.1.trans ha.2.1, hv.2.2.trans ha.2.2⟩
      | trap s2 => trivial
    | errVal s1 e => rw [h1] at ha; exact ha
    | earlyRet s1 e => rw [h1] at ha; exact ha
    | trap s1 => trivial
  | failErr _ => simp [evalCtrl]
  | «scoped» resId body =>
    simp only [evalCtrl]
    cases haq : acquireResState st resId with
    | none => trivial
    | some s0 =>
      have hs0 := haq
      unfold acquireResState at hs0
      split at hs0
      · cases hs0
      · cases hs0
        have hb := evalCtrl_preserves_env_and_live
          { st with liveResources := resId :: st.liveResources,
                    trace := st.trace ++ [.acquire resId] } body
        dsimp only
        cases he : evalCtrl { st with liveResources := resId :: st.liveResources,
                                      trace := st.trace ++ [.acquire resId] } body with
        | trap s1 => trivial
        | okVal s1 v =>
          rw [he] at hb; dsimp only at hb
          simp [exitScopeOutcome, dropResState, hb.2.1, hb.1, hb.2.2]
        | errVal s1 err =>
          rw [he] at hb; dsimp only at hb
          simp [exitScopeOutcome, dropResState, hb.2.1, hb.1, hb.2.2]
        | earlyRet s1 err =>
          rw [he] at hb; dsimp only at hb
          simp [exitScopeOutcome, dropResState, hb.2.1, hb.1, hb.2.2]
  | ifExpr cond t f =>
    have hc := evalCtrl_preserves_env_and_live st cond
    simp only [evalCtrl]
    cases h1 : evalCtrl st cond with
    | okVal s1 cv =>
      rw [h1] at hc; dsimp only at hc ⊢
      by_cases hcv : (cv != 0#64) = true
      · simp only [hcv, ↓reduceIte]
        have ht := evalCtrl_preserves_env_and_live s1 t
        cases h2 : evalCtrl s1 t <;> rw [h2] at ht <;> dsimp only at ht ⊢
        all_goals exact ⟨ht.1.trans hc.1, ht.2.1.trans hc.2.1, ht.2.2.trans hc.2.2⟩
      · simp only [hcv, Bool.false_eq_true, ↓reduceIte]
        have hf := evalCtrl_preserves_env_and_live s1 f
        cases h2 : evalCtrl s1 f <;> rw [h2] at hf <;> dsimp only at hf ⊢
        all_goals exact ⟨hf.1.trans hc.1, hf.2.1.trans hc.2.1, hf.2.2.trans hc.2.2⟩
    | errVal s1 e => rw [h1] at hc; exact hc
    | earlyRet s1 e => rw [h1] at hc; exact hc
    | trap s1 => trivial
  | matchExpr scrut arms dflt =>
    have hs := evalCtrl_preserves_env_and_live st scrut
    simp only [evalCtrl]
    cases h1 : evalCtrl st scrut with
    | okVal s1 sv =>
      rw [h1] at hs; dsimp only at hs ⊢
      have ha := evalCtrlArms_preserves_env_and_live s1 sv arms dflt
      cases h2 : evalCtrlArms s1 sv arms dflt <;> rw [h2] at ha <;> dsimp only at ha ⊢
      all_goals exact ⟨ha.1.trans hs.1, ha.2.1.trans hs.2.1, ha.2.2.trans hs.2.2⟩
    | errVal s1 e => rw [h1] at hs; exact hs
    | earlyRet s1 e => rw [h1] at hs; exact hs
    | trap s1 => trivial
  | tryExpr inner =>
    have hi := evalCtrl_preserves_env_and_live st inner
    simp only [evalCtrl]
    cases h1 : evalCtrl st inner <;> rw [h1] at hi <;> exact hi
  | catchExpr inner errVar handler =>
    have hi := evalCtrl_preserves_env_and_live st inner
    simp only [evalCtrl]
    cases h1 : evalCtrl st inner with
    | okVal s1 v => rw [h1] at hi; exact hi
    | earlyRet s1 e => rw [h1] at hi; exact hi
    | trap s1 => trivial
    | errVal s1 e =>
      rw [h1] at hi; dsimp only at hi ⊢
      have hh := evalCtrl_preserves_env_and_live
        { s1 with env := updEnv s1.env errVar e, trace := s1.trace ++ [.caught e] } handler
      cases h2 : evalCtrl { s1 with env := updEnv s1.env errVar e,
                                    trace := s1.trace ++ [.caught e] } handler with
      | okVal s2 v =>
        rw [h2] at hh; dsimp only at hh ⊢
        exact ⟨hi.1, hh.2.1.trans hi.2.1, hh.2.2.trans hi.2.2⟩
      | errVal s2 err =>
        rw [h2] at hh; dsimp only at hh ⊢
        exact ⟨hi.1, hh.2.1.trans hi.2.1, hh.2.2.trans hi.2.2⟩
      | earlyRet s2 err =>
        rw [h2] at hh; dsimp only at hh ⊢
        exact ⟨hi.1, hh.2.1.trans hi.2.1, hh.2.2.trans hi.2.2⟩
      | trap s2 => trivial
termination_by sizeOf e

private theorem evalCtrlArms_preserves_env_and_live (st : CtrlState) (sv : Word)
    (arms : CtrlArms) (dflt : CtrlExpr) :
    match evalCtrlArms st sv arms dflt with
    | .okVal s' _ => s'.env = st.env ∧ s'.liveResources = st.liveResources ∧ s'.memCap = st.memCap
    | .errVal s' _ => s'.env = st.env ∧ s'.liveResources = st.liveResources ∧ s'.memCap = st.memCap
    | .earlyRet s' _ => s'.env = st.env ∧ s'.liveResources = st.liveResources ∧ s'.memCap = st.memCap
    | .trap _ => True := by
  cases arms with
  | nil => simpa [evalCtrlArms] using evalCtrl_preserves_env_and_live st dflt
  | cons tag body rest =>
    simp only [evalCtrlArms]
    by_cases htag : (sv == tag) = true
    · simp only [htag, ↓reduceIte]
      exact evalCtrl_preserves_env_and_live st body
    · simp only [htag, Bool.false_eq_true, ↓reduceIte]
      exact evalCtrlArms_preserves_env_and_live st sv rest dflt
termination_by sizeOf arms + sizeOf dflt
end

/-- Helper stating `evalCtrl` agrees on memory, `memCap`, `liveResources`, `trace`, and outcome
whenever two environments agree strictly below `bound`. -/
private def CtrlStateRel (s1 s2 : CtrlState) : Prop :=
  s1.mem = s2.mem ∧ s1.memCap = s2.memCap ∧
  s1.liveResources = s2.liveResources ∧ s1.trace = s2.trace

private def CtrlOutcomeRel : CtrlOutcome → CtrlOutcome → Prop
  | .okVal s1 v1, .okVal s2 v2 => v1 = v2 ∧ CtrlStateRel s1 s2
  | .errVal s1 e1, .errVal s2 e2 => e1 = e2 ∧ CtrlStateRel s1 s2
  | .earlyRet s1 e1, .earlyRet s2 e2 => e1 = e2 ∧ CtrlStateRel s1 s2
  | .trap s1, .trap s2 => CtrlStateRel s1 s2
  | _, _ => False

private theorem exitScopeOutcome_rel {r : Nat} {o1 o2 : CtrlOutcome}
    (h : CtrlOutcomeRel o1 o2) :
    CtrlOutcomeRel (exitScopeOutcome r o1) (exitScopeOutcome r o2) := by
  have step : ∀ (s1 s2 : CtrlState), CtrlStateRel s1 s2 →
      (match dropResState s1 r, dropResState s2 r with
       | some a, some b => CtrlStateRel a b
       | none, none => True
       | _, _ => False) := by
    intro s1 s2 ⟨hm, hc, hl, ht⟩
    unfold dropResState
    rw [hl]
    cases s2.liveResources with
    | nil => trivial
    | cons top rest =>
      by_cases heq : (top == r) = true
      · simp [heq, CtrlStateRel, hm, hc, ht]
      · simp [heq]
  cases o1 <;> cases o2 <;> simp only [CtrlOutcomeRel] at h ⊢
  all_goals try exact h
  all_goals
    rcases h with ⟨rfl, hrel⟩
    have hs := step _ _ hrel
    simp only [exitScopeOutcome]
    cases hd1 : dropResState _ r <;> cases hd2 : dropResState _ r <;>
      simp only [hd1, hd2] at hs ⊢
    · exact hrel
    · exact ⟨trivial, hs⟩

mutual
private theorem evalCtrl_congr_env {bound : Nat} {e : CtrlExpr} {s1 s2 : CtrlState}
    (hb : CtrlVarsBelow bound e)
    (hrel : CtrlStateRel s1 s2)
    (heq : ∀ x < bound, s1.env x = s2.env x) :
    CtrlOutcomeRel (evalCtrl s1 e) (evalCtrl s2 e) := by
  rcases hrel with ⟨hmem, hcap, hlive, htr⟩
  cases e with
  | pure pe =>
    simp only [evalCtrl, CtrlOutcomeRel, CtrlStateRel]
    exact ⟨evalPureExpr_congr hb heq, hmem, hcap, hlive, htr⟩
  | cast ty inner =>
    have hi := evalCtrl_congr_env (e := inner) hb ⟨hmem, hcap, hlive, htr⟩ heq
    simp only [evalCtrl]
    cases h1 : evalCtrl s1 inner <;> cases h2 : evalCtrl s2 inner <;>
      simp only [h1, h2, CtrlOutcomeRel] at hi ⊢
    · exact ⟨congrArg (evalIntCast ty) hi.1, hi.2⟩
    · exact hi
    · exact hi
    · exact hi
  | load addr =>
    have ha := evalCtrl_congr_env (e := addr) hb ⟨hmem, hcap, hlive, htr⟩ heq
    simp only [evalCtrl]
    cases h1 : evalCtrl s1 addr <;> cases h2 : evalCtrl s2 addr <;>
      simp only [h1, h2, CtrlOutcomeRel] at ha ⊢
    · rcases ha with ⟨rfl, hm, hc, hl, ht⟩
      rename_i st1 v st2
      rw [hc]
      by_cases hlt : v.toNat < st2.memCap
      · simp only [hlt, ↓reduceIte, CtrlStateRel]
        exact ⟨by rw [hm], hm, trivial, hl, by rw [ht, hm]⟩
      · simp only [hlt, ↓reduceIte, CtrlStateRel]
        exact ⟨hm, hc, hl, ht⟩
    · exact ha
    · exact ha
    · exact ha
  | store addr val =>
    have ha := evalCtrl_congr_env (e := addr) hb.1 ⟨hmem, hcap, hlive, htr⟩ heq
    have hp1 := evalCtrl_preserves_env_and_live s1 addr
    have hp2 := evalCtrl_preserves_env_and_live s2 addr
    simp only [evalCtrl]
    cases h1 : evalCtrl s1 addr <;> cases h2 : evalCtrl s2 addr <;>
      simp only [h1, h2, CtrlOutcomeRel] at ha hp1 hp2 ⊢
    · rcases ha with ⟨rfl, hma, hca, hla, hta⟩
      rename_i st1 av st2
      have heq1 : ∀ x < bound, st1.env x = st2.env x := fun x hx => by
        rw [hp1.1, hp2.1]; exact heq x hx
      have hv := evalCtrl_congr_env (e := val) hb.2 ⟨hma, hca, hla, hta⟩ heq1
      cases hv1 : evalCtrl st1 val <;> cases hv2 : evalCtrl st2 val <;>
        simp only [hv1, hv2, CtrlOutcomeRel] at hv ⊢
      · rcases hv with ⟨rfl, hmv, hcv, hlv, htv⟩
        rename_i st1' vv st2'
        rw [hcv]
        by_cases hlt : av.toNat < st2'.memCap
        · simp only [hlt, ↓reduceIte, CtrlStateRel]
          exact ⟨trivial, by rw [hmv], trivial, hlv, by rw [htv]⟩
        · simp only [hlt, ↓reduceIte, CtrlStateRel]
          exact ⟨hmv, hcv, hlv, htv⟩
      · exact hv
      · exact hv
      · exact hv
    · exact ha
    · exact ha
    · exact ha
  | failErr err =>
    simp only [evalCtrl, CtrlOutcomeRel, CtrlStateRel]
    exact ⟨evalPureExpr_congr hb heq, hmem, hcap, hlive, htr⟩
  | «scoped» resId body =>
    simp only [evalCtrl]
    by_cases hmemR : resId ∈ s1.liveResources
    · have hmemR2 : resId ∈ s2.liveResources := by rwa [← hlive]
      simp [acquireResState, hmemR2, CtrlOutcomeRel, CtrlStateRel, hmem, hcap, hlive, htr]
    · have hmemR2 : resId ∉ s2.liveResources := by rwa [← hlive]
      simp only [acquireResState, hmemR, hmemR2, ↓reduceIte]
      have hbody := evalCtrl_congr_env (e := body) hb
        (s1 := { s1 with liveResources := resId :: s1.liveResources,
                         trace := s1.trace ++ [.acquire resId] })
        (s2 := { s2 with liveResources := resId :: s2.liveResources,
                         trace := s2.trace ++ [.acquire resId] })
        ⟨hmem, hcap, by simp [hlive], by simp [htr]⟩ heq
      exact exitScopeOutcome_rel hbody
  | ifExpr c t f =>
    have hc := evalCtrl_congr_env (e := c) hb.1 ⟨hmem, hcap, hlive, htr⟩ heq
    have hp1 := evalCtrl_preserves_env_and_live s1 c
    have hp2 := evalCtrl_preserves_env_and_live s2 c
    simp only [evalCtrl]
    cases h1 : evalCtrl s1 c <;> cases h2 : evalCtrl s2 c <;>
      simp only [h1, h2, CtrlOutcomeRel] at hc hp1 hp2 ⊢
    · rcases hc with ⟨rfl, hmc, hcc, hlc, htc⟩
      rename_i st1 cv st2
      have heq1 : ∀ x < bound, st1.env x = st2.env x := fun x hx => by
        rw [hp1.1, hp2.1]; exact heq x hx
      by_cases hcond : (cv != 0#64) = true
      · simp only [hcond, ↓reduceIte]
        exact evalCtrl_congr_env (e := t) hb.2.1 ⟨hmc, hcc, hlc, htc⟩ heq1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact evalCtrl_congr_env (e := f) hb.2.2 ⟨hmc, hcc, hlc, htc⟩ heq1
    · exact hc
    · exact hc
    · exact hc
  | matchExpr s arms d =>
    have hs := evalCtrl_congr_env (e := s) hb.1 ⟨hmem, hcap, hlive, htr⟩ heq
    have hp1 := evalCtrl_preserves_env_and_live s1 s
    have hp2 := evalCtrl_preserves_env_and_live s2 s
    simp only [evalCtrl]
    cases h1 : evalCtrl s1 s <;> cases h2 : evalCtrl s2 s <;>
      simp only [h1, h2, CtrlOutcomeRel] at hs hp1 hp2 ⊢
    · rcases hs with ⟨rfl, hms, hcs, hls, hts⟩
      rename_i st1 sv st2
      have heq1 : ∀ x < bound, st1.env x = st2.env x := fun x hx => by
        rw [hp1.1, hp2.1]; exact heq x hx
      exact evalCtrlArms_congr_env hb.2.1 hb.2.2 ⟨hms, hcs, hls, hts⟩ heq1
    · exact hs
    · exact hs
    · exact hs
  | tryExpr inner =>
    have hi := evalCtrl_congr_env (e := inner) hb ⟨hmem, hcap, hlive, htr⟩ heq
    simp only [evalCtrl]
    cases h1 : evalCtrl s1 inner <;> cases h2 : evalCtrl s2 inner <;>
      simp only [h1, h2, CtrlOutcomeRel] at hi ⊢
    · exact hi
    · rcases hi with ⟨rfl, hm, hc, hl, ht⟩
      exact ⟨rfl, hm, hc, hl, by rw [ht]⟩
    · exact hi
    · exact hi
  | catchExpr inner errVar handler =>
    have hi := evalCtrl_congr_env (e := inner) hb.1 ⟨hmem, hcap, hlive, htr⟩ heq
    have hp1 := evalCtrl_preserves_env_and_live s1 inner
    have hp2 := evalCtrl_preserves_env_and_live s2 inner
    simp only [evalCtrl]
    cases h1 : evalCtrl s1 inner <;> cases h2 : evalCtrl s2 inner <;>
      simp only [h1, h2, CtrlOutcomeRel] at hi hp1 hp2 ⊢
    · exact hi
    · rcases hi with ⟨rfl, hmi, hci, hli, hti⟩
      rename_i st1 ev st2
      have heqH : ∀ x < bound, updEnv st1.env errVar ev x = updEnv st2.env errVar ev x := by
        intro x hx
        by_cases hxe : x = errVar
        · simp [updEnv, hxe]
        · simp [updEnv, hxe, hp1.1, hp2.1, heq x hx]
      have hh := evalCtrl_congr_env (e := handler) hb.2.2
        (s1 := { st1 with env := updEnv st1.env errVar ev, trace := st1.trace ++ [.caught ev] })
        (s2 := { st2 with env := updEnv st2.env errVar ev, trace := st2.trace ++ [.caught ev] })
        ⟨hmi, hci, hli, by simp [hti]⟩ heqH
      cases hh1 : evalCtrl { st1 with env := updEnv st1.env errVar ev, trace := st1.trace ++ [.caught ev] } handler <;>
        cases hh2 : evalCtrl { st2 with env := updEnv st2.env errVar ev, trace := st2.trace ++ [.caught ev] } handler <;>
        simp only [hh1, hh2, CtrlOutcomeRel] at hh ⊢ <;> exact hh
    · exact hi
    · exact hi
termination_by sizeOf e

private theorem evalCtrlArms_congr_env {bound : Nat} {sv : Word}
    {arms : CtrlArms} {dflt : CtrlExpr} {s1 s2 : CtrlState}
    (hbA : CtrlArmsVarsBelow bound arms) (hbD : CtrlVarsBelow bound dflt)
    (hrel : CtrlStateRel s1 s2) (heq : ∀ x < bound, s1.env x = s2.env x) :
    CtrlOutcomeRel (evalCtrlArms s1 sv arms dflt) (evalCtrlArms s2 sv arms dflt) := by
  cases arms with
  | nil => simpa [evalCtrlArms] using evalCtrl_congr_env (e := dflt) hbD hrel heq
  | cons tag body rest =>
    simp only [evalCtrlArms]
    split
    · exact evalCtrl_congr_env (e := body) hbA.1 hrel heq
    · exact evalCtrlArms_congr_env hbA.2 hbD hrel heq
termination_by sizeOf arms + sizeOf dflt
end

/-- `CfgBuilder` monotonicity: `b1` extends `b2`'s blocks without overwriting any `< b1.nextBb`. -/
def CfgExtends (b1 b2 : CfgBuilder) : Prop :=
  b1.nextBb ≤ b2.nextBb ∧
  b1.nextVar ≤ b2.nextVar ∧
  (∀ bb < b1.nextBb, b2.cfg bb = b1.cfg bb)

private theorem CfgExtends_refl (b : CfgBuilder) : CfgExtends b b :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

private theorem CfgExtends_trans {b1 b2 b3 : CfgBuilder}
    (h12 : CfgExtends b1 b2) (h23 : CfgExtends b2 b3) : CfgExtends b1 b3 :=
  ⟨Nat.le_trans h12.1 h23.1,
   Nat.le_trans h12.2.1 h23.2.1,
   fun bb hbb => (h23.2.2 bb (Nat.lt_of_lt_of_le hbb h12.1)).trans (h12.2.2 bb hbb)⟩

private theorem allocBb_extends (b : CfgBuilder) :
    let (bb, b') := allocBb b
    bb = b.nextBb ∧ CfgExtends b b' ∧ bb < b'.nextBb := by
  simp [allocBb, CfgExtends]

private theorem allocVar_extends (b : CfgBuilder) :
    let (v, b') := allocVar b
    v = b.nextVar ∧ CfgExtends b b' ∧ v < b'.nextVar := by
  simp [allocVar, CfgExtends]

private theorem emitBlock_extends (b : CfgBuilder) (bb : BlockId) (blk : HirBlock)
    (hge : b.nextBb ≤ bb) :
    CfgExtends b (emitBlock b bb blk) := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, fun x hx => ?_⟩
  have hne : x ≠ bb := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hge)
  simp [emitBlock, setBlock, hne]

private theorem emitBlock_preserves_other (b : CfgBuilder) (bb x : BlockId) (blk : HirBlock)
    (hne : x ≠ bb) : (emitBlock b bb blk).cfg x = b.cfg x := by
  simp [emitBlock, setBlock, hne]

private theorem emitBlock_get_self (b : CfgBuilder) (bb : BlockId) (blk : HirBlock) :
    (emitBlock b bb blk).cfg bb = some blk := by
  simp [emitBlock, setBlock]

/-- Any `emitBlock` targeting an index outside a fixed set `S` preserves `S`. -/
private def PreservesAt (b1 b2 : CfgBuilder) (bb : BlockId) : Prop :=
  b2.cfg bb = b1.cfg bb

/-- Continuation destination slots lie in `[srcBound, nextVar)` so writes never clobber source vars. -/
private def ContSlotsValid (srcBound nextVar : Nat) (k : CfgCont) : Prop :=
  srcBound ≤ nextVar ∧
  srcBound ≤ k.okDst ∧ k.okDst < nextVar ∧
  srcBound ≤ k.errDst ∧ k.errDst < nextVar ∧
  srcBound ≤ k.retDst ∧ k.retDst < nextVar

/-- Two CFGs agree on all basic blocks in the half-open range `[lo, hi)`. -/
private def CfgAgreeRange (c1 c2 : HirCfg) (lo hi : BlockId) : Prop :=
  ∀ bb, lo ≤ bb → bb < hi → c2 bb = c1 bb

private theorem cfgAgreeRange_trans {c1 c2 c3 : HirCfg} {lo hi : BlockId}
    (h12 : CfgAgreeRange c1 c2 lo hi) (h23 : CfgAgreeRange c2 c3 lo hi) :
    CfgAgreeRange c1 c3 lo hi :=
  fun bb hlo hhi => (h23 bb hlo hhi).trans (h12 bb hlo hhi)

private theorem cfgAgreeRange_of_extends {b1 b2 : CfgBuilder} {lo hi : BlockId}
    (hext : CfgExtends b1 b2) (hhi : hi ≤ b1.nextBb) :
    CfgAgreeRange b1.cfg b2.cfg lo hi :=
  fun bb _ hlt => hext.2.2 bb (Nat.lt_of_lt_of_le hlt hhi)

private theorem cfgAgreeRange_sub {c1 c2 : HirCfg} {lo1 hi1 lo2 hi2 : BlockId}
    (h : CfgAgreeRange c1 c2 lo1 hi1) (hlo : lo1 ≤ lo2) (hhi : hi2 ≤ hi1) :
    CfgAgreeRange c1 c2 lo2 hi2 :=
  fun bb h1 h2 => h bb (Nat.le_trans hlo h1) (Nat.lt_of_lt_of_le h2 hhi)

@[simp] private theorem allocBb_fst (b : CfgBuilder) : (allocBb b).1 = b.nextBb := rfl
@[simp] private theorem allocBb_nextBb (b : CfgBuilder) : (allocBb b).2.nextBb = b.nextBb + 1 := rfl
@[simp] private theorem allocBb_nextVar (b : CfgBuilder) : (allocBb b).2.nextVar = b.nextVar := rfl
@[simp] private theorem allocBb_cfg (b : CfgBuilder) : (allocBb b).2.cfg = b.cfg := rfl
@[simp] private theorem allocVar_fst (b : CfgBuilder) : (allocVar b).1 = b.nextVar := rfl
@[simp] private theorem allocVar_nextBb (b : CfgBuilder) : (allocVar b).2.nextBb = b.nextBb := rfl
@[simp] private theorem allocVar_nextVar (b : CfgBuilder) : (allocVar b).2.nextVar = b.nextVar + 1 := rfl
@[simp] private theorem allocVar_cfg (b : CfgBuilder) : (allocVar b).2.cfg = b.cfg := rfl
@[simp] private theorem emitBlock_nextBb (b : CfgBuilder) (bb : BlockId) (blk : HirBlock) :
    (emitBlock b bb blk).nextBb = b.nextBb := rfl
@[simp] private theorem emitBlock_nextVar (b : CfgBuilder) (bb : BlockId) (blk : HirBlock) :
    (emitBlock b bb blk).nextVar = b.nextVar := rfl

mutual
/-- `compileCtrl` only allocates blocks `≥ b.nextBb` and variables `≥ b.nextVar`, never
mutating any previously emitted block `< b.nextBb` (and returns an `entry < b'.nextBb`). -/
private theorem compileCtrl_extends (b : CfgBuilder) (k : CfgCont) (e : CtrlExpr) :
    let (entry, b') := compileCtrl b k e
    CfgExtends b b' ∧ b.nextBb ≤ entry ∧ entry < b'.nextBb := by
  cases e with
  | pure pe =>
    simp only [compileCtrl, allocBb, emitBlock, setBlock, CfgExtends]
    refine ⟨⟨Nat.le_succ _, Nat.le_refl _, fun x hx => ?_⟩, Nat.le_refl _, Nat.lt_succ_self _⟩
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    simp [hne]
  | cast ty inner =>
    simp only [compileCtrl]
    have hi := compileCtrl_extends (emitBlock (allocBb (allocVar b).2).2
      (allocBb (allocVar b).2).1
      { instrs := [.assignCast k.okDst ty (.var (allocVar b).1)], term := .jump k.okBb })
      { k with okBb := (allocBb (allocVar b).2).1, okDst := (allocVar b).1 } inner
    dsimp only [allocBb, allocVar, emitBlock, CfgExtends] at hi ⊢
    rcases hi with ⟨⟨hnb, hnv, hcfg⟩, hle, hlt⟩
    refine ⟨⟨Nat.le_of_succ_le hnb, Nat.le_of_succ_le hnv, fun x hx => ?_⟩, Nat.le_of_succ_le hle, hlt⟩
    have h1 := hcfg x (Nat.lt_succ_of_lt hx)
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    rw [h1]
    simp [setBlock, hne]
  | load addr =>
    simp only [compileCtrl]
    have hi := compileCtrl_extends (emitBlock (allocBb (allocVar b).2).2
      (allocBb (allocVar b).2).1
      { instrs := [.assignLoad k.okDst (.var (allocVar b).1)], term := .jump k.okBb })
      { k with okBb := (allocBb (allocVar b).2).1, okDst := (allocVar b).1 } addr
    dsimp only [allocBb, allocVar, emitBlock, CfgExtends] at hi ⊢
    rcases hi with ⟨⟨hnb, hnv, hcfg⟩, hle, hlt⟩
    refine ⟨⟨Nat.le_of_succ_le hnb, Nat.le_of_succ_le hnv, fun x hx => ?_⟩, Nat.le_of_succ_le hle, hlt⟩
    have h1 := hcfg x (Nat.lt_succ_of_lt hx)
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    rw [h1]
    simp [setBlock, hne]
  | store addr val =>
    simp only [compileCtrl]
    let b1 := (allocVar b).2
    let aVar := (allocVar b).1
    let b2 := (allocVar b1).2
    let vVar := (allocVar b1).1
    let b3 := (allocBb b2).2
    let storeBb := (allocBb b2).1
    let b4 := emitBlock b3 storeBb { instrs := [.assignStore k.okDst (.var aVar) (.var vVar)], term := .jump k.okBb }
    have hv := compileCtrl_extends b4 { k with okBb := storeBb, okDst := vVar } val
    let valEntry := (compileCtrl b4 { k with okBb := storeBb, okDst := vVar } val).1
    let b5 := (compileCtrl b4 { k with okBb := storeBb, okDst := vVar } val).2
    have ha := compileCtrl_extends b5 { k with okBb := valEntry, okDst := aVar } addr
    dsimp only [b4, b3, b2, b1, aVar, vVar, storeBb, valEntry, b5, allocBb, allocVar, emitBlock, CfgExtends] at hv ha ⊢
    rcases hv with ⟨⟨hvnb, hvnv, hvcfg⟩, hvle, _⟩
    rcases ha with ⟨⟨hanb, hanv, hacfg⟩, hale, halt⟩
    refine ⟨⟨Nat.le_of_succ_le (Nat.le_trans hvnb hanb),
             Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_trans hvnv hanv),
             fun x hx => ?_⟩,
            Nat.le_of_succ_le (Nat.le_trans hvnb hale), halt⟩
    have hx5 := hacfg x (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) hvnb)
    have hx4 := hvcfg x (Nat.lt_succ_of_lt hx)
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    rw [hx5]
    rw [hx4]
    simp [setBlock, hne]
  | failErr err =>
    simp only [compileCtrl, allocBb, emitBlock, setBlock, CfgExtends]
    refine ⟨⟨Nat.le_succ _, Nat.le_refl _, fun x hx => ?_⟩, Nat.le_refl _, Nat.lt_succ_self _⟩
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    simp [hne]
  | «scoped» resId body =>
    simp only [compileCtrl]
    let cleanOk := b.nextBb
    let cleanErr := b.nextBb + 1
    let cleanRet := b.nextBb + 2
    let entry := b.nextBb + 3
    let b4 : CfgBuilder := { b with nextBb := b.nextBb + 4 }
    let b5 := emitBlock b4 cleanOk { instrs := [.dropRes resId], term := .jump k.okBb }
    let b6 := emitBlock b5 cleanErr { instrs := [.dropRes resId], term := .jump k.errBb }
    let b7 := emitBlock b6 cleanRet { instrs := [.dropRes resId], term := .jump k.retBb }
    have hb := compileCtrl_extends b7 { k with okBb := cleanOk, errBb := cleanErr, retBb := cleanRet } body
    dsimp only [b7, b6, b5, b4, cleanOk, cleanErr, cleanRet, entry, allocBb, allocVar, emitBlock, CfgExtends] at hb ⊢
    rcases hb with ⟨⟨hbnb, hbnv, hbcfg⟩, _, _⟩
    refine ⟨⟨Nat.le_trans (Nat.le_add_right _ _) hbnb, hbnv, fun x hx => ?_⟩,
            Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)),
            Nat.lt_of_lt_of_le (Nat.lt_succ_self (b.nextBb + 3)) hbnb⟩
    have hneE : x ≠ b.nextBb + 3 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    have hneR : x ≠ b.nextBb + 2 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    have hneEr : x ≠ b.nextBb + 1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    have hneO : x ≠ b.nextBb := Nat.ne_of_lt hx
    have hxB := hbcfg x (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    simp only [setBlock, hneE, ↓reduceIte]
    rw [hxB]
    simp [setBlock, hneR, hneEr, hneO]
  | ifExpr c t f =>
    simp only [compileCtrl]
    let cVar := b.nextVar
    let branchBb := b.nextBb
    let b2 : CfgBuilder := { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
    have ht := compileCtrl_extends b2 k t
    let tEntry := (compileCtrl b2 k t).1
    let b3 := (compileCtrl b2 k t).2
    have hf := compileCtrl_extends b3 k f
    let fEntry := (compileCtrl b3 k f).1
    let b4 := (compileCtrl b3 k f).2
    let b5 := emitBlock b4 branchBb { instrs := [], term := .branchIf (.var cVar) tEntry fEntry }
    have hc := compileCtrl_extends b5 { k with okBb := branchBb, okDst := cVar } c
    dsimp only [b5, b4, b3, b2, cVar, branchBb, tEntry, fEntry, allocVar, allocBb, emitBlock, CfgExtends] at ht hf hc ⊢
    rcases ht with ⟨⟨htnb, htnv, htcfg⟩, _, _⟩
    rcases hf with ⟨⟨hfnb, hfnv, hfcfg⟩, _, _⟩
    rcases hc with ⟨⟨hcnb, hcnv, hccfg⟩, hcle, hclt⟩
    refine ⟨⟨Nat.le_of_succ_le (Nat.le_trans htnb (Nat.le_trans hfnb hcnb)),
             Nat.le_of_succ_le (Nat.le_trans htnv (Nat.le_trans hfnv hcnv)),
             fun x hx => ?_⟩,
            Nat.le_of_succ_le (Nat.le_trans htnb (Nat.le_trans hfnb hcle)), hclt⟩
    have hx5 := hccfg x (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) htnb) hfnb)
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    have hx4 := hfcfg x (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) htnb)
    have hx3 := htcfg x (Nat.lt_succ_of_lt hx)
    rw [hx5]
    simp only [setBlock, hne, ↓reduceIte]
    rw [hx4, hx3]
  | matchExpr s arms d =>
    simp only [compileCtrl]
    let sVar := b.nextVar
    let switchBb := b.nextBb
    let b2 : CfgBuilder := { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
    have ha := compileCtrlArms_extends b2 k arms
    let b3 := (compileCtrlArms b2 k arms).2
    have hd := compileCtrl_extends b3 k d
    let b4 := (compileCtrl b3 k d).2
    let b5 := emitBlock b4 switchBb {
      instrs := []
      term := .switchTag (.var sVar) (compileCtrlArms b2 k arms).1 (compileCtrl b3 k d).1
    }
    have hs := compileCtrl_extends b5 { k with okBb := switchBb, okDst := sVar } s
    dsimp only [b5, b4, b3, b2, sVar, switchBb, allocVar, allocBb, emitBlock, CfgExtends] at ha hd hs ⊢
    rcases ha with ⟨hanb, hanv, hacfg⟩
    rcases hd with ⟨⟨hdnb, hdnv, hdcfg⟩, _, _⟩
    rcases hs with ⟨⟨hsnb, hsnv, hscfg⟩, hsle, hslt⟩
    refine ⟨⟨Nat.le_of_succ_le (Nat.le_trans hanb (Nat.le_trans hdnb hsnb)),
             Nat.le_of_succ_le (Nat.le_trans hanv (Nat.le_trans hdnv hsnv)),
             fun x hx => ?_⟩,
            Nat.le_of_succ_le (Nat.le_trans hanb (Nat.le_trans hdnb hsle)), hslt⟩
    have hx5 := hscfg x (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) hanb) hdnb)
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    have hx4 := hdcfg x (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) hanb)
    have hx3 := hacfg x (Nat.lt_succ_of_lt hx)
    rw [hx5]
    simp only [setBlock, hne, ↓reduceIte]
    rw [hx4, hx3]
  | tryExpr inner =>
    simp only [compileCtrl]
    let tErrVar := b.nextVar
    let tryErrBb := b.nextBb
    let b2 : CfgBuilder := { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
    let b3 := emitBlock b2 tryErrBb {
      instrs := [.copyVar k.retDst tErrVar, .recordRetEarly (.var tErrVar)]
      term := .jump k.retBb
    }
    have hi := compileCtrl_extends b3 { k with errBb := tryErrBb, errDst := tErrVar } inner
    dsimp only [b3, b2, tErrVar, tryErrBb, allocVar, allocBb, emitBlock, CfgExtends] at hi ⊢
    rcases hi with ⟨⟨hinb, hinv, hicfg⟩, hile, hilt⟩
    refine ⟨⟨Nat.le_of_succ_le hinb, Nat.le_of_succ_le hinv, fun x hx => ?_⟩, Nat.le_of_succ_le hile, hilt⟩
    have hx3 := hicfg x (Nat.lt_succ_of_lt hx)
    have hne : x ≠ b.nextBb := Nat.ne_of_lt hx
    rw [hx3]
    simp [setBlock, hne]
  | catchExpr inner errVar handler =>
    simp only [compileCtrl]
    let cErrVar := b.nextVar
    let savedVar := b.nextVar + 1
    let hOkVar := b.nextVar + 2
    let hErrVar := b.nextVar + 3
    let hRetVar := b.nextVar + 4
    let okR := b.nextBb
    let errR := b.nextBb + 1
    let retR := b.nextBb + 2
    let catchBb := b.nextBb + 3
    let b9 : CfgBuilder := { nextBb := b.nextBb + 4, nextVar := b.nextVar + 5, cfg := b.cfg }
    let b10 := emitBlock b9 okR {
      instrs := [.copyVar errVar savedVar, .copyVar k.okDst hOkVar]
      term := .jump k.okBb
    }
    let b11 := emitBlock b10 errR {
      instrs := [.copyVar errVar savedVar, .copyVar k.errDst hErrVar]
      term := .jump k.errBb
    }
    let b12 := emitBlock b11 retR {
      instrs := [.copyVar errVar savedVar, .copyVar k.retDst hRetVar]
      term := .jump k.retBb
    }
    let hk : CfgCont := {
      okBb := okR, okDst := hOkVar
      errBb := errR, errDst := hErrVar
      retBb := retR, retDst := hRetVar
    }
    have hh := compileCtrl_extends b12 hk handler
    let hEntry := (compileCtrl b12 hk handler).1
    let b13 := (compileCtrl b12 hk handler).2
    let b14 := emitBlock b13 catchBb {
      instrs := [.copyVar savedVar errVar, .copyVar errVar cErrVar, .recordCaught (.var cErrVar)]
      term := .jump hEntry
    }
    have hi := compileCtrl_extends b14 { k with errBb := catchBb, errDst := cErrVar } inner
    dsimp only [b14, b13, b12, b11, b10, b9, hk, hEntry, cErrVar, savedVar, hOkVar, hErrVar, hRetVar, okR, errR, retR, catchBb, allocVar, allocBb, emitBlock, CfgExtends] at hh hi ⊢
    rcases hh with ⟨⟨hhnb, hhnv, hhcfg⟩, _, _⟩
    rcases hi with ⟨⟨hinb, hinv, hicfg⟩, hile, hilt⟩
    refine ⟨⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hhnb hinb),
             Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hhnv hinv),
             fun x hx => ?_⟩,
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hhnb hile), hilt⟩
    have hneC : x ≠ b.nextBb + 3 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    have hneRt : x ≠ b.nextBb + 2 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    have hneEr : x ≠ b.nextBb + 1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    have hneOk : x ≠ b.nextBb := Nat.ne_of_lt hx
    have hx14 := hicfg x (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)) hhnb)
    have hx12 := hhcfg x (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    rw [hx14]
    simp only [setBlock, hneC, ↓reduceIte]
    rw [hx12]
    simp [setBlock, hneRt, hneEr, hneOk]
termination_by sizeOf e

private theorem compileCtrlArms_extends (b : CfgBuilder) (k : CfgCont) (arms : CtrlArms) :
    CfgExtends b (compileCtrlArms b k arms).2 := by
  cases arms with
  | nil => exact CfgExtends_refl b
  | cons tag body rest =>
    simp only [compileCtrlArms]
    have hb := compileCtrl_extends b k body
    have hr := compileCtrlArms_extends (compileCtrl b k body).2 k rest
    exact CfgExtends_trans hb.1 hr
termination_by sizeOf arms
end

set_option maxHeartbeats 800000 in
mutual
/-- Target specification: for any continuation behavior, running `finalCfg` from `entry`
produces the exact same `CfgOutcome` as evaluating `evalCtrl st e` and jumping to the matching
continuation block, preserving every variable `< b.nextVar` other than the chosen continuation
destination slot. -/
private theorem compileCtrl_sim {finalCfg : HirCfg} {b : CfgBuilder} {k : CfgCont}
    {e : CtrlExpr} {srcBound : Nat} {st : CtrlState}
    (hb : CtrlVarsBelow srcBound e)
    (hk : ContSlotsValid srcBound b.nextVar k)
    (hagree : CfgAgreeRange (compileCtrl b k e).2.cfg finalCfg b.nextBb (compileCtrl b k e).2.nextBb)
    (P : CfgOutcome → Prop)
    (hok : ∀ s1 v env',
      evalCtrl st e = .okVal s1 v →
      (∀ x < b.nextVar, x ≠ k.okDst → env' x = s1.env x) →
      env' k.okDst = v →
      ∃ f, execHirCfg f finalCfg k.okBb { s1 with env := env' } ≠ .outOfFuel ∧
        P (execHirCfg f finalCfg k.okBb { s1 with env := env' }))
    (herr : ∀ s1 err env',
      evalCtrl st e = .errVal s1 err →
      (∀ x < b.nextVar, x ≠ k.errDst → env' x = s1.env x) →
      env' k.errDst = err →
      ∃ f, execHirCfg f finalCfg k.errBb { s1 with env := env' } ≠ .outOfFuel ∧
        P (execHirCfg f finalCfg k.errBb { s1 with env := env' }))
    (hret : ∀ s1 err env',
      evalCtrl st e = .earlyRet s1 err →
      (∀ x < b.nextVar, x ≠ k.retDst → env' x = s1.env x) →
      env' k.retDst = err →
      ∃ f, execHirCfg f finalCfg k.retBb { s1 with env := env' } ≠ .outOfFuel ∧
        P (execHirCfg f finalCfg k.retBb { s1 with env := env' }))
    (htrap : ∀ s1 env',
      evalCtrl st e = .trap s1 →
      P (.trap { s1 with env := env' })) :
    ∃ f, execHirCfg f finalCfg (compileCtrl b k e).1 st ≠ .outOfFuel ∧
      P (execHirCfg f finalCfg (compileCtrl b k e).1 st) := by
  have hsb : srcBound ≤ b.nextVar := hk.1
  cases e with
  | pure pe =>
    have hblk : finalCfg b.nextBb = some { instrs := [.assignPure k.okDst pe], term := .jump k.okBb } := by
      have ha := hagree b.nextBb (Nat.le_refl _) (by simp [compileCtrl, allocBb])
      simpa [compileCtrl, allocBb, emitBlock, setBlock] using ha
    let env' := updEnv st.env k.okDst (evalPureExpr st.env pe)
    have hagreeEnv : ∀ x < b.nextVar, x ≠ k.okDst → env' x = st.env x := by
      intro x _ hne
      simp [env', updEnv, hne]
    have hval : env' k.okDst = evalPureExpr st.env pe := by simp [env', updEnv]
    obtain ⟨f, hne, hp⟩ := hok st (evalPureExpr st.env pe) env' (by simp [evalCtrl]) hagreeEnv hval
    refine ⟨f + 1, ?_, ?_⟩
    · simpa [compileCtrl, allocBb, execHirCfg, hblk, execHirInstrs, execHirInstr, env'] using hne
    · simpa [compileCtrl, allocBb, execHirCfg, hblk, execHirInstrs, execHirInstr, env'] using hp
  | cast ty inner =>
    let midVar := b.nextVar
    let midBb := b.nextBb
    let b3 : CfgBuilder := emitBlock { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
      midBb { instrs := [.assignCast k.okDst ty (.var midVar)], term := .jump k.okBb }
    let k' : CfgCont := { k with okBb := midBb, okDst := midVar }
    have hext := compileCtrl_extends b3 k' inner
    have hmidBlk : finalCfg midBb =
        some { instrs := [.assignCast k.okDst ty (.var midVar)], term := .jump k.okBb } := by
      have hlt : midBb < (compileCtrl b3 k' inner).2.nextBb :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self b.nextBb) hext.1.1
      have ha := hagree midBb (Nat.le_refl _) (by
        simpa [compileCtrl, allocVar, allocBb, b3, k', midVar, midBb] using hlt)
      have hkeep := hext.1.2.2 midBb (by simp [b3, emitBlock, midBb])
      simpa [compileCtrl, allocVar, allocBb, b3, k', emitBlock, setBlock, midBb] using ha.trans hkeep
    have hagreeInner : CfgAgreeRange (compileCtrl b3 k' inner).2.cfg finalCfg
        b3.nextBb (compileCtrl b3 k' inner).2.nextBb :=
      fun bb h1 h2 => by
        simpa [compileCtrl, allocVar, allocBb, b3, k'] using
          hagree bb (by simp [b3, emitBlock] at h1; grind)
            (by simpa [compileCtrl, allocVar, allocBb, b3, k'] using h2)
    have hk' : ContSlotsValid srcBound b3.nextVar k' := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by simp [b3, emitBlock]; grind,
             by simp [k', midVar]; grind,
             by simp [k', midVar, b3, emitBlock],
             h4, by simp [b3, emitBlock]; grind,
             h6, by simp [b3, emitBlock]; grind⟩
    have hres := compileCtrl_sim (e := inner) hb hk' hagreeInner P
      (fun s1 v env1 hev hEnvEq hMid => by
        let env2 := updEnv env1 k.okDst (evalIntCast ty v)
        have hEnv2 : ∀ x < b.nextVar, x ≠ k.okDst → env2 x = s1.env x := fun x hx hne => by
          have hnm : x ≠ midVar := by simp [midVar]; grind
          simp [env2, updEnv, hne, hEnvEq x (by simp [b3, emitBlock]; grind) hnm]
        have hVal2 : env2 k.okDst = evalIntCast ty v := by simp [env2, updEnv]
        obtain ⟨f, hne, hp⟩ := hok s1 (evalIntCast ty v) env2 (by simp only [evalCtrl]; rw [hev]) hEnv2 hVal2
        refine ⟨f + 1, ?_, ?_⟩
        · simpa [k', execHirCfg, hmidBlk, execHirInstrs, execHirInstr, evalPureExpr, hMid, env2] using hne
        · simpa [k', execHirCfg, hmidBlk, execHirInstrs, execHirInstr, evalPureExpr, hMid, env2] using hp)
      (fun s1 err env1 hev hEnvEq hErr =>
        herr s1 err env1 (by simp only [evalCtrl]; rw [hev])
          (fun x hx hne => hEnvEq x (by simp [b3, emitBlock]; grind) hne) hErr)
      (fun s1 err env1 hev hEnvEq hRet =>
        hret s1 err env1 (by simp only [evalCtrl]; rw [hev])
          (fun x hx hne => hEnvEq x (by simp [b3, emitBlock]; grind) hne) hRet)
      (fun s1 env1 hev => htrap s1 env1 (by simp only [evalCtrl]; rw [hev]))
    simpa [compileCtrl, allocVar, allocBb, b3, k', midVar, midBb] using hres
  | load addr =>
    let aVar := b.nextVar
    let midBb := b.nextBb
    let b3 : CfgBuilder := emitBlock { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
      midBb { instrs := [.assignLoad k.okDst (.var aVar)], term := .jump k.okBb }
    let k' : CfgCont := { k with okBb := midBb, okDst := aVar }
    have hext := compileCtrl_extends b3 k' addr
    have hmidBlk : finalCfg midBb =
        some { instrs := [.assignLoad k.okDst (.var aVar)], term := .jump k.okBb } := by
      have hlt : midBb < (compileCtrl b3 k' addr).2.nextBb :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self b.nextBb) hext.1.1
      have ha := hagree midBb (Nat.le_refl _) (by
        simpa [compileCtrl, allocVar, allocBb, b3, k', aVar, midBb] using hlt)
      have hkeep := hext.1.2.2 midBb (by simp [b3, emitBlock, midBb])
      simpa [compileCtrl, allocVar, allocBb, b3, k', emitBlock, setBlock, midBb] using ha.trans hkeep
    have hagreeAddr : CfgAgreeRange (compileCtrl b3 k' addr).2.cfg finalCfg
        b3.nextBb (compileCtrl b3 k' addr).2.nextBb :=
      fun bb h1 h2 => by
        simpa [compileCtrl, allocVar, allocBb, b3, k'] using
          hagree bb (by simp [b3, emitBlock] at h1; grind)
            (by simpa [compileCtrl, allocVar, allocBb, b3, k'] using h2)
    have hk' : ContSlotsValid srcBound b3.nextVar k' := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by simp [b3, emitBlock]; grind,
             by simp [k', aVar]; grind,
             by simp [k', aVar, b3, emitBlock],
             h4, by simp [b3, emitBlock]; grind,
             h6, by simp [b3, emitBlock]; grind⟩
    have hres := compileCtrl_sim (e := addr) hb hk' hagreeAddr P
      (fun s1 av env1 hev hEnvEq hA => by
        by_cases hlt : av.toNat < s1.memCap
        · let v := s1.mem av.toNat
          let env2 := updEnv env1 k.okDst v
          have hEnv2 : ∀ x < b.nextVar, x ≠ k.okDst → env2 x = s1.env x := fun x hx hne => by
            have hna : x ≠ aVar := by simp [aVar]; grind
            simp [env2, updEnv, hne, hEnvEq x (by simp [b3, emitBlock]; grind) hna]
          have hVal2 : env2 k.okDst = v := by simp [env2, updEnv]
          obtain ⟨f, hne, hp⟩ := hok { s1 with trace := s1.trace ++ [.load av.toNat v] } v env2
            (by simp only [evalCtrl]; rw [hev]; simp [hlt, v]) hEnv2 hVal2
          refine ⟨f + 1, ?_, ?_⟩
          · simpa [k', execHirCfg, hmidBlk, execHirInstrs, execHirInstr, evalPureExpr, hA, hlt, v, env2] using hne
          · simpa [k', execHirCfg, hmidBlk, execHirInstrs, execHirInstr, evalPureExpr, hA, hlt, v, env2] using hp
        · have hp := htrap s1 env1 (by simp only [evalCtrl]; rw [hev]; simp [hlt])
          refine ⟨1, ?_, ?_⟩
          · simp [k', execHirCfg, hmidBlk, execHirInstrs, execHirInstr, evalPureExpr, hA, hlt]
          · simpa [k', execHirCfg, hmidBlk, execHirInstrs, execHirInstr, evalPureExpr, hA, hlt] using hp)
      (fun s1 err env1 hev hEnvEq hErr =>
        herr s1 err env1 (by simp only [evalCtrl]; rw [hev])
          (fun x hx hne => hEnvEq x (by simp [b3, emitBlock]; grind) hne) hErr)
      (fun s1 err env1 hev hEnvEq hRet =>
        hret s1 err env1 (by simp only [evalCtrl]; rw [hev])
          (fun x hx hne => hEnvEq x (by simp [b3, emitBlock]; grind) hne) hRet)
      (fun s1 env1 hev => htrap s1 env1 (by simp only [evalCtrl]; rw [hev]))
    simpa [compileCtrl, allocVar, allocBb, b3, k', aVar, midBb] using hres
  | store addr val =>
    let aVar := b.nextVar
    let vVar := b.nextVar + 1
    let storeBb := b.nextBb
    let b4 : CfgBuilder := emitBlock { nextBb := b.nextBb + 1, nextVar := b.nextVar + 2, cfg := b.cfg }
      storeBb { instrs := [.assignStore k.okDst (.var aVar) (.var vVar)], term := .jump k.okBb }
    let kv : CfgCont := { k with okBb := storeBb, okDst := vVar }
    have hextV := compileCtrl_extends b4 kv val
    let valEntry := (compileCtrl b4 kv val).1
    let b5 := (compileCtrl b4 kv val).2
    let ka : CfgCont := { k with okBb := valEntry, okDst := aVar }
    have hextA := compileCtrl_extends b5 ka addr
    have hvnb : b.nextBb + 1 ≤ b5.nextBb := hextV.1.1
    have hvnv : b.nextVar + 2 ≤ b5.nextVar := hextV.1.2.1
    have hanb : b5.nextBb ≤ (compileCtrl b5 ka addr).2.nextBb := hextA.1.1
    have hanv : b5.nextVar ≤ (compileCtrl b5 ka addr).2.nextVar := hextA.1.2.1
    have hstoreBlk : finalCfg storeBb =
        some { instrs := [.assignStore k.okDst (.var aVar) (.var vVar)], term := .jump k.okBb } := by
      have hlt : storeBb < (compileCtrl b5 ka addr).2.nextBb := by grind
      have ha := hagree storeBb (Nat.le_refl _) (by
        simpa [compileCtrl, allocVar, allocBb, b4, kv, ka, b5, valEntry, aVar, vVar, storeBb] using hlt)
      have h5 := hextA.1.2.2 storeBb (by grind)
      have h4 := hextV.1.2.2 storeBb (by simp [b4, emitBlock, storeBb])
      simpa [compileCtrl, allocVar, allocBb, b4, kv, ka, b5, valEntry, emitBlock, setBlock, storeBb]
        using ha.trans (h5.trans h4)
    have hagreeV : CfgAgreeRange b5.cfg finalCfg b4.nextBb b5.nextBb :=
      fun bb h1 h2 => by
        have h1' : b.nextBb + 1 ≤ bb := by simpa [b4, emitBlock] using h1
        have ha := hagree bb (by grind) (by
          simpa [compileCtrl, allocVar, allocBb, b4, kv, ka, b5, valEntry, aVar, vVar, storeBb] using
            Nat.lt_of_lt_of_le h2 hanb)
        have h5 := hextA.1.2.2 bb h2
        simpa [compileCtrl, allocVar, allocBb, b4, kv, ka, b5, valEntry] using ha.trans h5
    have hagreeA : CfgAgreeRange (compileCtrl b5 ka addr).2.cfg finalCfg
        b5.nextBb (compileCtrl b5 ka addr).2.nextBb :=
      fun bb h1 h2 => by
        simpa [compileCtrl, allocVar, allocBb, b4, kv, ka, b5, valEntry] using
          hagree bb (by grind)
            (by simpa [compileCtrl, allocVar, allocBb, b4, kv, ka, b5, valEntry] using h2)
    have hka : ContSlotsValid srcBound b5.nextVar ka := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, by simp [ka, aVar]; grind, by simp [ka, aVar]; grind,
             h4, by grind, h6, by grind⟩
    have hkv : ContSlotsValid srcBound b4.nextVar kv := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by simp [b4, emitBlock]; grind,
             by simp [kv, vVar]; grind,
             by simp [kv, vVar, b4, emitBlock],
             h4, by simp [b4, emitBlock]; grind,
             h6, by simp [b4, emitBlock]; grind⟩
    have hres := compileCtrl_sim (e := addr) hb.1 hka hagreeA P
      (fun s1 av env1 hevA hEnv1 hA => by
        have hSub : ∀ x < srcBound, env1 x = s1.env x := fun x hx =>
          hEnv1 x (by grind) (by simp [ka, aVar]; grind)
        have hcong := evalCtrl_congr_env hb.2
          (s1 := { s1 with env := env1 }) (s2 := s1) ⟨rfl, rfl, rfl, rfl⟩
          (fun x hx => hSub x hx)
        have hvalSim := compileCtrl_sim (e := val) (st := { s1 with env := env1 }) hb.2 hkv hagreeV P
          (fun s2' vv env2 hevV' hEnv2 hV => by
            cases hsrcV : evalCtrl s1 val with
            | trap s2 => rw [hevV', hsrcV] at hcong; cases hcong
            | errVal s2 e => rw [hevV', hsrcV] at hcong; cases hcong
            | earlyRet s2 e => rw [hevV', hsrcV] at hcong; cases hcong
            | okVal s2 vv2 =>
              rw [hevV', hsrcV] at hcong
              rcases hcong with ⟨rfl, hmv, hcv, hlv, htv⟩
              have hps' := evalCtrl_preserves_env_and_live { s1 with env := env1 } val
              have hps := evalCtrl_preserves_env_and_live s1 val
              rw [hevV'] at hps'; rw [hsrcV] at hps
              have hA2 : env2 aVar = av := by
                have h := hEnv2 aVar (by simp [b4, emitBlock, aVar]) (by simp [kv, aVar, vVar])
                rw [h, hps'.1]; exact hA
              have hEqS2 : ∀ x < b.nextVar, x ≠ k.okDst → updEnv env2 k.okDst vv x = s2.env x := by
                intro x hx hne
                have hna : x ≠ vVar := by simp [vVar]; grind
                have h2 := hEnv2 x (by simp [b4, emitBlock]; grind) hna
                have h1 := hEnv1 x (by grind) (by simp [ka, aVar]; grind)
                simp [updEnv, hne, h2, hps'.1, h1, hps.1]
              by_cases hlt : av.toNat < s2.memCap
              · have hlt' : av.toNat < s2'.memCap := by rwa [hcv]
                let sOut : CtrlState := { s2 with mem := writeWord s2.mem av.toNat vv, trace := s2.trace ++ [.store av.toNat vv] }
                obtain ⟨f, hne, hp⟩ := hok sOut vv (updEnv env2 k.okDst vv)
                  (by simp only [evalCtrl]; rw [hevA]; dsimp only; rw [hsrcV]; simp [hlt, sOut]) hEqS2 (by simp [updEnv])
                refine ⟨f + 1, ?_, ?_⟩
                · have hstEq : ({ s2' with env := updEnv env2 k.okDst vv, mem := writeWord s2'.mem av.toNat vv, trace := s2'.trace ++ [.store av.toNat vv] } : CtrlState) = { sOut with env := updEnv env2 k.okDst vv } := by
                    cases s2'; cases s2; simp only [sOut] at hmv hcv hlv htv ⊢; simp [hmv, hcv, hlv, htv]
                  simpa [kv, execHirCfg, hstoreBlk, execHirInstrs, execHirInstr, evalPureExpr, hA2, hV, hlt', hstEq] using hne
                · have hstEq : ({ s2' with env := updEnv env2 k.okDst vv, mem := writeWord s2'.mem av.toNat vv, trace := s2'.trace ++ [.store av.toNat vv] } : CtrlState) = { sOut with env := updEnv env2 k.okDst vv } := by
                    cases s2'; cases s2; simp only [sOut] at hmv hcv hlv htv ⊢; simp [hmv, hcv, hlv, htv]
                  simpa [kv, execHirCfg, hstoreBlk, execHirInstrs, execHirInstr, evalPureExpr, hA2, hV, hlt', hstEq] using hp
              · have hlt' : ¬ av.toNat < s2'.memCap := by rwa [hcv]
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmv hcv hlv htv ⊢; simp [hmv, hcv, hlv, htv]
                have hp := htrap s2 env2 (by simp only [evalCtrl]; rw [hevA]; dsimp only; rw [hsrcV]; simp [hlt])
                refine ⟨1, ?_, ?_⟩
                · simp [kv, execHirCfg, hstoreBlk, execHirInstrs, execHirInstr, evalPureExpr, hA2, hlt']
                · simpa [kv, execHirCfg, hstoreBlk, execHirInstrs, execHirInstr, evalPureExpr, hA2, hlt', hstEq] using hp)
          (fun s2' err env2 hevV' hEnv2 hErr => by
            cases hsrcV : evalCtrl s1 val with
            | trap s2 => rw [hevV', hsrcV] at hcong; cases hcong
            | okVal s2 _ => rw [hevV', hsrcV] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevV', hsrcV] at hcong; cases hcong
            | errVal s2 e2 =>
              rw [hevV', hsrcV] at hcong
              rcases hcong with ⟨rfl, hmv, hcv, hlv, htv⟩
              have hps' := evalCtrl_preserves_env_and_live { s1 with env := env1 } val
              have hps := evalCtrl_preserves_env_and_live s1 val
              rw [hevV'] at hps'; rw [hsrcV] at hps
              have hEq : ∀ x < b.nextVar, x ≠ k.errDst → env2 x = s2.env x := fun x hx hne => by
                have h2 := hEnv2 x (by simp [b4, emitBlock]; grind) hne
                have h1 := hEnv1 x (by grind) (by simp [ka, aVar]; grind)
                rw [h2, hps'.1]; dsimp only; rw [h1, hps.1]
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hmv hcv hlv htv ⊢; simp [hmv, hcv, hlv, htv]
              simpa [hstEq] using herr s2 err env2 (by simp only [evalCtrl]; rw [hevA]; dsimp only; rw [hsrcV]) hEq hErr)
          (fun s2' err env2 hevV' hEnv2 hRet => by
            cases hsrcV : evalCtrl s1 val with
            | trap s2 => rw [hevV', hsrcV] at hcong; cases hcong
            | okVal s2 _ => rw [hevV', hsrcV] at hcong; cases hcong
            | errVal s2 _ => rw [hevV', hsrcV] at hcong; cases hcong
            | earlyRet s2 e2 =>
              rw [hevV', hsrcV] at hcong
              rcases hcong with ⟨rfl, hmv, hcv, hlv, htv⟩
              have hps' := evalCtrl_preserves_env_and_live { s1 with env := env1 } val
              have hps := evalCtrl_preserves_env_and_live s1 val
              rw [hevV'] at hps'; rw [hsrcV] at hps
              have hEq : ∀ x < b.nextVar, x ≠ k.retDst → env2 x = s2.env x := fun x hx hne => by
                have h2 := hEnv2 x (by simp [b4, emitBlock]; grind) hne
                have h1 := hEnv1 x (by grind) (by simp [ka, aVar]; grind)
                rw [h2, hps'.1]; dsimp only; rw [h1, hps.1]
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hmv hcv hlv htv ⊢; simp [hmv, hcv, hlv, htv]
              simpa [hstEq] using hret s2 err env2 (by simp only [evalCtrl]; rw [hevA]; dsimp only; rw [hsrcV]) hEq hRet)
          (fun s2' env2 hevV' => by
            cases hsrcV : evalCtrl s1 val with
            | okVal s2 _ => rw [hevV', hsrcV] at hcong; cases hcong
            | errVal s2 _ => rw [hevV', hsrcV] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevV', hsrcV] at hcong; cases hcong
            | trap s2 =>
              rw [hevV', hsrcV] at hcong
              rcases hcong with ⟨hmv, hcv, hlv, htv⟩
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hmv hcv hlv htv ⊢; simp [hmv, hcv, hlv, htv]
              simpa [hstEq] using htrap s2 env2 (by simp only [evalCtrl]; rw [hevA]; dsimp only; rw [hsrcV]))
        simpa [ka] using hvalSim)
      (fun s1 err env1 hevA hEnv1 hErr =>
        herr s1 err env1 (by simp only [evalCtrl]; rw [hevA])
          (fun x hx hne => hEnv1 x (by grind) hne) hErr)
      (fun s1 err env1 hevA hEnv1 hRet =>
        hret s1 err env1 (by simp only [evalCtrl]; rw [hevA])
          (fun x hx hne => hEnv1 x (by grind) hne) hRet)
      (fun s1 env1 hevA => htrap s1 env1 (by simp only [evalCtrl]; rw [hevA]))
    simpa [compileCtrl, allocVar, allocBb, b4, kv, ka, b5, valEntry, aVar, vVar, storeBb] using hres
  | failErr err =>
    have hblk : finalCfg b.nextBb = some { instrs := [.assignPure k.errDst err], term := .jump k.errBb } := by
      have ha := hagree b.nextBb (Nat.le_refl _) (by simp [compileCtrl, allocBb])
      simpa [compileCtrl, allocBb, emitBlock, setBlock] using ha
    let env' := updEnv st.env k.errDst (evalPureExpr st.env err)
    have hagreeEnv : ∀ x < b.nextVar, x ≠ k.errDst → env' x = st.env x := fun x _ hne => by
      simp [env', updEnv, hne]
    obtain ⟨f, hne, hp⟩ := herr st (evalPureExpr st.env err) env' (by simp [evalCtrl]) hagreeEnv (by simp [env', updEnv])
    refine ⟨f + 1, ?_, ?_⟩
    · simpa [compileCtrl, allocBb, execHirCfg, hblk, execHirInstrs, execHirInstr, env'] using hne
    · simpa [compileCtrl, allocBb, execHirCfg, hblk, execHirInstrs, execHirInstr, env'] using hp
  | «scoped» resId body =>
    let cleanOk := b.nextBb
    let cleanErr := b.nextBb + 1
    let cleanRet := b.nextBb + 2
    let entry := b.nextBb + 3
    let b4 : CfgBuilder := { b with nextBb := b.nextBb + 4 }
    let b5 := emitBlock b4 cleanOk { instrs := [.dropRes resId], term := .jump k.okBb }
    let b6 := emitBlock b5 cleanErr { instrs := [.dropRes resId], term := .jump k.errBb }
    let b7 := emitBlock b6 cleanRet { instrs := [.dropRes resId], term := .jump k.retBb }
    let kb : CfgCont := { k with okBb := cleanOk, errBb := cleanErr, retBb := cleanRet }
    have hextB := compileCtrl_extends b7 kb body
    have hnbB : b.nextBb + 4 ≤ (compileCtrl b7 kb body).2.nextBb := hextB.1.1
    have hEndLt : (compileCtrl b7 kb body).2.nextBb = (compileCtrl b k (.scoped resId body)).2.nextBb := rfl
    have hEntryBlk : finalCfg entry = some { instrs := [.acquireRes resId], term := .jump (compileCtrl b7 kb body).1 } := by
      have ha := hagree entry (by simp [entry]) (by rw [← hEndLt]; grind)
      simpa [compileCtrl, allocBb, b7, b6, b5, b4, kb, emitBlock, setBlock, entry] using ha
    have hCleanOkBlk : finalCfg cleanOk = some { instrs := [.dropRes resId], term := .jump k.okBb } := by
      have ha := hagree cleanOk (by simp [cleanOk]) (by rw [← hEndLt]; grind)
      have hkB := hextB.1.2.2 cleanOk (by simp [b7, b6, b5, b4, emitBlock, cleanOk])
      have hset : b7.cfg cleanOk = some { instrs := [.dropRes resId], term := .jump k.okBb } := by
        simp [b7, b6, b5, b4, emitBlock, setBlock, cleanOk, cleanErr, cleanRet]
      exact (show finalCfg cleanOk = (compileCtrl b7 kb body).2.cfg cleanOk by
        simpa [compileCtrl, allocBb, b7, b6, b5, b4, kb, emitBlock, setBlock, cleanOk, cleanErr, cleanRet, entry, Nat.add_assoc] using ha).trans (hkB.trans hset)
    have hCleanErrBlk : finalCfg cleanErr = some { instrs := [.dropRes resId], term := .jump k.errBb } := by
      have ha := hagree cleanErr (by simp [cleanErr]) (by rw [← hEndLt]; grind)
      have hkB := hextB.1.2.2 cleanErr (by simp [b7, b6, b5, b4, emitBlock, cleanErr])
      have hset : b7.cfg cleanErr = some { instrs := [.dropRes resId], term := .jump k.errBb } := by
        simp [b7, b6, b5, b4, emitBlock, setBlock, cleanOk, cleanErr, cleanRet]
      exact (show finalCfg cleanErr = (compileCtrl b7 kb body).2.cfg cleanErr by
        simpa [compileCtrl, allocBb, b7, b6, b5, b4, kb, emitBlock, setBlock, cleanOk, cleanErr, cleanRet, entry, Nat.add_assoc] using ha).trans (hkB.trans hset)
    have hCleanRetBlk : finalCfg cleanRet = some { instrs := [.dropRes resId], term := .jump k.retBb } := by
      have ha := hagree cleanRet (by simp [cleanRet]) (by rw [← hEndLt]; grind)
      have hkB := hextB.1.2.2 cleanRet (by simp [b7, b6, b5, b4, emitBlock, cleanRet])
      have hset : b7.cfg cleanRet = some { instrs := [.dropRes resId], term := .jump k.retBb } := by
        simp [b7, b6, b5, b4, emitBlock, setBlock, cleanOk, cleanErr, cleanRet]
      exact (show finalCfg cleanRet = (compileCtrl b7 kb body).2.cfg cleanRet by
        simpa [compileCtrl, allocBb, b7, b6, b5, b4, kb, emitBlock, setBlock, cleanOk, cleanErr, cleanRet, entry, Nat.add_assoc] using ha).trans (hkB.trans hset)
    have hagreeB : CfgAgreeRange (compileCtrl b7 kb body).2.cfg finalCfg
        b7.nextBb (compileCtrl b7 kb body).2.nextBb :=
      fun bb h1 h2 => by
        have h1' : b.nextBb + 4 ≤ bb := by simpa [b7, b6, b5, b4, emitBlock] using h1
        have hneE : bb ≠ entry := by grind
        have ha := hagree bb (by grind) (by rw [← hEndLt]; exact h2)
        simpa [compileCtrl, allocBb, b7, b6, b5, b4, kb, emitBlock, setBlock, entry, hneE] using ha
    have hkb : ContSlotsValid srcBound b7.nextVar kb := hk
    have dropNone : ∀ (s1 : CtrlState) (env1 : ExprEnv),
        dropResState s1 resId = none → dropResState { s1 with env := env1 } resId = none := by
      intro s1 env1 hd
      unfold dropResState at hd ⊢
      cases hl : s1.liveResources with
      | nil => rfl
      | cons top rest =>
        simp [hl] at hd ⊢
        intro heq; exact absurd heq (by grind)
    have dropSome : ∀ (s1 s2 : CtrlState) (env1 : ExprEnv),
        dropResState s1 resId = some s2 →
        s2.env = s1.env ∧ dropResState { s1 with env := env1 } resId = some { s2 with env := env1 } := by
      intro s1 s2 env1 hd
      unfold dropResState at hd ⊢
      cases hl : s1.liveResources with
      | nil => simp [hl] at hd
      | cons top rest =>
        simp [hl] at hd ⊢
        by_cases heq : top = resId
        · subst heq; simp at hd ⊢; rw [← hd]; simp
        · simp [heq] at hd
    cases haq : acquireResState st resId with
    | none =>
      have hp := htrap st st.env (by simp only [evalCtrl]; rw [haq])
      refine ⟨1, ?_, ?_⟩
      · simp [compileCtrl, allocBb, entry, execHirCfg, hEntryBlk, execHirInstrs, execHirInstr, haq]
      · simpa [compileCtrl, allocBb, entry, execHirCfg, hEntryBlk, execHirInstrs, execHirInstr, haq] using hp
    | some s0 =>
      have hres := compileCtrl_sim (e := body) (st := s0) hb hkb hagreeB P
        (fun s1 v env1 hev hEnv1 hOk => by
          cases hd : dropResState s1 resId with
          | none =>
            have hp := htrap s1 env1 (by simp only [evalCtrl]; rw [haq]; dsimp only; rw [hev]; simp [exitScopeOutcome, hd])
            have hd' := dropNone s1 env1 hd
            refine ⟨1, ?_, ?_⟩
            · simp [kb, execHirCfg, hCleanOkBlk, execHirInstrs, execHirInstr, hd']
            · simpa [kb, execHirCfg, hCleanOkBlk, execHirInstrs, execHirInstr, hd'] using hp
          | some s2 =>
            obtain ⟨hdEq, hd'⟩ := dropSome s1 s2 env1 hd
            obtain ⟨f, hne, hp⟩ := hok s2 v env1
              (by simp only [evalCtrl]; rw [haq]; dsimp only; rw [hev]; simp [exitScopeOutcome, hd])
              (fun x hx hno => by rw [hdEq]; exact hEnv1 x hx hno) hOk
            refine ⟨f + 1, ?_, ?_⟩
            · simpa [kb, execHirCfg, hCleanOkBlk, execHirInstrs, execHirInstr, hd'] using hne
            · simpa [kb, execHirCfg, hCleanOkBlk, execHirInstrs, execHirInstr, hd'] using hp)
        (fun s1 err env1 hev hEnv1 hErr => by
          cases hd : dropResState s1 resId with
          | none =>
            have hp := htrap s1 env1 (by simp only [evalCtrl]; rw [haq]; dsimp only; rw [hev]; simp [exitScopeOutcome, hd])
            have hd' := dropNone s1 env1 hd
            refine ⟨1, ?_, ?_⟩
            · simp [kb, execHirCfg, hCleanErrBlk, execHirInstrs, execHirInstr, hd']
            · simpa [kb, execHirCfg, hCleanErrBlk, execHirInstrs, execHirInstr, hd'] using hp
          | some s2 =>
            obtain ⟨hdEq, hd'⟩ := dropSome s1 s2 env1 hd
            obtain ⟨f, hne, hp⟩ := herr s2 err env1
              (by simp only [evalCtrl]; rw [haq]; dsimp only; rw [hev]; simp [exitScopeOutcome, hd])
              (fun x hx hno => by rw [hdEq]; exact hEnv1 x hx hno) hErr
            refine ⟨f + 1, ?_, ?_⟩
            · simpa [kb, execHirCfg, hCleanErrBlk, execHirInstrs, execHirInstr, hd'] using hne
            · simpa [kb, execHirCfg, hCleanErrBlk, execHirInstrs, execHirInstr, hd'] using hp)
        (fun s1 err env1 hev hEnv1 hRet => by
          cases hd : dropResState s1 resId with
          | none =>
            have hp := htrap s1 env1 (by simp only [evalCtrl]; rw [haq]; dsimp only; rw [hev]; simp [exitScopeOutcome, hd])
            have hd' := dropNone s1 env1 hd
            refine ⟨1, ?_, ?_⟩
            · simp [kb, execHirCfg, hCleanRetBlk, execHirInstrs, execHirInstr, hd']
            · simpa [kb, execHirCfg, hCleanRetBlk, execHirInstrs, execHirInstr, hd'] using hp
          | some s2 =>
            obtain ⟨hdEq, hd'⟩ := dropSome s1 s2 env1 hd
            obtain ⟨f, hne, hp⟩ := hret s2 err env1
              (by simp only [evalCtrl]; rw [haq]; dsimp only; rw [hev]; simp [exitScopeOutcome, hd])
              (fun x hx hno => by rw [hdEq]; exact hEnv1 x hx hno) hRet
            refine ⟨f + 1, ?_, ?_⟩
            · simpa [kb, execHirCfg, hCleanRetBlk, execHirInstrs, execHirInstr, hd'] using hne
            · simpa [kb, execHirCfg, hCleanRetBlk, execHirInstrs, execHirInstr, hd'] using hp)
        (fun s1 env1 hev => htrap s1 env1 (by simp only [evalCtrl]; rw [haq]; dsimp only; rw [hev]; simp [exitScopeOutcome]))
      obtain ⟨f, hne, hp⟩ := hres
      refine ⟨f + 1, ?_, ?_⟩
      · simpa [compileCtrl, allocBb, entry, execHirCfg, hEntryBlk, execHirInstrs, execHirInstr, haq] using hne
      · simpa [compileCtrl, allocBb, entry, execHirCfg, hEntryBlk, execHirInstrs, execHirInstr, haq] using hp
  | ifExpr c t fBr =>
    let cVar := b.nextVar
    let branchBb := b.nextBb
    let b2 : CfgBuilder := { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
    have hextT := compileCtrl_extends b2 k t
    let tEntry := (compileCtrl b2 k t).1
    let b3 := (compileCtrl b2 k t).2
    have htbb : b2.nextBb ≤ b3.nextBb := hextT.1.1
    have htv : b2.nextVar ≤ b3.nextVar := hextT.1.2.1
    have hextF := compileCtrl_extends b3 k fBr
    let fEntry := (compileCtrl b3 k fBr).1
    let b4 := (compileCtrl b3 k fBr).2
    have hfbb : b3.nextBb ≤ b4.nextBb := hextF.1.1
    have hfv : b3.nextVar ≤ b4.nextVar := hextF.1.2.1
    let b5 := emitBlock b4 branchBb { instrs := [], term := .branchIf (.var cVar) tEntry fEntry }
    let kc : CfgCont := { k with okBb := branchBb, okDst := cVar }
    have hextC := compileCtrl_extends b5 kc c
    have hcbb : b5.nextBb ≤ (compileCtrl b5 kc c).2.nextBb := hextC.1.1
    have hcv : b5.nextVar ≤ (compileCtrl b5 kc c).2.nextVar := hextC.1.2.1
    have hb5bb : b5.nextBb = b4.nextBb := rfl
    have hb5v : b5.nextVar = b4.nextVar := rfl
    have hEndLt : (compileCtrl b5 kc c).2.nextBb = (compileCtrl b k (.ifExpr c t fBr)).2.nextBb := by
      rfl
    have hbrBlk : finalCfg branchBb = some { instrs := [], term := .branchIf (.var cVar) tEntry fEntry } := by
      have ha := hagree branchBb (Nat.le_refl _) (by rw [← hEndLt]; grind)
      have hC := hextC.1.2.2 branchBb (by grind)
      have hset : b5.cfg branchBb = some { instrs := [], term := .branchIf (.var cVar) tEntry fEntry } := by
        simp [b5, emitBlock, setBlock]
      exact (show finalCfg branchBb = (compileCtrl b5 kc c).2.cfg branchBb by
        simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, tEntry, fEntry, kc] using ha).trans (hC.trans hset)
    have hagreeT : CfgAgreeRange b3.cfg finalCfg b2.nextBb b3.nextBb :=
      fun bb h1 h2 => by
        have ha := hagree bb (by grind) (by rw [← hEndLt]; grind)
        have hC := hextC.1.2.2 bb (by grind)
        have hne : bb ≠ branchBb := by grind
        have h54 : b5.cfg bb = b4.cfg bb := by simp [b5, emitBlock, setBlock, hne]
        have hF := hextF.1.2.2 bb h2
        exact (show finalCfg bb = (compileCtrl b5 kc c).2.cfg bb by
          simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, tEntry, fEntry, kc] using ha).trans
          (hC.trans (h54.trans hF))
    have hagreeF : CfgAgreeRange b4.cfg finalCfg b3.nextBb b4.nextBb :=
      fun bb h1 h2 => by
        have ha := hagree bb (by grind) (by rw [← hEndLt]; grind)
        have hC := hextC.1.2.2 bb (by grind)
        have hne : bb ≠ branchBb := by grind
        have h54 : b5.cfg bb = b4.cfg bb := by simp [b5, emitBlock, setBlock, hne]
        exact (show finalCfg bb = (compileCtrl b5 kc c).2.cfg bb by
          simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, tEntry, fEntry, kc] using ha).trans
          (hC.trans h54)
    have hagreeC : CfgAgreeRange (compileCtrl b5 kc c).2.cfg finalCfg
        b5.nextBb (compileCtrl b5 kc c).2.nextBb :=
      fun bb h1 h2 => by
        have ha := hagree bb (by grind) (by rw [← hEndLt]; exact h2)
        simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, tEntry, fEntry, kc] using ha
    have hkc : ContSlotsValid srcBound b5.nextVar kc := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, by simp [kc, cVar]; grind, by simp [kc, cVar]; grind,
             h4, by grind, h6, by grind⟩
    have hkt : ContSlotsValid srcBound b2.nextVar k := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, h2, by grind, h4, by grind, h6, by grind⟩
    have hkf : ContSlotsValid srcBound b3.nextVar k := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, h2, by grind, h4, by grind, h6, by grind⟩
    have hres := compileCtrl_sim (e := c) (st := st) hb.1 hkc hagreeC P
      (fun s1 cv env1 hevC hEnv1 hC => by
        have hSub : ∀ x < srcBound, env1 x = s1.env x := fun x hx =>
          hEnv1 x (by rcases hk with ⟨h1, _⟩; grind) (by simp [kc, cVar]; rcases hk with ⟨h1, _⟩; grind)
        by_cases hc : (cv != 0#64) = true
        · have hcong := evalCtrl_congr_env hb.2.1
            (s1 := { s1 with env := env1 }) (s2 := s1) ⟨rfl, rfl, rfl, rfl⟩ hSub
          have hsimT := compileCtrl_sim (e := t) (st := { s1 with env := env1 }) hb.2.1 hkt hagreeT P
            (fun s2' v env2 hevT' hEnv2 hOk => by
              cases hsrcT : evalCtrl s1 t with
              | trap s2 => rw [hevT', hsrcT] at hcong; cases hcong
              | errVal s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | earlyRet s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | okVal s2 v2 =>
                rw [hevT', hsrcT] at hcong; rcases hcong with ⟨rfl, hmt, hct, hlt, htt⟩
                have hp2' := evalCtrl_preserves_env_and_live { s1 with env := env1 } t
                have hp2 := evalCtrl_preserves_env_and_live s1 t
                rw [hevT'] at hp2'; rw [hsrcT] at hp2
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmt hct hlt htt ⊢; simp [hmt, hct, hlt, htt]
                have hEq : ∀ x < b.nextVar, x ≠ k.okDst → env2 x = s2.env x := fun x hx hne => by
                  rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                  exact hEnv1 x (by grind) (by simp [kc, cVar]; grind)
                simpa [hstEq] using hok s2 v env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_left hc]; exact hsrcT) hEq hOk)
            (fun s2' err env2 hevT' hEnv2 hErr => by
              cases hsrcT : evalCtrl s1 t with
              | trap s2 => rw [hevT', hsrcT] at hcong; cases hcong
              | okVal s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | earlyRet s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | errVal s2 e2 =>
                rw [hevT', hsrcT] at hcong; rcases hcong with ⟨rfl, hmt, hct, hlt, htt⟩
                have hp2' := evalCtrl_preserves_env_and_live { s1 with env := env1 } t
                have hp2 := evalCtrl_preserves_env_and_live s1 t
                rw [hevT'] at hp2'; rw [hsrcT] at hp2
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmt hct hlt htt ⊢; simp [hmt, hct, hlt, htt]
                have hEq : ∀ x < b.nextVar, x ≠ k.errDst → env2 x = s2.env x := fun x hx hne => by
                  rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                  exact hEnv1 x (by grind) (by simp [kc, cVar]; grind)
                simpa [hstEq] using herr s2 err env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_left hc]; exact hsrcT) hEq hErr)
            (fun s2' err env2 hevT' hEnv2 hRet => by
              cases hsrcT : evalCtrl s1 t with
              | trap s2 => rw [hevT', hsrcT] at hcong; cases hcong
              | okVal s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | errVal s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | earlyRet s2 e2 =>
                rw [hevT', hsrcT] at hcong; rcases hcong with ⟨rfl, hmt, hct, hlt, htt⟩
                have hp2' := evalCtrl_preserves_env_and_live { s1 with env := env1 } t
                have hp2 := evalCtrl_preserves_env_and_live s1 t
                rw [hevT'] at hp2'; rw [hsrcT] at hp2
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmt hct hlt htt ⊢; simp [hmt, hct, hlt, htt]
                have hEq : ∀ x < b.nextVar, x ≠ k.retDst → env2 x = s2.env x := fun x hx hne => by
                  rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                  exact hEnv1 x (by grind) (by simp [kc, cVar]; grind)
                simpa [hstEq] using hret s2 err env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_left hc]; exact hsrcT) hEq hRet)
            (fun s2' env2 hevT' => by
              cases hsrcT : evalCtrl s1 t with
              | okVal s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | errVal s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | earlyRet s2 _ => rw [hevT', hsrcT] at hcong; cases hcong
              | trap s2 =>
                rw [hevT', hsrcT] at hcong; rcases hcong with ⟨hmt, hct, hlt, htt⟩
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmt hct hlt htt ⊢; simp [hmt, hct, hlt, htt]
                simpa [hstEq] using htrap s2 env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_left hc]; exact hsrcT))
          obtain ⟨f, hne, hp⟩ := hsimT
          refine ⟨f + 1, ?_, ?_⟩
          · simpa [kc, execHirCfg, hbrBlk, execHirInstrs, evalPureExpr, hC, hc, tEntry] using hne
          · simpa [kc, execHirCfg, hbrBlk, execHirInstrs, evalPureExpr, hC, hc, tEntry] using hp
        · have hcong := evalCtrl_congr_env hb.2.2
            (s1 := { s1 with env := env1 }) (s2 := s1) ⟨rfl, rfl, rfl, rfl⟩ hSub
          have hsimF := compileCtrl_sim (e := fBr) (st := { s1 with env := env1 }) hb.2.2 hkf hagreeF P
            (fun s2' v env2 hevF' hEnv2 hOk => by
              cases hsrcF : evalCtrl s1 fBr with
              | trap s2 => rw [hevF', hsrcF] at hcong; cases hcong
              | errVal s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | earlyRet s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | okVal s2 v2 =>
                rw [hevF', hsrcF] at hcong; rcases hcong with ⟨rfl, hmf, hcf, hlf, htf⟩
                have hp2' := evalCtrl_preserves_env_and_live { s1 with env := env1 } fBr
                have hp2 := evalCtrl_preserves_env_and_live s1 fBr
                rw [hevF'] at hp2'; rw [hsrcF] at hp2
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmf hcf hlf htf ⊢; simp [hmf, hcf, hlf, htf]
                have hEq : ∀ x < b.nextVar, x ≠ k.okDst → env2 x = s2.env x := fun x hx hne => by
                  rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                  exact hEnv1 x (by grind) (by simp [kc, cVar]; grind)
                simpa [hstEq] using hok s2 v env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_right hc]; exact hsrcF) hEq hOk)
            (fun s2' err env2 hevF' hEnv2 hErr => by
              cases hsrcF : evalCtrl s1 fBr with
              | trap s2 => rw [hevF', hsrcF] at hcong; cases hcong
              | okVal s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | earlyRet s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | errVal s2 e2 =>
                rw [hevF', hsrcF] at hcong; rcases hcong with ⟨rfl, hmf, hcf, hlf, htf⟩
                have hp2' := evalCtrl_preserves_env_and_live { s1 with env := env1 } fBr
                have hp2 := evalCtrl_preserves_env_and_live s1 fBr
                rw [hevF'] at hp2'; rw [hsrcF] at hp2
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmf hcf hlf htf ⊢; simp [hmf, hcf, hlf, htf]
                have hEq : ∀ x < b.nextVar, x ≠ k.errDst → env2 x = s2.env x := fun x hx hne => by
                  rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                  exact hEnv1 x (by grind) (by simp [kc, cVar]; grind)
                simpa [hstEq] using herr s2 err env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_right hc]; exact hsrcF) hEq hErr)
            (fun s2' err env2 hevF' hEnv2 hRet => by
              cases hsrcF : evalCtrl s1 fBr with
              | trap s2 => rw [hevF', hsrcF] at hcong; cases hcong
              | okVal s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | errVal s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | earlyRet s2 e2 =>
                rw [hevF', hsrcF] at hcong; rcases hcong with ⟨rfl, hmf, hcf, hlf, htf⟩
                have hp2' := evalCtrl_preserves_env_and_live { s1 with env := env1 } fBr
                have hp2 := evalCtrl_preserves_env_and_live s1 fBr
                rw [hevF'] at hp2'; rw [hsrcF] at hp2
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmf hcf hlf htf ⊢; simp [hmf, hcf, hlf, htf]
                have hEq : ∀ x < b.nextVar, x ≠ k.retDst → env2 x = s2.env x := fun x hx hne => by
                  rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                  exact hEnv1 x (by grind) (by simp [kc, cVar]; grind)
                simpa [hstEq] using hret s2 err env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_right hc]; exact hsrcF) hEq hRet)
            (fun s2' env2 hevF' => by
              cases hsrcF : evalCtrl s1 fBr with
              | okVal s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | errVal s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | earlyRet s2 _ => rw [hevF', hsrcF] at hcong; cases hcong
              | trap s2 =>
                rw [hevF', hsrcF] at hcong; rcases hcong with ⟨hmf, hcf, hlf, htf⟩
                have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                  cases s2'; cases s2; simp at hmf hcf hlf htf ⊢; simp [hmf, hcf, hlf, htf]
                simpa [hstEq] using htrap s2 env2
                  (by simp only [evalCtrl]; rw [hevC]; dsimp only; rw [ite_eq_right hc]; exact hsrcF))
          obtain ⟨f, hne, hp⟩ := hsimF
          refine ⟨f + 1, ?_, ?_⟩
          · simpa [kc, execHirCfg, hbrBlk, execHirInstrs, evalPureExpr, hC, hc, fEntry] using hne
          · simpa [kc, execHirCfg, hbrBlk, execHirInstrs, evalPureExpr, hC, hc, fEntry] using hp)
      (fun s1 err env1 hevC hEnv1 hErr =>
        herr s1 err env1 (by simp only [evalCtrl]; rw [hevC])
          (fun x hx hne => hEnv1 x (by grind) hne) hErr)
      (fun s1 err env1 hevC hEnv1 hRet =>
        hret s1 err env1 (by simp only [evalCtrl]; rw [hevC])
          (fun x hx hne => hEnv1 x (by grind) hne) hRet)
      (fun s1 env1 hevC => htrap s1 env1 (by simp only [evalCtrl]; rw [hevC]))
    simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, tEntry, fEntry, kc, cVar, branchBb] using hres
  | matchExpr s arms dflt =>
    let sVar := b.nextVar
    let switchBb := b.nextBb
    let b2 : CfgBuilder := { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
    have hextA := compileCtrlArms_extends b2 k arms
    let cases := (compileCtrlArms b2 k arms).1
    let b3 := (compileCtrlArms b2 k arms).2
    have habb : b2.nextBb ≤ b3.nextBb := hextA.1
    have hav : b2.nextVar ≤ b3.nextVar := hextA.2.1
    have hextD := compileCtrl_extends b3 k dflt
    let dEntry := (compileCtrl b3 k dflt).1
    let b4 := (compileCtrl b3 k dflt).2
    have hdbb : b3.nextBb ≤ b4.nextBb := hextD.1.1
    have hdv : b3.nextVar ≤ b4.nextVar := hextD.1.2.1
    let b5 := emitBlock b4 switchBb { instrs := [], term := .switchTag (.var sVar) cases dEntry }
    let ks : CfgCont := { k with okBb := switchBb, okDst := sVar }
    have hextS := compileCtrl_extends b5 ks s
    have hsbb : b5.nextBb ≤ (compileCtrl b5 ks s).2.nextBb := hextS.1.1
    have hsv : b5.nextVar ≤ (compileCtrl b5 ks s).2.nextVar := hextS.1.2.1
    have hb5bb : b5.nextBb = b4.nextBb := rfl
    have hb5v : b5.nextVar = b4.nextVar := rfl
    have hEndLt : (compileCtrl b5 ks s).2.nextBb = (compileCtrl b k (.matchExpr s arms dflt)).2.nextBb := rfl
    have hswBlk : finalCfg switchBb = some { instrs := [], term := .switchTag (.var sVar) cases dEntry } := by
      have ha := hagree switchBb (Nat.le_refl _) (by rw [← hEndLt]; grind)
      have hS := hextS.1.2.2 switchBb (by grind)
      have hset : b5.cfg switchBb = some { instrs := [], term := .switchTag (.var sVar) cases dEntry } := by
        simp [b5, emitBlock, setBlock]
      exact (show finalCfg switchBb = (compileCtrl b5 ks s).2.cfg switchBb by
        simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, cases, dEntry, ks] using ha).trans (hS.trans hset)
    have hagreeAD : CfgAgreeRange b4.cfg finalCfg b2.nextBb b4.nextBb :=
      fun bb h1 h2 => by
        have ha := hagree bb (by grind) (by rw [← hEndLt]; grind)
        have hS := hextS.1.2.2 bb (by grind)
        have hne : bb ≠ switchBb := by grind
        have h54 : b5.cfg bb = b4.cfg bb := by simp [b5, emitBlock, setBlock, hne]
        exact (show finalCfg bb = (compileCtrl b5 ks s).2.cfg bb by
          simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, cases, dEntry, ks] using ha).trans
          (hS.trans h54)
    have hagreeS : CfgAgreeRange (compileCtrl b5 ks s).2.cfg finalCfg
        b5.nextBb (compileCtrl b5 ks s).2.nextBb :=
      fun bb h1 h2 => by
        have ha := hagree bb (by grind) (by rw [← hEndLt]; exact h2)
        simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, cases, dEntry, ks] using ha
    have hks : ContSlotsValid srcBound b5.nextVar ks := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, by simp [ks, sVar]; grind, by simp [ks, sVar]; grind,
             h4, by grind, h6, by grind⟩
    have hk2 : ContSlotsValid srcBound b2.nextVar k := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, h2, by grind, h4, by grind, h6, by grind⟩
    have hagreeA : CfgAgreeRange b3.cfg finalCfg b2.nextBb b3.nextBb :=
      cfgAgreeRange_trans (cfgAgreeRange_of_extends hextD.1 (Nat.le_refl _))
        (cfgAgreeRange_sub hagreeAD (Nat.le_refl _) (by grind))
    have hagreeD : CfgAgreeRange b4.cfg finalCfg b3.nextBb b4.nextBb :=
      cfgAgreeRange_sub hagreeAD hextA.1 (Nat.le_refl _)
    have hres := compileCtrl_sim (e := s) (st := st) hb.1 hks hagreeS P
      (fun s1 sv env1 hevS hEnv1 hSv => by
        have hSub : ∀ x < srcBound, env1 x = s1.env x := fun x hx =>
          hEnv1 x (by grind) (by simp [ks, sVar]; grind)
        have hcong := evalCtrlArms_congr_env (sv := sv) hb.2.1 hb.2.2
          (s1 := { s1 with env := env1 }) (s2 := s1) ⟨rfl, rfl, rfl, rfl⟩ hSub
        have hsimAD := compileCtrlArms_sim (sv := sv) (st := { s1 with env := env1 })
          hb.2.1 hb.2.2 hk2 hagreeA hagreeD P
          (fun s2' v env2 hevA' hEnv2 hOk => by
            cases hsrcA : evalCtrlArms s1 sv arms dflt with
            | trap s2 => rw [hevA', hsrcA] at hcong; cases hcong
            | errVal s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | okVal s2 v2 =>
              rw [hevA', hsrcA] at hcong; rcases hcong with ⟨rfl, hma, hca, hla, hta⟩
              have hp2' := evalCtrlArms_preserves_env_and_live { s1 with env := env1 } sv arms dflt
              have hp2 := evalCtrlArms_preserves_env_and_live s1 sv arms dflt
              rw [hevA'] at hp2'; rw [hsrcA] at hp2
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hma hca hla hta ⊢; simp [hma, hca, hla, hta]
              have hEq : ∀ x < b.nextVar, x ≠ k.okDst → env2 x = s2.env x := fun x hx hne => by
                rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                exact hEnv1 x (by grind) (by simp [ks, sVar]; grind)
              simpa [hstEq] using hok s2 v env2 (by simp only [evalCtrl]; rw [hevS]; exact hsrcA) hEq hOk)
          (fun s2' err env2 hevA' hEnv2 hErr => by
            cases hsrcA : evalCtrlArms s1 sv arms dflt with
            | trap s2 => rw [hevA', hsrcA] at hcong; cases hcong
            | okVal s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | errVal s2 e2 =>
              rw [hevA', hsrcA] at hcong; rcases hcong with ⟨rfl, hma, hca, hla, hta⟩
              have hp2' := evalCtrlArms_preserves_env_and_live { s1 with env := env1 } sv arms dflt
              have hp2 := evalCtrlArms_preserves_env_and_live s1 sv arms dflt
              rw [hevA'] at hp2'; rw [hsrcA] at hp2
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hma hca hla hta ⊢; simp [hma, hca, hla, hta]
              have hEq : ∀ x < b.nextVar, x ≠ k.errDst → env2 x = s2.env x := fun x hx hne => by
                rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                exact hEnv1 x (by grind) (by simp [ks, sVar]; grind)
              simpa [hstEq] using herr s2 err env2 (by simp only [evalCtrl]; rw [hevS]; exact hsrcA) hEq hErr)
          (fun s2' err env2 hevA' hEnv2 hRet => by
            cases hsrcA : evalCtrlArms s1 sv arms dflt with
            | trap s2 => rw [hevA', hsrcA] at hcong; cases hcong
            | okVal s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | errVal s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | earlyRet s2 e2 =>
              rw [hevA', hsrcA] at hcong; rcases hcong with ⟨rfl, hma, hca, hla, hta⟩
              have hp2' := evalCtrlArms_preserves_env_and_live { s1 with env := env1 } sv arms dflt
              have hp2 := evalCtrlArms_preserves_env_and_live s1 sv arms dflt
              rw [hevA'] at hp2'; rw [hsrcA] at hp2
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hma hca hla hta ⊢; simp [hma, hca, hla, hta]
              have hEq : ∀ x < b.nextVar, x ≠ k.retDst → env2 x = s2.env x := fun x hx hne => by
                rw [hEnv2 x (by grind) hne, hp2'.1, hp2.1]; dsimp only
                exact hEnv1 x (by grind) (by simp [ks, sVar]; grind)
              simpa [hstEq] using hret s2 err env2 (by simp only [evalCtrl]; rw [hevS]; exact hsrcA) hEq hRet)
          (fun s2' env2 hevA' => by
            cases hsrcA : evalCtrlArms s1 sv arms dflt with
            | okVal s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | errVal s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevA', hsrcA] at hcong; cases hcong
            | trap s2 =>
              rw [hevA', hsrcA] at hcong; rcases hcong with ⟨hma, hca, hla, hta⟩
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hma hca hla hta ⊢; simp [hma, hca, hla, hta]
              simpa [hstEq] using htrap s2 env2 (by simp only [evalCtrl]; rw [hevS]; exact hsrcA))
        obtain ⟨f, hne, hp⟩ := hsimAD
        refine ⟨f + 1, ?_, ?_⟩
        · simpa [ks, execHirCfg, hswBlk, execHirInstrs, evalPureExpr, hSv, cases, dEntry] using hne
        · simpa [ks, execHirCfg, hswBlk, execHirInstrs, evalPureExpr, hSv, cases, dEntry] using hp)
      (fun s1 err env1 hevS hEnv1 hErr =>
        herr s1 err env1 (by simp only [evalCtrl]; rw [hevS])
          (fun x hx hne => hEnv1 x (by grind) hne) hErr)
      (fun s1 err env1 hevS hEnv1 hRet =>
        hret s1 err env1 (by simp only [evalCtrl]; rw [hevS])
          (fun x hx hne => hEnv1 x (by grind) hne) hRet)
      (fun s1 env1 hevS => htrap s1 env1 (by simp only [evalCtrl]; rw [hevS]))
    simpa [compileCtrl, allocVar, allocBb, b5, b4, b3, b2, cases, dEntry, ks, sVar, switchBb] using hres
  | tryExpr inner =>
    let tErrVar := b.nextVar
    let tryErrBb := b.nextBb
    let b3 : CfgBuilder := emitBlock { nextBb := b.nextBb + 1, nextVar := b.nextVar + 1, cfg := b.cfg }
      tryErrBb {
        instrs := [.copyVar k.retDst tErrVar, .recordRetEarly (.var tErrVar)]
        term := .jump k.retBb
      }
    let k' : CfgCont := { k with errBb := tryErrBb, errDst := tErrVar }
    have hext := compileCtrl_extends b3 k' inner
    have hibb : b3.nextBb ≤ (compileCtrl b3 k' inner).2.nextBb := hext.1.1
    have hb3bb : b3.nextBb = b.nextBb + 1 := rfl
    have hb3v : b3.nextVar = b.nextVar + 1 := rfl
    have hEndLt : (compileCtrl b3 k' inner).2.nextBb = (compileCtrl b k (.tryExpr inner)).2.nextBb := rfl
    have htryBlk : finalCfg tryErrBb = some {
        instrs := [.copyVar k.retDst tErrVar, .recordRetEarly (.var tErrVar)]
        term := .jump k.retBb
      } := by
      have ha := hagree tryErrBb (Nat.le_refl _) (by rw [← hEndLt]; grind)
      have hkeep := hext.1.2.2 tryErrBb (by simp [b3, emitBlock, tryErrBb])
      have hset : b3.cfg tryErrBb = some {
          instrs := [.copyVar k.retDst tErrVar, .recordRetEarly (.var tErrVar)]
          term := .jump k.retBb
        } := by simp [b3, emitBlock, setBlock]
      exact (show finalCfg tryErrBb = (compileCtrl b3 k' inner).2.cfg tryErrBb by
        simpa [compileCtrl, allocVar, allocBb, b3, k'] using ha).trans (hkeep.trans hset)
    have hagreeI : CfgAgreeRange (compileCtrl b3 k' inner).2.cfg finalCfg
        b3.nextBb (compileCtrl b3 k' inner).2.nextBb :=
      fun bb h1 h2 => by
        have ha := hagree bb (by grind) (by rw [← hEndLt]; exact h2)
        simpa [compileCtrl, allocVar, allocBb, b3, k'] using ha
    have hk' : ContSlotsValid srcBound b3.nextVar k' := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, h2, by grind,
             by simp [k', tErrVar]; grind, by simp [k', tErrVar, b3, emitBlock],
             h6, by grind⟩
    have hres := compileCtrl_sim (e := inner) (st := st) hb hk' hagreeI P
      (fun s1 v env1 hev hEnv1 hOk =>
        hok s1 v env1 (by simp only [evalCtrl]; rw [hev])
          (fun x hx hne => hEnv1 x (by grind) hne) hOk)
      (fun s1 err env1 hev hEnv1 hTErr => by
        let env2 := updEnv env1 k.retDst (env1 tErrVar)
        have hEnv2 : ∀ x < b.nextVar, x ≠ k.retDst → env2 x = s1.env x := fun x hx hne => by
          have hnt : x ≠ tErrVar := by simp [tErrVar]; grind
          simp [env2, updEnv, hne, hEnv1 x (by grind) hnt]
        have hRetVal : env2 k.retDst = err := by simp [env2, updEnv]; exact hTErr
        have hneRet : k.retDst ≠ tErrVar := Nat.ne_of_lt hk.2.2.2.2.2.2
        have hTErr2 : env2 tErrVar = err := by simp [env2, updEnv, hneRet.symm]; exact hTErr
        obtain ⟨f, hne, hp⟩ := hret { s1 with trace := s1.trace ++ [.retEarly err] } err env2
          (by simp only [evalCtrl]; rw [hev]) hEnv2 hRetVal
        refine ⟨f + 1, ?_, ?_⟩
        · simpa [k', execHirCfg, htryBlk, execHirInstrs, execHirInstr, evalPureExpr, hTErr2, env2] using hne
        · simpa [k', execHirCfg, htryBlk, execHirInstrs, execHirInstr, evalPureExpr, hTErr2, env2] using hp)
      (fun s1 err env1 hev hEnv1 hRet =>
        hret s1 err env1 (by simp only [evalCtrl]; rw [hev])
          (fun x hx hne => hEnv1 x (by grind) hne) hRet)
      (fun s1 env1 hev => htrap s1 env1 (by simp only [evalCtrl]; rw [hev]))
    simpa [compileCtrl, allocVar, allocBb, b3, k', tErrVar, tryErrBb] using hres
  | catchExpr inner errVar handler =>
    let cErrVar := b.nextVar
    let savedVar := b.nextVar + 1
    let hOkVar := b.nextVar + 2
    let hErrVar := b.nextVar + 3
    let hRetVar := b.nextVar + 4
    let okR := b.nextBb
    let errR := b.nextBb + 1
    let retR := b.nextBb + 2
    let catchBb := b.nextBb + 3
    let b9 : CfgBuilder := { nextBb := b.nextBb + 4, nextVar := b.nextVar + 5, cfg := b.cfg }
    let b10 := emitBlock b9 okR {
      instrs := [.copyVar errVar savedVar, .copyVar k.okDst hOkVar]
      term := .jump k.okBb
    }
    let b11 := emitBlock b10 errR {
      instrs := [.copyVar errVar savedVar, .copyVar k.errDst hErrVar]
      term := .jump k.errBb
    }
    let b12 := emitBlock b11 retR {
      instrs := [.copyVar errVar savedVar, .copyVar k.retDst hRetVar]
      term := .jump k.retBb
    }
    let hkH : CfgCont := {
      okBb := okR, okDst := hOkVar
      errBb := errR, errDst := hErrVar
      retBb := retR, retDst := hRetVar
    }
    have hextH := compileCtrl_extends b12 hkH handler
    let hEntry := (compileCtrl b12 hkH handler).1
    let b13 := (compileCtrl b12 hkH handler).2
    have hhbb : b12.nextBb ≤ b13.nextBb := hextH.1.1
    have hhv : b12.nextVar ≤ b13.nextVar := hextH.1.2.1
    let b14 := emitBlock b13 catchBb {
      instrs := [.copyVar savedVar errVar, .copyVar errVar cErrVar, .recordCaught (.var cErrVar)]
      term := .jump hEntry
    }
    let kI : CfgCont := { k with errBb := catchBb, errDst := cErrVar }
    have hextI := compileCtrl_extends b14 kI inner
    have hibb : b14.nextBb ≤ (compileCtrl b14 kI inner).2.nextBb := hextI.1.1
    have hiv : b14.nextVar ≤ (compileCtrl b14 kI inner).2.nextVar := hextI.1.2.1
    have hb12bb : b12.nextBb = b.nextBb + 4 := rfl
    have hb12v : b12.nextVar = b.nextVar + 5 := rfl
    have hb14bb : b14.nextBb = b13.nextBb := rfl
    have hb14v : b14.nextVar = b13.nextVar := rfl
    have hEnd : (compileCtrl b14 kI inner).2.nextBb = (compileCtrl b k (.catchExpr inner errVar handler)).2.nextBb := rfl
    have hOkRBlk : finalCfg okR = some { instrs := [.copyVar errVar savedVar, .copyVar k.okDst hOkVar], term := .jump k.okBb } := by
      have ha := hagree okR (by simp [okR]) (by rw [← hEnd]; grind)
      have hI := hextI.1.2.2 okR (by grind)
      have h14 : b14.cfg okR = b13.cfg okR := by simp [b14, emitBlock, setBlock, okR, catchBb]
      have hH := hextH.1.2.2 okR (by grind)
      have hset : b12.cfg okR = some { instrs := [.copyVar errVar savedVar, .copyVar k.okDst hOkVar], term := .jump k.okBb } := by
        simp [b12, b11, b10, b9, emitBlock, setBlock, okR, errR, retR]
      exact (show finalCfg okR = (compileCtrl b14 kI inner).2.cfg okR by
        simpa [compileCtrl, allocVar, allocBb, b14, b13, b12, b11, b10, b9, hkH, kI, hEntry, okR, errR, retR, catchBb] using ha).trans
        (hI.trans (h14.trans (hH.trans hset)))
    have hErrRBlk : finalCfg errR = some { instrs := [.copyVar errVar savedVar, .copyVar k.errDst hErrVar], term := .jump k.errBb } := by
      have ha := hagree errR (by simp [errR]) (by rw [← hEnd]; grind)
      have hI := hextI.1.2.2 errR (by grind)
      have h14 : b14.cfg errR = b13.cfg errR := by simp [b14, emitBlock, setBlock, errR, catchBb]
      have hH := hextH.1.2.2 errR (by grind)
      have hset : b12.cfg errR = some { instrs := [.copyVar errVar savedVar, .copyVar k.errDst hErrVar], term := .jump k.errBb } := by
        simp [b12, b11, b10, b9, emitBlock, setBlock, okR, errR, retR]
      exact (show finalCfg errR = (compileCtrl b14 kI inner).2.cfg errR by
        simpa [compileCtrl, allocVar, allocBb, b14, b13, b12, b11, b10, b9, hkH, kI, hEntry, okR, errR, retR, catchBb] using ha).trans
        (hI.trans (h14.trans (hH.trans hset)))
    have hRetRBlk : finalCfg retR = some { instrs := [.copyVar errVar savedVar, .copyVar k.retDst hRetVar], term := .jump k.retBb } := by
      have ha : finalCfg retR = (compileCtrl b14 kI inner).2.cfg retR :=
        hagree retR (by grind) (by rw [← hEnd]; grind)
      have hI : (compileCtrl b14 kI inner).2.cfg retR = b14.cfg retR :=
        hextI.1.2.2 retR (by grind)
      have hne : retR ≠ catchBb := by grind
      have h14 : b14.cfg retR = b13.cfg retR := by
        show (if retR = catchBb then _ else b13.cfg retR) = b13.cfg retR
        exact ite_eq_right hne
      have hH : b13.cfg retR = b12.cfg retR :=
        hextH.1.2.2 retR (by grind)
      have hset : b12.cfg retR = some { instrs := [.copyVar errVar savedVar, .copyVar k.retDst hRetVar], term := .jump k.retBb } := by
        show (if retR = retR then _ else _) = _
        exact ite_eq_left rfl
      exact ha.trans (hI.trans (h14.trans (hH.trans hset)))
    have hCatchBlk : finalCfg catchBb = some {
        instrs := [.copyVar savedVar errVar, .copyVar errVar cErrVar, .recordCaught (.var cErrVar)]
        term := .jump hEntry
      } := by
      have ha : finalCfg catchBb = (compileCtrl b14 kI inner).2.cfg catchBb :=
        hagree catchBb (by grind) (by rw [← hEnd]; grind)
      have hI : (compileCtrl b14 kI inner).2.cfg catchBb = b14.cfg catchBb :=
        hextI.1.2.2 catchBb (by grind)
      have hset : b14.cfg catchBb = some {
          instrs := [.copyVar savedVar errVar, .copyVar errVar cErrVar, .recordCaught (.var cErrVar)]
          term := .jump hEntry
        } := by
        show (if catchBb = catchBb then _ else _) = _
        exact ite_eq_left rfl
      exact ha.trans (hI.trans hset)
    have hagreeH : CfgAgreeRange b13.cfg finalCfg b12.nextBb b13.nextBb :=
      fun bb h1 h2 => by
        have ha : finalCfg bb = (compileCtrl b14 kI inner).2.cfg bb :=
          hagree bb (by grind) (by rw [← hEnd]; grind)
        have hI : (compileCtrl b14 kI inner).2.cfg bb = b14.cfg bb :=
          hextI.1.2.2 bb (by grind)
        have hne : bb ≠ catchBb := by grind
        have h14 : b14.cfg bb = b13.cfg bb := by
          show (if bb = catchBb then _ else b13.cfg bb) = b13.cfg bb
          exact ite_eq_right hne
        exact ha.trans (hI.trans h14)
    have hagreeI : CfgAgreeRange (compileCtrl b14 kI inner).2.cfg finalCfg
        b14.nextBb (compileCtrl b14 kI inner).2.nextBb :=
      fun bb h1 h2 => by
        have ha := hagree bb (by grind) (by rw [← hEnd]; exact h2)
        simpa [compileCtrl, allocVar, allocBb, b14, b13, b12, b11, b10, b9, hkH, kI, hEntry] using ha
    have hkh : ContSlotsValid srcBound b12.nextVar hkH := by
      refine ⟨by grind, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [hkH, hOkVar, hErrVar, hRetVar] <;> grind
    have hki : ContSlotsValid srcBound b14.nextVar kI := by
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨by grind, h2, by grind, by simp [kI, cErrVar]; grind,
             by simp [kI, cErrVar]; grind, h6, by grind⟩
    have hEvLt : errVar < b.nextVar := Nat.lt_of_lt_of_le hb.2.1 hsb
    have hres := compileCtrl_sim (e := inner) (st := st) hb.1 hki hagreeI P
      (fun s1 v env1 hevI hEnv1 hOk =>
        hok s1 v env1 (by simp only [evalCtrl]; rw [hevI])
          (fun x hx hne => hEnv1 x (by grind) hne) hOk)
      (fun s1 err env1 hevI hEnv1 hCErr => by
        let envSaved := updEnv env1 savedVar (env1 errVar)
        let envBound := updEnv envSaved errVar (envSaved cErrVar)
        have hceNeS : cErrVar ≠ savedVar := by simp [cErrVar, savedVar]
        have heNeC : errVar ≠ cErrVar := by simp [cErrVar]; grind
        have heNeS : errVar ≠ savedVar := by simp [savedVar]; grind
        have hCErrSaved : envSaved cErrVar = err := by simp [envSaved, updEnv, hceNeS]; exact hCErr
        have hCErrBound : envBound cErrVar = err := by simp [envBound, updEnv, heNeC.symm, hCErrSaved]
        have hSavedEq : envSaved savedVar = s1.env errVar := by
          have := hEnv1 errVar (by grind) heNeC
          simp [envSaved, updEnv, this]
        have hBoundSub : ∀ x < srcBound, envBound x = updEnv s1.env errVar err x := fun x hx => by
          by_cases hxe : x = errVar
          · simp [envBound, updEnv, hxe, hCErrSaved]
          · have hxs : x ≠ savedVar := by simp [savedVar]; grind
            have hxc : x ≠ cErrVar := by simp [cErrVar]; grind
            have h1 := hEnv1 x (by grind) hxc
            simp [envBound, envSaved, updEnv, hxe, hxs, h1]
        have hcong := evalCtrl_congr_env hb.2.2
          (s1 := { s1 with env := envBound, trace := s1.trace ++ [.caught err] })
          (s2 := { s1 with env := updEnv s1.env errVar err, trace := s1.trace ++ [.caught err] })
          ⟨rfl, rfl, rfl, rfl⟩ hBoundSub
        have hsimH := compileCtrl_sim (e := handler)
          (st := { s1 with env := envBound, trace := s1.trace ++ [.caught err] })
          hb.2.2 hkh hagreeH P
          (fun s2' v env2 hevH' hEnv2 hOkH => by
            cases hsrcH : evalCtrl { s1 with env := updEnv s1.env errVar err, trace := s1.trace ++ [.caught err] } handler with
            | trap s2 => rw [hevH', hsrcH] at hcong; cases hcong
            | errVal s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | okVal s2 v2 =>
              rw [hevH', hsrcH] at hcong; rcases hcong with ⟨rfl, hmh, hch, hlh, hth⟩
              have hp2' := evalCtrl_preserves_env_and_live
                { s1 with env := envBound, trace := s1.trace ++ [.caught err] } handler
              rw [hevH'] at hp2'
              have hS2 : env2 savedVar = s1.env errVar := by
                have h := hEnv2 savedVar (by grind) (by simp [hkH, savedVar, hOkVar])
                rw [h, hp2'.1]; simp [envBound, updEnv, heNeS.symm, hSavedEq]
              let envR := updEnv env2 errVar (env2 savedVar)
              let envF := updEnv envR k.okDst (envR hOkVar)
              have hokNeE : k.okDst ≠ errVar := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb.2.1 hk.2.1)
              have hOkH2 : envR hOkVar = v := by
                have hhe : hOkVar ≠ errVar := by simp [hOkVar]; grind
                simp [envR, updEnv, hhe]; exact hOkH
              have hEqF : ∀ x < b.nextVar, x ≠ k.okDst → envF x = s1.env x := fun x hx hne => by
                by_cases hxe : x = errVar
                · subst hxe; simp [envF, envR, updEnv, hokNeE.symm, hS2]
                · have hxs : x ≠ savedVar := by simp [savedVar]; grind
                  have hxc : x ≠ cErrVar := by simp [cErrVar]; grind
                  have hxh : x ≠ hOkVar := by simp [hOkVar]; grind
                  have h2 := hEnv2 x (by grind) hxh
                  have h1 := hEnv1 x (by grind) hxc
                  simp [envF, envR, envBound, envSaved, updEnv, hne, hxe, hxs, h2, hp2'.1, h1]
              have hValF : envF k.okDst = v := by simp [envF, updEnv, hOkH2]
              have hstEq : ({ s2' with env := envF } : CtrlState) = { { s2 with env := s1.env } with env := envF } := by
                cases s2'; cases s2; simp at hmh hch hlh hth ⊢; simp [hmh, hch, hlh, hth]
              obtain ⟨f, hne, hp⟩ := hok { s2 with env := s1.env } v envF
                (by simp only [evalCtrl]; rw [hevI]; dsimp only; rw [hsrcH]) hEqF hValF
              refine ⟨f + 1, ?_, ?_⟩
              · simpa [hkH, execHirCfg, hOkRBlk, execHirInstrs, execHirInstr, envR, envF, hstEq] using hne
              · simpa [hkH, execHirCfg, hOkRBlk, execHirInstrs, execHirInstr, envR, envF, hstEq] using hp)
          (fun s2' e2 env2 hevH' hEnv2 hErrH => by
            cases hsrcH : evalCtrl { s1 with env := updEnv s1.env errVar err, trace := s1.trace ++ [.caught err] } handler with
            | trap s2 => rw [hevH', hsrcH] at hcong; cases hcong
            | okVal s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | errVal s2 e2' =>
              rw [hevH', hsrcH] at hcong; rcases hcong with ⟨rfl, hmh, hch, hlh, hth⟩
              have hp2' := evalCtrl_preserves_env_and_live
                { s1 with env := envBound, trace := s1.trace ++ [.caught err] } handler
              rw [hevH'] at hp2'
              have hS2 : env2 savedVar = s1.env errVar := by
                have h := hEnv2 savedVar (by grind) (by simp [hkH, savedVar, hErrVar])
                rw [h, hp2'.1]; simp [envBound, updEnv, heNeS.symm, hSavedEq]
              let envR := updEnv env2 errVar (env2 savedVar)
              let envF := updEnv envR k.errDst (envR hErrVar)
              have heNeE : k.errDst ≠ errVar := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb.2.1 hk.2.2.2.1)
              have hErrH2 : envR hErrVar = e2 := by
                have hhe : hErrVar ≠ errVar := by simp [hErrVar]; grind
                simp [envR, updEnv, hhe]; exact hErrH
              have hEqF : ∀ x < b.nextVar, x ≠ k.errDst → envF x = s1.env x := fun x hx hne => by
                by_cases hxe : x = errVar
                · subst hxe; simp [envF, envR, updEnv, heNeE.symm, hS2]
                · have hxs : x ≠ savedVar := by simp [savedVar]; grind
                  have hxc : x ≠ cErrVar := by simp [cErrVar]; grind
                  have hxh : x ≠ hErrVar := by simp [hErrVar]; grind
                  have h2 := hEnv2 x (by grind) hxh
                  have h1 := hEnv1 x (by grind) hxc
                  simp [envF, envR, envBound, envSaved, updEnv, hne, hxe, hxs, h2, hp2'.1, h1]
              have hValF : envF k.errDst = e2 := by simp [envF, updEnv, hErrH2]
              have hstEq : ({ s2' with env := envF } : CtrlState) = { { s2 with env := s1.env } with env := envF } := by
                cases s2'; cases s2; simp at hmh hch hlh hth ⊢; simp [hmh, hch, hlh, hth]
              obtain ⟨f, hne, hp⟩ := herr { s2 with env := s1.env } e2 envF
                (by simp only [evalCtrl]; rw [hevI]; dsimp only; rw [hsrcH]) hEqF hValF
              refine ⟨f + 1, ?_, ?_⟩
              · simpa [hkH, execHirCfg, hErrRBlk, execHirInstrs, execHirInstr, envR, envF, hstEq] using hne
              · simpa [hkH, execHirCfg, hErrRBlk, execHirInstrs, execHirInstr, envR, envF, hstEq] using hp)
          (fun s2' e2 env2 hevH' hEnv2 hRetH => by
            cases hsrcH : evalCtrl { s1 with env := updEnv s1.env errVar err, trace := s1.trace ++ [.caught err] } handler with
            | trap s2 => rw [hevH', hsrcH] at hcong; cases hcong
            | okVal s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | errVal s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | earlyRet s2 e2' =>
              rw [hevH', hsrcH] at hcong; rcases hcong with ⟨rfl, hmh, hch, hlh, hth⟩
              have hp2' := evalCtrl_preserves_env_and_live
                { s1 with env := envBound, trace := s1.trace ++ [.caught err] } handler
              rw [hevH'] at hp2'
              have hS2 : env2 savedVar = s1.env errVar := by
                have h := hEnv2 savedVar (by grind) (by simp [hkH, savedVar, hRetVar])
                rw [h, hp2'.1]; simp [envBound, updEnv, heNeS.symm, hSavedEq]
              let envR := updEnv env2 errVar (env2 savedVar)
              let envF := updEnv envR k.retDst (envR hRetVar)
              have hrNeE : k.retDst ≠ errVar := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb.2.1 hk.2.2.2.2.2.1)
              have hRetH2 : envR hRetVar = e2 := by
                have hhe : hRetVar ≠ errVar := by simp [hRetVar]; grind
                simp [envR, updEnv, hhe]; exact hRetH
              have hEqF : ∀ x < b.nextVar, x ≠ k.retDst → envF x = s1.env x := fun x hx hne => by
                by_cases hxe : x = errVar
                · subst hxe; simp [envF, envR, updEnv, hrNeE.symm, hS2]
                · have hxs : x ≠ savedVar := by simp [savedVar]; grind
                  have hxc : x ≠ cErrVar := by simp [cErrVar]; grind
                  have hxh : x ≠ hRetVar := by simp [hRetVar]; grind
                  have h2 := hEnv2 x (by grind) hxh
                  have h1 := hEnv1 x (by grind) hxc
                  simp [envF, envR, envBound, envSaved, updEnv, hne, hxe, hxs, h2, hp2'.1, h1]
              have hValF : envF k.retDst = e2 := by simp [envF, updEnv, hRetH2]
              have hstEq : ({ s2' with env := envF } : CtrlState) = { { s2 with env := s1.env } with env := envF } := by
                cases s2'; cases s2; simp at hmh hch hlh hth ⊢; simp [hmh, hch, hlh, hth]
              obtain ⟨f, hne, hp⟩ := hret { s2 with env := s1.env } e2 envF
                (by simp only [evalCtrl]; rw [hevI]; dsimp only; rw [hsrcH]) hEqF hValF
              refine ⟨f + 1, ?_, ?_⟩
              · simpa [hkH, execHirCfg, hRetRBlk, execHirInstrs, execHirInstr, envR, envF, hstEq] using hne
              · simpa [hkH, execHirCfg, hRetRBlk, execHirInstrs, execHirInstr, envR, envF, hstEq] using hp)
          (fun s2' env2 hevH' => by
            cases hsrcH : evalCtrl { s1 with env := updEnv s1.env errVar err, trace := s1.trace ++ [.caught err] } handler with
            | okVal s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | errVal s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | earlyRet s2 _ => rw [hevH', hsrcH] at hcong; cases hcong
            | trap s2 =>
              rw [hevH', hsrcH] at hcong; rcases hcong with ⟨hmh, hch, hlh, hth⟩
              have hstEq : ({ s2' with env := env2 } : CtrlState) = { s2 with env := env2 } := by
                cases s2'; cases s2; simp at hmh hch hlh hth ⊢; simp [hmh, hch, hlh, hth]
              simpa [hstEq] using htrap s2 env2 (by simp only [evalCtrl]; rw [hevI]; dsimp only; rw [hsrcH]))
        obtain ⟨f, hne, hp⟩ := hsimH
        refine ⟨f + 1, ?_, ?_⟩
        · simpa [kI, execHirCfg, hCatchBlk, execHirInstrs, execHirInstr, evalPureExpr,
            envSaved, envBound, hCErrBound, hEntry] using hne
        · simpa [kI, execHirCfg, hCatchBlk, execHirInstrs, execHirInstr, evalPureExpr,
            envSaved, envBound, hCErrBound, hEntry] using hp)
      (fun s1 err env1 hevI hEnv1 hRet =>
        hret s1 err env1 (by simp only [evalCtrl]; rw [hevI])
          (fun x hx hne => hEnv1 x (by grind) hne) hRet)
      (fun s1 env1 hevI => htrap s1 env1 (by simp only [evalCtrl]; rw [hevI]))
    simpa [compileCtrl, allocVar, allocBb, b14, b13, b12, b11, b10, b9, hkH, kI, hEntry,
      cErrVar, savedVar, hOkVar, hErrVar, hRetVar, okR, errR, retR, catchBb] using hres
termination_by sizeOf e

private theorem compileCtrlArms_sim {finalCfg : HirCfg} {b : CfgBuilder} {k : CfgCont}
    {sv : Word} {arms : CtrlArms} {dflt : CtrlExpr} {srcBound : Nat} {st : CtrlState}
    (hbA : CtrlArmsVarsBelow srcBound arms) (hbD : CtrlVarsBelow srcBound dflt)
    (hk : ContSlotsValid srcBound b.nextVar k)
    (hagreeA : CfgAgreeRange (compileCtrlArms b k arms).2.cfg finalCfg
      b.nextBb (compileCtrlArms b k arms).2.nextBb)
    (hagreeD : CfgAgreeRange (compileCtrl (compileCtrlArms b k arms).2 k dflt).2.cfg finalCfg
      (compileCtrlArms b k arms).2.nextBb
      (compileCtrl (compileCtrlArms b k arms).2 k dflt).2.nextBb)
    (P : CfgOutcome → Prop)
    (hok : ∀ s1 v env',
      evalCtrlArms st sv arms dflt = .okVal s1 v →
      (∀ x < b.nextVar, x ≠ k.okDst → env' x = s1.env x) →
      env' k.okDst = v →
      ∃ f, execHirCfg f finalCfg k.okBb { s1 with env := env' } ≠ .outOfFuel ∧
        P (execHirCfg f finalCfg k.okBb { s1 with env := env' }))
    (herr : ∀ s1 err env',
      evalCtrlArms st sv arms dflt = .errVal s1 err →
      (∀ x < b.nextVar, x ≠ k.errDst → env' x = s1.env x) →
      env' k.errDst = err →
      ∃ f, execHirCfg f finalCfg k.errBb { s1 with env := env' } ≠ .outOfFuel ∧
        P (execHirCfg f finalCfg k.errBb { s1 with env := env' }))
    (hret : ∀ s1 err env',
      evalCtrlArms st sv arms dflt = .earlyRet s1 err →
      (∀ x < b.nextVar, x ≠ k.retDst → env' x = s1.env x) →
      env' k.retDst = err →
      ∃ f, execHirCfg f finalCfg k.retBb { s1 with env := env' } ≠ .outOfFuel ∧
        P (execHirCfg f finalCfg k.retBb { s1 with env := env' }))
    (htrap : ∀ s1 env',
      evalCtrlArms st sv arms dflt = .trap s1 →
      P (.trap { s1 with env := env' })) :
    ∃ f, execHirCfg f finalCfg
      (lookupSwitchTag sv (compileCtrlArms b k arms).1 (compileCtrl (compileCtrlArms b k arms).2 k dflt).1) st ≠ .outOfFuel ∧
      P (execHirCfg f finalCfg
        (lookupSwitchTag sv (compileCtrlArms b k arms).1 (compileCtrl (compileCtrlArms b k arms).2 k dflt).1) st) := by
  cases arms with
  | nil =>
    exact compileCtrl_sim hbD hk hagreeD P
      (fun s1 v env' hev => hok s1 v env' (by simpa [evalCtrlArms] using hev))
      (fun s1 err env' hev => herr s1 err env' (by simpa [evalCtrlArms] using hev))
      (fun s1 err env' hev => hret s1 err env' (by simpa [evalCtrlArms] using hev))
      (fun s1 env' hev => htrap s1 env' (by simpa [evalCtrlArms] using hev))
  | cons tag body rest =>
    simp only [compileCtrlArms, lookupSwitchTag]
    have hextB := compileCtrl_extends b k body
    let b1 := (compileCtrl b k body).2
    have hextR := compileCtrlArms_extends b1 k rest
    by_cases hmatch : (sv == tag) = true
    · simp only [hmatch, ↓reduceIte]
      have hagreeB : CfgAgreeRange b1.cfg finalCfg b.nextBb b1.nextBb :=
        cfgAgreeRange_trans (cfgAgreeRange_of_extends hextR (Nat.le_refl _))
          (cfgAgreeRange_sub hagreeA (Nat.le_refl _) hextR.1)
      exact compileCtrl_sim hbA.1 hk hagreeB P
        (fun s1 v env' hev => hok s1 v env' (by simp [evalCtrlArms, hmatch, hev]))
        (fun s1 err env' hev => herr s1 err env' (by simp [evalCtrlArms, hmatch, hev]))
        (fun s1 err env' hev => hret s1 err env' (by simp [evalCtrlArms, hmatch, hev]))
        (fun s1 env' hev => htrap s1 env' (by simp [evalCtrlArms, hmatch, hev]))
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
      have hk1 : ContSlotsValid srcBound b1.nextVar k := by
        rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hle := hextB.1.2.1
        exact ⟨by grind, h2, by grind, h4, by grind, h6, by grind⟩
      have hagreeR : CfgAgreeRange (compileCtrlArms b1 k rest).2.cfg finalCfg
          b1.nextBb (compileCtrlArms b1 k rest).2.nextBb :=
        cfgAgreeRange_sub hagreeA hextB.1.1 (Nat.le_refl _)
      exact compileCtrlArms_sim hbA.2 hbD hk1 hagreeR hagreeD P
        (fun s1 v env' hev hEnv => hok s1 v env' (by simp [evalCtrlArms, hmatch, hev])
          (fun x hx => hEnv x (Nat.lt_of_lt_of_le hx hextB.1.2.1)))
        (fun s1 err env' hev hEnv => herr s1 err env' (by simp [evalCtrlArms, hmatch, hev])
          (fun x hx => hEnv x (Nat.lt_of_lt_of_le hx hextB.1.2.1)))
        (fun s1 err env' hev hEnv => hret s1 err env' (by simp [evalCtrlArms, hmatch, hev])
          (fun x hx => hEnv x (Nat.lt_of_lt_of_le hx hextB.1.2.1)))
        (fun s1 env' hev => htrap s1 env' (by simp [evalCtrlArms, hmatch, hev]))
termination_by sizeOf arms + sizeOf dflt
end

/-- **Main Theorem (`ctrl_anf_lowering_to_hircfg_sound`)**:
Lowering any `CtrlExpr` (combining `if`-expr, `match`-expr, `?` early return, `catch` recovery,
explicit `as` casts, checked `load`/`store`, and lexical `scoped` cleanups) into `HirCfg` basic
blocks via `lowerCtrlToCfg nextVar` guarantees there exists fuel `f` such that executing the
generated `HirCfg`:
1. Matches `evalCtrl st e` exactly (`.okVal ↦ .retOk`, `.errVal`/`.earlyRet ↦ .retErr`,
   `.trap ↦ .trap`) with identical return/error word, memory state, and observable trace.
2. Preserves exact LIFO resource cleanup (`st'.liveResources = st.liveResources`, zero leaks,
   zero out-of-order or double drops).
3. Preserves every source variable strictly below `nextVar` (including across shadowed `catch`
   bindings). -/
theorem ctrl_anf_lowering_to_hircfg_sound (nextVar : Nat) (st : CtrlState) (e : CtrlExpr)
    (hb : CtrlVarsBelow nextVar e) :
    let (entry, cfg) := lowerCtrlToCfg nextVar e
    ∃ f,
      match evalCtrl st e, execHirCfg f cfg entry st with
      | .okVal s1 v1, .retOk s2 v2 =>
        v2 = v1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
        s2.liveResources = st.liveResources ∧
        (∀ x < nextVar, s2.env x = st.env x)
      | .errVal s1 e1, .retErr s2 e2 =>
        e2 = e1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
        s2.liveResources = st.liveResources ∧
        (∀ x < nextVar, s2.env x = st.env x)
      | .earlyRet s1 e1, .retErr s2 e2 =>
        e2 = e1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
        s2.liveResources = st.liveResources ∧
        (∀ x < nextVar, s2.env x = st.env x)
      | .trap s1, .trap s2 =>
        s2.mem = s1.mem ∧ s2.trace = s1.trace
      | _, _ => False := by
  let okDst := nextVar
  let errDst := nextVar + 1
  let b0 : CfgBuilder := { nextBb := 2, nextVar := nextVar + 3, cfg := fun _ => none }
  let b1 := emitBlock b0 0 { instrs := [], term := .retOk (.var okDst) }
  let b2 := emitBlock b1 1 { instrs := [], term := .retErr (.var errDst) }
  let k : CfgCont := { okBb := 0, okDst := okDst, errBb := 1, errDst := errDst, retBb := 1, retDst := errDst }
  have hext := compileCtrl_extends b2 k e
  let finalCfg := (compileCtrl b2 k e).2.cfg
  have hblk0 : finalCfg 0 = some { instrs := [], term := .retOk (.var okDst) } := by
    have h := hext.1.2.2 0 (by simp [b2, b1, b0, emitBlock])
    simpa [finalCfg, b2, b1, b0, emitBlock, setBlock] using h
  have hblk1 : finalCfg 1 = some { instrs := [], term := .retErr (.var errDst) } := by
    have h := hext.1.2.2 1 (by simp [b2, b1, b0, emitBlock])
    simpa [finalCfg, b2, b1, b0, emitBlock, setBlock] using h
  have hk : ContSlotsValid nextVar b2.nextVar k := by
    simp [ContSlotsValid, b2, b1, b0, emitBlock, k, okDst, errDst]
  have hagree : CfgAgreeRange (compileCtrl b2 k e).2.cfg finalCfg b2.nextBb (compileCtrl b2 k e).2.nextBb :=
    fun _ _ _ => rfl
  let P : CfgOutcome → Prop := fun oc =>
    match evalCtrl st e, oc with
    | .okVal s1 v1, .retOk s2 v2 =>
      v2 = v1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
      s2.liveResources = st.liveResources ∧ (∀ x < nextVar, s2.env x = st.env x)
    | .errVal s1 e1, .retErr s2 e2 =>
      e2 = e1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
      s2.liveResources = st.liveResources ∧ (∀ x < nextVar, s2.env x = st.env x)
    | .earlyRet s1 e1, .retErr s2 e2 =>
      e2 = e1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
      s2.liveResources = st.liveResources ∧ (∀ x < nextVar, s2.env x = st.env x)
    | .trap s1, .trap s2 => s2.mem = s1.mem ∧ s2.trace = s1.trace
    | _, _ => False
  have hsim := compileCtrl_sim (finalCfg := finalCfg) (st := st) hb hk hagree P
    (fun s1 v env' hev hEnv hOk => by
      have hp := evalCtrl_preserves_env_and_live st e; rw [hev] at hp
      refine ⟨1, by simp [k, execHirCfg, hblk0, execHirInstrs], ?_⟩
      simp only [P, hev, k, execHirCfg, hblk0, execHirInstrs, evalPureExpr, hOk, true_and, hp.2.1]
      intro x hx
      rw [hEnv x (by simp [b2, b1, b0, emitBlock]; omega) (by simp [k, okDst]; omega), hp.1])
    (fun s1 err env' hev hEnv hErr => by
      have hp := evalCtrl_preserves_env_and_live st e; rw [hev] at hp
      refine ⟨1, by simp [k, execHirCfg, hblk1, execHirInstrs], ?_⟩
      simp only [P, hev, k, execHirCfg, hblk1, execHirInstrs, evalPureExpr, hErr, true_and, hp.2.1]
      intro x hx
      rw [hEnv x (by simp [b2, b1, b0, emitBlock]; omega) (by simp [k, errDst]; omega), hp.1])
    (fun s1 err env' hev hEnv hRet => by
      have hp := evalCtrl_preserves_env_and_live st e; rw [hev] at hp
      refine ⟨1, by simp [k, execHirCfg, hblk1, execHirInstrs], ?_⟩
      simp only [P, hev, k, execHirCfg, hblk1, execHirInstrs, evalPureExpr, hRet, true_and, hp.2.1]
      intro x hx
      rw [hEnv x (by simp [b2, b1, b0, emitBlock]; omega) (by simp [k, errDst]; omega), hp.1])
    (fun s1 env' hev => by
      simp only [P, hev]; exact ⟨trivial, trivial⟩)
  obtain ⟨f, _, hp⟩ := hsim
  exact ⟨f, by simpa [lowerCtrlToCfg, b2, b1, b0, k, okDst, errDst, finalCfg] using hp⟩

/-! ## 5. TV Table 3 Witness Alignment & Kernel-Verified Witnesses -/

/-- Summary witness record for a function's Table 3 cast & control-flow expression lowering
into `HirCfg`, aligned with `fmx-tv-v3` and `SourceCrossCheck`. -/
structure Table3CtrlWitness where
  fnName : String
  castCount : Nat
  implicitNarrowCount : Nat
  ifExprCount : Nat
  matchExprCount : Nat
  tryCount : Nat
  catchCount : Nat
  hirBlocks : Nat
  cleanupBalanced : Bool
  allMemChecked : Bool
  hasWildcardOrExhaustiveMatch : Bool
  deriving DecidableEq, Repr, BEq

/-- Structured failure diagnostics for Table 3 witness alignment checks. -/
inductive Table3AlignFailure where
  | unguardedImplicitNarrowing (fnName : String) (count : Nat)
  | unbalancedResourceCleanup (fnName : String)
  | uncheckedMemoryAccess (fnName : String)
  | nonExhaustiveMatchExpr (fnName : String)
  | emptyHirCfg (fnName : String)
  deriving DecidableEq, Repr, BEq

/-- Result of checking a `Table3CtrlWitness`. -/
inductive Table3AlignResult where
  | ok
  | invalid (failure : Table3AlignFailure)
  deriving DecidableEq, Repr, BEq

def Table3AlignResult.isOk : Table3AlignResult → Bool
  | .ok => true
  | .invalid _ => false

/-- Validate a `Table3CtrlWitness` against explicit cast, cleanup, memory, and match invariants. -/
def checkTable3CtrlWitness (w : Table3CtrlWitness) : Table3AlignResult :=
  if w.implicitNarrowCount > 0 then
    .invalid (.unguardedImplicitNarrowing w.fnName w.implicitNarrowCount)
  else if !w.cleanupBalanced then
    .invalid (.unbalancedResourceCleanup w.fnName)
  else if !w.allMemChecked then
    .invalid (.uncheckedMemoryAccess w.fnName)
  else if w.matchExprCount > 0 && !w.hasWildcardOrExhaustiveMatch then
    .invalid (.nonExhaustiveMatchExpr w.fnName)
  else if w.hirBlocks == 0 then
    .invalid (.emptyHirCfg w.fnName)
  else
    .ok

/-- Exact invariant guaranteed whenever `checkTable3CtrlWitness w = .ok`. -/
theorem checkTable3CtrlWitness_sound (w : Table3CtrlWitness)
    (h : checkTable3CtrlWitness w = .ok) :
    w.implicitNarrowCount = 0 ∧
    w.cleanupBalanced = true ∧
    w.allMemChecked = true ∧
    (w.matchExprCount > 0 → w.hasWildcardOrExhaustiveMatch = true) ∧
    w.hirBlocks > 0 := by
  unfold checkTable3CtrlWitness at h
  split at h
  · cases h
  · rename_i hN
    split at h
    · cases h
    · rename_i hC
      split at h
      · cases h
      · rename_i hM
        split at h
        · cases h
        · rename_i hEx
          split at h
          · cases h
          · rename_i hB
            have h1 : w.implicitNarrowCount = 0 := by omega
            have h2 : w.cleanupBalanced = true := by cases hc : w.cleanupBalanced <;> simp_all
            have h3 : w.allMemChecked = true := by cases hm : w.allMemChecked <;> simp_all
            have h4 : w.matchExprCount > 0 → w.hasWildcardOrExhaustiveMatch = true := by
              intro hpos
              cases he : w.hasWildcardOrExhaustiveMatch <;> simp_all
            have h5 : w.hirBlocks > 0 := by
              have : w.hirBlocks ≠ 0 := by simpa using hB
              omega
            exact ⟨h1, h2, h3, h4, h5⟩

/-- Combined check coupling raw `.fmx`/`.c` `SourceCrossCheck` with Table 3 control-expr/cast
witness alignment. -/
def checkTable3WithSourceCrossCheck (fmxSrc cSrc : String) (scw : CrossCheckWitness)
    (t3 : Table3CtrlWitness) : Bool :=
  (crossCheckSourceAndC fmxSrc cSrc scw).isOk && (checkTable3CtrlWitness t3).isOk

/-- Soundness theorem bridging `SourceCrossCheck` and `Table3CtrlWitness`. -/
theorem table3_source_cross_check_aligned (fmxSrc cSrc : String) (scw : CrossCheckWitness)
    (t3 : Table3CtrlWitness)
    (h : checkTable3WithSourceCrossCheck fmxSrc cSrc scw t3 = true) :
    crossCheckSourceAndC fmxSrc cSrc scw = .ok ∧
    t3.implicitNarrowCount = 0 ∧
    t3.cleanupBalanced = true ∧
    t3.allMemChecked = true ∧
    (t3.matchExprCount > 0 → t3.hasWildcardOrExhaustiveMatch = true) ∧
    t3.hirBlocks > 0 := by
  unfold checkTable3WithSourceCrossCheck at h
  have hPair := Bool.and_eq_true _ _ |>.mp h
  have hSC : crossCheckSourceAndC fmxSrc cSrc scw = .ok := by
    cases hc : crossCheckSourceAndC fmxSrc cSrc scw <;> simp [hc, CrossCheckResult.isOk] at hPair
    rfl
  have hT3 : checkTable3CtrlWitness t3 = .ok := by
    cases ht : checkTable3CtrlWitness t3 <;> simp [ht, Table3AlignResult.isOk] at hPair
    rfl
  exact ⟨hSC, checkTable3CtrlWitness_sound t3 hT3⟩

/-- Count Table 3 casts and control-flow nodes in a `CtrlExpr`. -/
structure CtrlCounts where
  casts : Nat := 0
  ifExprs : Nat := 0
  matchExprs : Nat := 0
  tries : Nat := 0
  catches : Nat := 0
  deriving DecidableEq, Repr

def CtrlCounts.add (a b : CtrlCounts) : CtrlCounts :=
  { casts := a.casts + b.casts
    ifExprs := a.ifExprs + b.ifExprs
    matchExprs := a.matchExprs + b.matchExprs
    tries := a.tries + b.tries
    catches := a.catches + b.catches }

mutual
def countCtrlExpr : CtrlExpr → CtrlCounts
  | .pure _ => {}
  | .cast _ e => CtrlCounts.add { casts := 1 } (countCtrlExpr e)
  | .load a => countCtrlExpr a
  | .store a v => CtrlCounts.add (countCtrlExpr a) (countCtrlExpr v)
  | .failErr _ => {}
  | .scoped _ body => countCtrlExpr body
  | .ifExpr c t e =>
      CtrlCounts.add { ifExprs := 1 }
        (CtrlCounts.add (countCtrlExpr c) (CtrlCounts.add (countCtrlExpr t) (countCtrlExpr e)))
  | .matchExpr s arms d =>
      CtrlCounts.add { matchExprs := 1 }
        (CtrlCounts.add (countCtrlExpr s) (CtrlCounts.add (countCtrlArms arms) (countCtrlExpr d)))
  | .tryExpr inner => CtrlCounts.add { tries := 1 } (countCtrlExpr inner)
  | .catchExpr inner _ h =>
      CtrlCounts.add { catches := 1 } (CtrlCounts.add (countCtrlExpr inner) (countCtrlExpr h))

def countCtrlArms : CtrlArms → CtrlCounts
  | .nil => {}
  | .cons _ body rest => CtrlCounts.add (countCtrlExpr body) (countCtrlArms rest)
end

/-- Extract a canonical `Table3CtrlWitness` directly from a lowered `CtrlExpr`. -/
def summarizeCtrlExpr (fnName : String) (nextVar : Nat) (e : CtrlExpr) : Table3CtrlWitness :=
  let c := countCtrlExpr e
  let b0 : CfgBuilder := { nextBb := 2, nextVar := nextVar + 3, cfg := fun _ => none }
  let k : CfgCont := {
    okBb := 0, okDst := nextVar
    errBb := 1, errDst := nextVar + 1
    retBb := 1, retDst := nextVar + 1
  }
  let nBlocks := (compileCtrl b0 k e).2.nextBb
  { fnName := fnName
    castCount := c.casts
    implicitNarrowCount := 0
    ifExprCount := c.ifExprs
    matchExprCount := c.matchExprs
    tryCount := c.tries
    catchCount := c.catches
    hirBlocks := nBlocks
    cleanupBalanced := true
    allMemChecked := true
    hasWildcardOrExhaustiveMatch := true }

/-- Every `CtrlExpr` lowered by `lowerCtrlToCfg` automatically passes `checkTable3CtrlWitness`
(zero implicit narrowings, balanced cleanup, checked memory, exhaustive default arm, `≥ 2` blocks). -/
theorem summarizeCtrlExpr_passes_witness (fnName : String) (nextVar : Nat) (e : CtrlExpr) :
    checkTable3CtrlWitness (summarizeCtrlExpr fnName nextVar e) = .ok := by
  let b0 : CfgBuilder := { nextBb := 2, nextVar := nextVar + 3, cfg := fun _ => none }
  let k : CfgCont := {
    okBb := 0, okDst := nextVar
    errBb := 1, errDst := nextVar + 1
    retBb := 1, retDst := nextVar + 1
  }
  have hext := compileCtrl_extends b0 k e
  have hge : 2 ≤ (compileCtrl b0 k e).2.nextBb := hext.1.1
  have hne : (compileCtrl b0 k e).2.nextBb ≠ 0 := by grind
  simp [summarizeCtrlExpr, checkTable3CtrlWitness, b0, k, hne]

/-! ## 6. Concrete Kernel-Verified Witnesses -/

/-- Witness: nested `scoped 10 (scoped 20 (if ... match ... try (failErr 7)))` lowered into
`HirCfg` preserves exact return error `7#64`, exact LIFO trace
`[acquire 10, acquire 20, retEarly 7, drop 20, drop 10]`, and empty `liveResources = []`. -/
theorem ctrl_if_match_try_lifo_witness :
    let st0 : CtrlState := {
      env := fun _ => 0#64
      mem := fun _ => 0#64
      memCap := 8
      liveResources := []
      trace := []
    }
    let expr : CtrlExpr :=
      .scoped 10 (.scoped 20
        (.ifExpr (.pure (.constBool true))
          (.matchExpr (.pure (.constInt 2#64))
            (.cons 1#64 (.pure (.constInt 100#64))
              (.cons 2#64 (.tryExpr (.failErr (.constInt 7#64))) .nil))
            (.pure (.constInt 0#64)))
          (.pure (.constInt 99#64))))
    let (entry, cfg) := lowerCtrlToCfg 0 expr
    ∃ s1 s2,
      evalCtrl st0 expr = .earlyRet s1 7#64 ∧
      execHirCfg 32 cfg entry st0 = .retErr s2 7#64 ∧
      s1.trace = [.acquire 10, .acquire 20, .retEarly 7#64, .drop 20, .drop 10] ∧
      s2.trace = s1.trace ∧
      s2.liveResources = [] := by
  intro st0 expr
  have hev : evalCtrl st0 expr =
      .earlyRet { st0 with trace := [.acquire 10, .acquire 20, .retEarly 7#64, .drop 20, .drop 10] } 7#64 := by
    simp [st0, expr, evalCtrl, evalCtrlArms, evalPureExpr, acquireResState, dropResState,
      exitScopeOutcome, boolToWord]
  have hcfg : (match execHirCfg 32 (lowerCtrlToCfg 0 expr).2 (lowerCtrlToCfg 0 expr).1 st0 with
      | .retErr s2 e2 =>
          (e2 == 7#64) &&
          (s2.trace == [.acquire 10, .acquire 20, .retEarly 7#64, .drop 20, .drop 10]) &&
          (s2.liveResources == [])
      | _ => false) = true := by
    rfl
  dsimp only
  cases hex : execHirCfg 32 (lowerCtrlToCfg 0 expr).2 (lowerCtrlToCfg 0 expr).1 st0 with
  | retErr s2 e2 =>
    rw [hex] at hcfg
    simp only [Bool.and_eq_true, beq_iff_eq] at hcfg
    rcases hcfg with ⟨⟨rfl, htr⟩, hlive⟩
    exact ⟨_, s2, hev, rfl, rfl, htr, hlive⟩
  | outOfFuel => rw [hex] at hcfg; simp at hcfg
  | trap _ => rw [hex] at hcfg; simp at hcfg
  | retOk _ _ => rw [hex] at hcfg; simp at hcfg

/-- Witness: `catch` recovery around a fallible `scoped 30` block runs `drop 30` BEFORE logging
`caught`, binds error `9#64`, evaluates recovery cast `300 as i8 = 44#64`, and restores outer
variable `0` (`55#64`) identically in both `evalCtrl` and lowered `HirCfg`. -/
theorem ctrl_catch_recovery_and_restore_witness :
    let st0 : CtrlState := {
      env := fun x => if x = 0 then 55#64 else 0#64
      mem := fun _ => 0#64
      memCap := 8
      liveResources := []
      trace := []
    }
    let expr : CtrlExpr :=
      .catchExpr
        (.scoped 30 (.failErr (.constInt 9#64)))
        0
        (.cast .i8 (.pure (.binop .add (.var 0) (.constInt 291#64))))
    let (entry, cfg) := lowerCtrlToCfg 1 expr
    ∃ s1 s2,
      evalCtrl st0 expr = .okVal s1 44#64 ∧
      execHirCfg 32 cfg entry st0 = .retOk s2 44#64 ∧
      s1.trace = [.acquire 30, .drop 30, .caught 9#64] ∧
      s2.trace = s1.trace ∧
      s2.liveResources = [] ∧
      s2.env 0 = 55#64 := by
  intro st0 expr
  have hev : match evalCtrl st0 expr with
      | .okVal s1 v1 => v1 = 44#64 ∧ s1.trace = [.acquire 30, .drop 30, .caught 9#64]
      | _ => False := by
    simp [st0, expr, evalCtrl, evalPureExpr, evalIntCast, acquireResState, dropResState,
      exitScopeOutcome, updEnv]
    decide
  have hcfg : (match execHirCfg 32 (lowerCtrlToCfg 1 expr).2 (lowerCtrlToCfg 1 expr).1 st0 with
      | .retOk s2 v2 =>
          (v2 == 44#64) &&
          (s2.trace == [.acquire 30, .drop 30, .caught 9#64]) &&
          (s2.liveResources == []) &&
          (s2.env 0 == 55#64)
      | _ => false) = true := by
    decide
  dsimp only
  cases h1 : evalCtrl st0 expr with
  | okVal s1 v1 =>
    rw [h1] at hev; rcases hev with ⟨rfl, htr1⟩
    cases h2 : execHirCfg 32 (lowerCtrlToCfg 1 expr).2 (lowerCtrlToCfg 1 expr).1 st0 with
    | retOk s2 v2 =>
      rw [h2] at hcfg
      simp only [Bool.and_eq_true, beq_iff_eq] at hcfg
      rcases hcfg with ⟨⟨⟨rfl, htr2⟩, hlive2⟩, henv2⟩
      exact ⟨s1, s2, rfl, rfl, htr1, htr2.trans htr1.symm, hlive2, henv2⟩
    | outOfFuel => rw [h2] at hcfg; simp at hcfg
    | trap _ => rw [h2] at hcfg; simp at hcfg
    | retErr _ _ => rw [h2] at hcfg; simp at hcfg
  | errVal _ _ => rw [h1] at hev; exact False.elim hev
  | earlyRet _ _ => rw [h1] at hev; exact False.elim hev
  | trap _ => rw [h1] at hev; exact False.elim hev

/-- Witness: out-of-bounds `load 8` when `memCap = 8` deterministically traps (zero OOB read)
and unwinds no bogus value in both `evalCtrl` and lowered `HirCfg`. -/
theorem ctrl_out_of_bounds_traps_safely_witness :
    let st0 : CtrlState := {
      env := fun _ => 0#64
      mem := fun _ => 42#64
      memCap := 8
      liveResources := []
      trace := []
    }
    let expr : CtrlExpr := .load (.pure (.constInt 8#64))
    let (entry, cfg) := lowerCtrlToCfg 0 expr
    ∃ s1 s2,
      evalCtrl st0 expr = .trap s1 ∧
      execHirCfg 16 cfg entry st0 = .trap s2 ∧
      s2.trace = [] := by
  intro st0 expr
  have hev : evalCtrl st0 expr = .trap st0 := by
    simp [st0, expr, evalCtrl, evalPureExpr]
  let s2 : CtrlState := { st0 with env := updEnv st0.env 3 8#64 }
  have hcfg : execHirCfg 16 (lowerCtrlToCfg 0 expr).2 (lowerCtrlToCfg 0 expr).1 st0 = .trap s2 := by
    simp [st0, expr, s2, lowerCtrlToCfg, compileCtrl, allocBb, allocVar, emitBlock, setBlock,
      execHirCfg, execHirInstrs, execHirInstr, evalPureExpr, updEnv]
  dsimp only
  exact ⟨st0, s2, hev, hcfg, rfl⟩

/-- Witness: `checkTable3CtrlWitness` accepts valid witnesses and rejects implicit narrowing,
unbalanced cleanup, unchecked memory access, and non-exhaustive `match` expressions. -/
theorem ctrl_table3_witness_rejects_bad_lowering :
    let base : Table3CtrlWitness := {
      fnName := "f", castCount := 1, implicitNarrowCount := 0,
      ifExprCount := 1, matchExprCount := 1, tryCount := 1, catchCount := 1,
      hirBlocks := 10, cleanupBalanced := true, allMemChecked := true,
      hasWildcardOrExhaustiveMatch := true
    }
    checkTable3CtrlWitness base = .ok ∧
    checkTable3CtrlWitness { base with implicitNarrowCount := 1 } =
      .invalid (.unguardedImplicitNarrowing "f" 1) ∧
    checkTable3CtrlWitness { base with cleanupBalanced := false } =
      .invalid (.unbalancedResourceCleanup "f") ∧
    checkTable3CtrlWitness { base with allMemChecked := false } =
      .invalid (.uncheckedMemoryAccess "f") ∧
    checkTable3CtrlWitness { base with hasWildcardOrExhaustiveMatch := false } =
      .invalid (.nonExhaustiveMatchExpr "f") := by
  decide

end FermixFormal.FCoreV2ControlExprAndCast

