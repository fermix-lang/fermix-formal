import FermixFormal.FCoreV2PureExprAnf
import FermixFormal.FCoreV2C23Bridge

/-!
# `FermixFormal.FCoreV2TrappingAndShortCircuit` — Trapping Scalar Ops & Short-Circuit C23 Refinement

Pure-kernel Lean 4 formalization extending `FermixFormal.FCoreV2PureExprAnf` for `fermix-lang/fermix#493`
(paired with `fermix-formal#99`):

1. **Exact Guard Conditions & C23 UB-Freedom for Trapping Scalar Ops (`/`, `%`, `<<`, `>>`)**:
   - Models signed division/remainder guard `divModGuard lhs rhs := rhs ≠ 0 ∧ ¬(lhs = INT64_MIN ∧ rhs = -1)`
     and shift-count guard `shiftGuard shift := 0 ≤ shift.toInt ∧ shift.toInt < 64` (proven equivalent to
     `shift.toNat < 64` over two's-complement `BitVec 64`).
   - Proves that under these exact guards, every trapping operation (`sdiv`, `smod`, `shl`, `shr`)
     has zero C23 UB (`evalTrapC23 ≠ .ub`), never traps in `evalTrapBinOp`, and refines exact `BitVec 64`
     semantics (`sdiv`, `srem`, `<<<`, `sshiftRight`).
   - Also models `fermix`'s `fmx_wrap_div_i64` / `fmx_wrap_mod_i64` helpers (`evalWrappedDivModC23`),
     proving that once `divisor ≠ 0`, wrapping `(INT64_MIN, -1)` to `INT64_MIN` / `0` refines `BitVec 64`
     `sdiv` / `srem` with zero UB.
   - Provides kernel-verified counterexample witnesses showing unguarded `INT64_MIN / -1`,
     `INT64_MIN % -1`, division/modulo by zero, `x << 64` / `x >> 64`, and negative shift counts
     (`x << -1` / `x >> -1`) trigger C23 `.ub` and trap (`none`).
2. **Short-Circuit `&&` / `||` ANF Lowering & RHS-Skipping Soundness**:
   - Reuses `SrcExpr`, `AnfExpr`, `AnfState`, `evalSrcL2R`, `evalAnf`, and `lowerToAnf` from
     `FermixFormal.FCoreV2PureExprAnf`.
   - Proves that ANF lowering skips RHS evaluation completely whenever LHS determines the result
     (`false` for `&&`, `true` for `||`), preserves memory, observable trace, and source bindings,
     and is strictly independent of the RHS expression (even if the RHS traps or performs side effects).
   - Provides kernel-verified counterexample witnesses showing eager RHS evaluation triggers spurious
     divide-by-zero traps and spurious memory writes/trace events for both `&&` and `||`.

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FermixFormal.FCoreV2TrappingAndShortCircuit

open FermixFormal.FCoreV2
open FermixFormal.C23Refinement
open FermixFormal.FCoreV2PureExprAnf
open FermixFormal.FCoreV2C23Bridge

/-! ## 1. Trapping Scalar Operations: Exact Guards & C23 UB-Freedom -/

/-- Minimum signed 64-bit two's-complement word (`INT64_MIN = -2^63`). -/
def i64MinWord : Word := 0x8000000000000000#64

/-- Signed 64-bit two's-complement representation of `-1`. -/
def i64NegOneWord : Word := 0xFFFFFFFFFFFFFFFF#64

/-- Exact guard eliminating C23 UB and trapping for signed 64-bit `/` and `%`:
`divisor ≠ 0 ∧ ¬(lhs = INT64_MIN ∧ rhs = -1)`. -/
def divModGuard (lhs rhs : Word) : Bool :=
  rhs != 0#64 && !(lhs == i64MinWord && rhs == i64NegOneWord)

/-- Exact guard eliminating C23 UB and trapping for 64-bit shift counts:
`0 ≤ shift.toInt ∧ shift.toInt < 64`. -/
def shiftGuard (shift : Word) : Bool :=
  decide (0 ≤ shift.toInt ∧ shift.toInt < 64)

/-- Unified guard predicate for every `TrapBinOp`. -/
def trapOpGuard : TrapBinOp → Word → Word → Bool
  | .sdiv, l, r => divModGuard l r
  | .smod, l, r => divModGuard l r
  | .shl, _, r => shiftGuard r
  | .shr, _, r => shiftGuard r

/-- Exact `BitVec 64` reference semantics for trapping scalar operators.
Left shift corresponds to `(int64_t)((uint64_t)l << (uint64_t)r)` (avoiding signed left-shift
overflow UB in C23 once `0 ≤ r < 64`), and right shift is arithmetic shift right. -/
def evalTrapBv64 : TrapBinOp → Word → Word → Word
  | .sdiv, l, r => l.sdiv r
  | .smod, l, r => l.srem r
  | .shl, l, r => l <<< r.toNat
  | .shr, l, r => l.sshiftRight r.toNat

/-- Restricted C23 operational semantics for unguarded trapping scalar operators:
violating `trapOpGuard` yields `.ub`, while satisfying it yields `.ok (evalTrapBv64 op l r)`. -/
def evalTrapC23 (op : TrapBinOp) (l r : Word) : C23Outcome Word :=
  if trapOpGuard op l r then .ok (evalTrapBv64 op l r) else .ub

/-- C23 operational semantics matching `fmx_wrap_div_i64` / `fmx_wrap_mod_i64` in `fermix`:
division/modulo by zero executes a deterministic trap (`fmx_arith_trap`), while `(INT64_MIN, -1)`
is explicitly defined to return `INT64_MIN` for `/` and `0` for `%`. -/
def evalWrappedDivModC23 (op : TrapBinOp) (l r : Word) : C23Outcome Word :=
  match op with
  | .sdiv =>
    if r == 0#64 then .trap
    else if l == i64MinWord && r == i64NegOneWord then .ok i64MinWord
    else .ok (l.sdiv r)
  | .smod =>
    if r == 0#64 then .trap
    else if l == i64MinWord && r == i64NegOneWord then .ok 0#64
    else .ok (l.srem r)
  | .shl => evalTrapC23 .shl l r
  | .shr => evalTrapC23 .shr l r

theorem divModGuard_eq_true_iff (lhs rhs : Word) :
    divModGuard lhs rhs = true ↔
      rhs ≠ 0#64 ∧ ¬(lhs = i64MinWord ∧ rhs = i64NegOneWord) := by
  by_cases hr : rhs = 0#64 <;>
    by_cases hm : lhs = i64MinWord <;>
    by_cases hn : rhs = i64NegOneWord <;>
    simp [divModGuard, hr, hm, hn]

theorem shiftGuard_eq_true_iff (shift : Word) :
    shiftGuard shift = true ↔ 0 ≤ shift.toInt ∧ shift.toInt < 64 := by
  simp [shiftGuard]

/-- For any 64-bit two's-complement word `shift`, `0 ≤ shift.toInt < 64` holds iff
`shift.toNat < 64` (negative signed shifts have `toNat ≥ 2^63 ≥ 64`). -/
theorem shiftGuard_iff_toNat_lt_64 (shift : Word) :
    shiftGuard shift = true ↔ shift.toNat < 64 := by
  rw [shiftGuard_eq_true_iff]
  have htoInt : shift.toInt =
      if 2 * shift.toNat < 2 ^ 64 then (shift.toNat : Int)
      else (shift.toNat : Int) - (2 ^ 64 : Int) := by
    exact BitVec.toInt_eq_toNat_cond shift
  have hlt : shift.toNat < 2 ^ 64 := shift.isLt
  rw [htoInt]
  split <;> omega

/-- `evalTrapBinOp` returns `some` iff the exact `trapOpGuard` holds. -/
theorem evalTrapBinOp_isSome_iff_guard (op : TrapBinOp) (l r : Word) :
    (evalTrapBinOp op l r).isSome = true ↔ trapOpGuard op l r = true := by
  cases op with
  | sdiv =>
    simp [evalTrapBinOp, trapOpGuard, divModGuard, i64MinWord, i64NegOneWord]
    by_cases h0 : r = 0#64 <;>
      by_cases hm : l = 0x8000000000000000#64 <;>
      by_cases hn : r = 0xFFFFFFFFFFFFFFFF#64 <;>
      simp [h0, hm, hn]
  | smod =>
    simp [evalTrapBinOp, trapOpGuard, divModGuard, i64MinWord, i64NegOneWord]
    by_cases h0 : r = 0#64 <;>
      by_cases hm : l = 0x8000000000000000#64 <;>
      by_cases hn : r = 0xFFFFFFFFFFFFFFFF#64 <;>
      simp [h0, hm, hn]
  | shl =>
    have hs := shiftGuard_iff_toNat_lt_64 r
    by_cases hlt : r.toNat < 64
    · have hge : ¬ r.toNat ≥ 64 := by omega
      simp [evalTrapBinOp, trapOpGuard, hge, hs.mpr hlt]
    · have hge : r.toNat ≥ 64 := by omega
      have hg : shiftGuard r = false := by
        cases h : shiftGuard r
        · rfl
        · exact absurd (hs.mp h) hlt
      simp [evalTrapBinOp, trapOpGuard, hge, hg]
  | shr =>
    have hs := shiftGuard_iff_toNat_lt_64 r
    by_cases hlt : r.toNat < 64
    · have hge : ¬ r.toNat ≥ 64 := by omega
      simp [evalTrapBinOp, trapOpGuard, hge, hs.mpr hlt]
    · have hge : r.toNat ≥ 64 := by omega
      have hg : shiftGuard r = false := by
        cases h : shiftGuard r
        · rfl
        · exact absurd (hs.mp h) hlt
      simp [evalTrapBinOp, trapOpGuard, hge, hg]

/-- Unified refinement theorem: whenever `trapOpGuard op l r` holds, C23 evaluation produces
`.ok (evalTrapBv64 op l r)` with zero UB, and `evalTrapBinOp` returns the exact same `BitVec 64`
word without trapping. -/
theorem guarded_trap_op_refines_c23 (op : TrapBinOp) (l r : Word)
    (hg : trapOpGuard op l r = true) :
    evalTrapC23 op l r = .ok (evalTrapBv64 op l r) ∧
    evalTrapC23 op l r ≠ .ub ∧
    evalTrapBinOp op l r = some (evalTrapBv64 op l r) := by
  refine ⟨by simp [evalTrapC23, hg], by simp [evalTrapC23, hg], ?_⟩
  cases op with
  | sdiv =>
    have ⟨hr0, hnoov⟩ := (divModGuard_eq_true_iff l r).mp hg
    simp only [evalTrapBinOp, evalTrapBv64]
    have hcond : (r == 0#64 || (l == 0x8000000000000000#64 && r == 0xFFFFFFFFFFFFFFFF#64)) = false := by
      simp only [i64MinWord, i64NegOneWord] at hnoov
      simp [hr0]
      intro hm hn
      exact hnoov ⟨hm, hn⟩
    simp [hcond]
  | smod =>
    have ⟨hr0, hnoov⟩ := (divModGuard_eq_true_iff l r).mp hg
    simp only [evalTrapBinOp, evalTrapBv64]
    have hcond : (r == 0#64 || (l == 0x8000000000000000#64 && r == 0xFFFFFFFFFFFFFFFF#64)) = false := by
      simp only [i64MinWord, i64NegOneWord] at hnoov
      simp [hr0]
      intro hm hn
      exact hnoov ⟨hm, hn⟩
    simp [hcond]
  | shl =>
    have hlt := (shiftGuard_iff_toNat_lt_64 r).mp hg
    have hge : ¬ r.toNat ≥ 64 := by omega
    simp [evalTrapBinOp, evalTrapBv64, hge]
  | shr =>
    have hlt := (shiftGuard_iff_toNat_lt_64 r).mp hg
    have hge : ¬ r.toNat ≥ 64 := by omega
    simp [evalTrapBinOp, evalTrapBv64, hge]

/-- Signed division refinement under `divisor ≠ 0 ∧ ¬(lhs = INT64_MIN ∧ rhs = -1)`. -/
theorem guarded_sdiv_refines_c23 (l r : Word)
    (hg : divModGuard l r = true) :
    evalTrapC23 .sdiv l r = .ok (l.sdiv r) ∧
    evalTrapC23 .sdiv l r ≠ .ub ∧
    evalTrapBinOp .sdiv l r = some (l.sdiv r) :=
  guarded_trap_op_refines_c23 .sdiv l r hg

/-- Signed remainder refinement under `divisor ≠ 0 ∧ ¬(lhs = INT64_MIN ∧ rhs = -1)`. -/
theorem guarded_smod_refines_c23 (l r : Word)
    (hg : divModGuard l r = true) :
    evalTrapC23 .smod l r = .ok (l.srem r) ∧
    evalTrapC23 .smod l r ≠ .ub ∧
    evalTrapBinOp .smod l r = some (l.srem r) :=
  guarded_trap_op_refines_c23 .smod l r hg

/-- Left-shift refinement under `0 ≤ shift.toInt < 64`. -/
theorem guarded_shl_refines_c23 (l r : Word)
    (hg : shiftGuard r = true) :
    evalTrapC23 .shl l r = .ok (l <<< r.toNat) ∧
    evalTrapC23 .shl l r ≠ .ub ∧
    evalTrapBinOp .shl l r = some (l <<< r.toNat) :=
  guarded_trap_op_refines_c23 .shl l r hg

/-- Arithmetic right-shift refinement under `0 ≤ shift.toInt < 64`. -/
theorem guarded_shr_refines_c23 (l r : Word)
    (hg : shiftGuard r = true) :
    evalTrapC23 .shr l r = .ok (l.sshiftRight r.toNat) ∧
    evalTrapC23 .shr l r ≠ .ub ∧
    evalTrapBinOp .shr l r = some (l.sshiftRight r.toNat) :=
  guarded_trap_op_refines_c23 .shr l r hg

/-- `fmx_wrap_div_i64` refines exact `BitVec 64` `sdiv` with zero UB for every nonzero divisor,
including `(INT64_MIN, -1)` where two's-complement `BitVec.sdiv` yields `INT64_MIN`. -/
theorem nonzero_wrap_div_refines_bv64 (l r : Word) (hz : r ≠ 0#64) :
    evalWrappedDivModC23 .sdiv l r = .ok (l.sdiv r) ∧
    evalWrappedDivModC23 .sdiv l r ≠ .ub := by
  have hmin : i64MinWord.sdiv i64NegOneWord = i64MinWord := by decide
  simp only [evalWrappedDivModC23, beq_iff_eq, hz, ↓reduceIte]
  by_cases hov : l = i64MinWord ∧ r = i64NegOneWord
  · rcases hov with ⟨rfl, rfl⟩
    simp [hmin]
  · have hcond : (l == i64MinWord && r == i64NegOneWord) = false := by
      simp
      intro hm hn
      exact hov ⟨hm, hn⟩
    simp [hcond]

/-- `fmx_wrap_mod_i64` refines exact `BitVec 64` `srem` with zero UB for every nonzero divisor,
including `(INT64_MIN, -1)` where two's-complement `BitVec.srem` yields `0`. -/
theorem nonzero_wrap_mod_refines_bv64 (l r : Word) (hz : r ≠ 0#64) :
    evalWrappedDivModC23 .smod l r = .ok (l.srem r) ∧
    evalWrappedDivModC23 .smod l r ≠ .ub := by
  have hmin : i64MinWord.srem i64NegOneWord = 0#64 := by decide
  simp only [evalWrappedDivModC23, beq_iff_eq, hz, ↓reduceIte]
  by_cases hov : l = i64MinWord ∧ r = i64NegOneWord
  · rcases hov with ⟨rfl, rfl⟩
    simp [hmin]
  · have hcond : (l == i64MinWord && r == i64NegOneWord) = false := by
      simp
      intro hm hn
      exact hov ⟨hm, hn⟩
    simp [hcond]

/-- Guarded ANF `letTrapBin` never traps and binds the exact `BitVec 64` result. -/
theorem anf_letTrapBin_guarded_no_trap
    (callee : CalleeModel) (st : AnfState) (tmp : Nat)
    (op : TrapBinOp) (lhs rhs : PureExpr) (rest : AnfExpr)
    (hg : trapOpGuard op (evalPureExpr st.env lhs) (evalPureExpr st.env rhs) = true) :
    evalAnf callee st (.letTrapBin tmp op lhs rhs rest) =
      let res := evalTrapBv64 op (evalPureExpr st.env lhs) (evalPureExpr st.env rhs)
      evalAnf callee { st with env := updEnv st.env tmp res } rest := by
  have h := (guarded_trap_op_refines_c23 op (evalPureExpr st.env lhs)
    (evalPureExpr st.env rhs) hg).2.2
  simp [evalAnf, h]

/-- Guarded ANF conditional `if (guard) { letTrapBin ... } else { fallback }` never invokes a
trapping operation when the guard fails and refines `BitVec 64` when the guard holds. -/
theorem guarded_trap_anf_branch_sound
    (callee : CalleeModel) (st : AnfState) (tmp : Nat)
    (op : TrapBinOp) (guard lhs rhs : PureExpr) (rest fallback : AnfExpr)
    (hiff : evalPureExpr st.env guard ≠ 0#64 ↔
      trapOpGuard op (evalPureExpr st.env lhs) (evalPureExpr st.env rhs) = true) :
    if trapOpGuard op (evalPureExpr st.env lhs) (evalPureExpr st.env rhs) = true then
      let res := evalTrapBv64 op (evalPureExpr st.env lhs) (evalPureExpr st.env rhs)
      evalAnf callee st (.ifElse guard (.letTrapBin tmp op lhs rhs rest) fallback) =
        evalAnf callee { st with env := updEnv st.env tmp res } rest
    else
      evalAnf callee st (.ifElse guard (.letTrapBin tmp op lhs rhs rest) fallback) =
        evalAnf callee st fallback := by
  split
  · rename_i hg
    have hcond : (evalPureExpr st.env guard != 0#64) = true := by
      simpa using hiff.mpr hg
    simp only [evalAnf, hcond, ↓reduceIte]
    exact anf_letTrapBin_guarded_no_trap callee st tmp op lhs rhs rest hg
  · rename_i hg
    have hcond : (evalPureExpr st.env guard != 0#64) = false := by
      cases h : (evalPureExpr st.env guard != 0#64)
      · rfl
      · exact absurd (hiff.mp (by simpa using h)) hg
    simp only [evalAnf, hcond, Bool.false_eq_true, ↓reduceIte]

/-! ### Kernel-Verified Counterexample Witnesses for Unguarded Trapping Ops -/

/-- **Counterexample Witness (`INT64_MIN / -1` and `INT64_MIN % -1`)**:
Unguarded C23 signed division/remainder overflows into `.ub` (and `evalTrapBinOp` traps with `none`),
whereas `evalWrappedDivModC23` defines exact two's-complement results (`INT64_MIN` and `0`). -/
theorem unguarded_div_overflow_ub_witness :
    divModGuard i64MinWord i64NegOneWord = false ∧
    evalTrapC23 .sdiv i64MinWord i64NegOneWord = .ub ∧
    evalTrapC23 .smod i64MinWord i64NegOneWord = .ub ∧
    evalTrapBinOp .sdiv i64MinWord i64NegOneWord = none ∧
    evalTrapBinOp .smod i64MinWord i64NegOneWord = none ∧
    evalWrappedDivModC23 .sdiv i64MinWord i64NegOneWord = .ok i64MinWord ∧
    evalWrappedDivModC23 .smod i64MinWord i64NegOneWord = .ok 0#64 := by
  decide

/-- **Counterexample Witness (Divide/Modulo by Zero)**:
Unguarded `42 / 0` and `42 % 0` yield `.ub` in `evalTrapC23`, `.trap` in `evalWrappedDivModC23`,
and `none` in `evalTrapBinOp`. -/
theorem unguarded_div_by_zero_ub_witness :
    divModGuard 42#64 0#64 = false ∧
    evalTrapC23 .sdiv 42#64 0#64 = .ub ∧
    evalTrapC23 .smod 42#64 0#64 = .ub ∧
    evalWrappedDivModC23 .sdiv 42#64 0#64 = .trap ∧
    evalWrappedDivModC23 .smod 42#64 0#64 = .trap ∧
    evalTrapBinOp .sdiv 42#64 0#64 = none ∧
    evalTrapBinOp .smod 42#64 0#64 = none := by
  decide

/-- **Counterexample Witness (Overshift `≥ 64` and Negative Shift `< 0`)**:
Unguarded `1 << 64`, `1 >> 64`, `1 << -1`, and `1 >> -1` all fail `shiftGuard`, produce `.ub`
in `evalTrapC23`, and trap (`none`) in `evalTrapBinOp`. -/
theorem unguarded_shift_oob_ub_witness :
    shiftGuard 64#64 = false ∧
    shiftGuard i64NegOneWord = false ∧
    evalTrapC23 .shl 1#64 64#64 = .ub ∧
    evalTrapC23 .shr 1#64 64#64 = .ub ∧
    evalTrapC23 .shl 1#64 i64NegOneWord = .ub ∧
    evalTrapC23 .shr 1#64 i64NegOneWord = .ub ∧
    evalTrapBinOp .shl 1#64 64#64 = none ∧
    evalTrapBinOp .shr 1#64 64#64 = none ∧
    evalTrapBinOp .shl 1#64 i64NegOneWord = none ∧
    evalTrapBinOp .shr 1#64 i64NegOneWord = none := by
  decide

/-- Positive boundary witness confirming guarded `-7 / 2`, `-7 % 2`, `1 << 63`, and
`INT64_MIN >> 63` agree across C23, `evalTrapBinOp`, and `BitVec 64`. -/
theorem guarded_trap_ops_ok_witness :
    let neg7 : Word := BitVec.ofInt 64 (-7)
    evalTrapC23 .sdiv neg7 2#64 = .ok (BitVec.ofInt 64 (-3)) ∧
    evalTrapC23 .smod neg7 2#64 = .ok (BitVec.ofInt 64 (-1)) ∧
    evalTrapC23 .shl 1#64 63#64 = .ok i64MinWord ∧
    evalTrapC23 .shr i64MinWord 63#64 = .ok i64NegOneWord ∧
    evalTrapBinOp .sdiv neg7 2#64 = some (BitVec.ofInt 64 (-3)) ∧
    evalTrapBinOp .smod neg7 2#64 = some (BitVec.ofInt 64 (-1)) ∧
    evalTrapBinOp .shl 1#64 63#64 = some i64MinWord ∧
    evalTrapBinOp .shr i64MinWord 63#64 = some i64NegOneWord := by
  decide

/-! ## 2. Short-Circuit `&&` / `||` ANF Lowering & RHS-Skipping Soundness -/

/-- Branch-level skipping lemma: when `cond` evaluates to `0#64`, `ifElse` never executes `thenBr`. -/
theorem anf_ifElse_false_skips_then
    (callee : CalleeModel) (st : AnfState) (cond : PureExpr) (thenBr elseBr : AnfExpr)
    (hfalse : evalPureExpr st.env cond = 0#64) :
    evalAnf callee st (.ifElse cond thenBr elseBr) = evalAnf callee st elseBr := by
  simp [evalAnf, hfalse]

/-- Branch-level skipping lemma: when `cond` evaluates to nonzero, `ifElse` never executes `elseBr`. -/
theorem anf_ifElse_true_skips_else
    (callee : CalleeModel) (st : AnfState) (cond : PureExpr) (thenBr elseBr : AnfExpr)
    (htrue : evalPureExpr st.env cond ≠ 0#64) :
    evalAnf callee st (.ifElse cond thenBr elseBr) = evalAnf callee st thenBr := by
  simp [evalAnf, htrue]

/-- **Short-Circuit `&&` False Skips RHS**: Whenever `l` evaluates to `0#64` with state `st1`,
the ANF lowering of `l && r` immediately returns `0#64` with exact `st1.mem`, `st1.trace`, and
preserved bindings `< next` without ever executing `r`. -/
theorem anf_and_shortcircuit_false_skips_rhs
    (callee : CalleeModel) (st st1 : AnfState) (l r : SrcExpr) (next : Nat)
    (hfresh : SrcVarsBelow next (.shortCircuit .andAnd l r))
    (hl : evalSrcL2R callee st l = .ok st1 0#64) :
    ∃ st2,
      evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r)) = .ok st2 0#64 ∧
      st2.mem = st1.mem ∧
      st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x) := by
  have h := anf_lowering_preserves_l2r_and_mem callee st (.shortCircuit .andAnd l r) next hfresh
  have hsrc : evalSrcL2R callee st (.shortCircuit .andAnd l r) = .ok st1 0#64 := by
    simp [evalSrcL2R, hl]
  rw [hsrc] at h
  cases hanf : evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r)) with
  | trap _ => simp [hanf] at h
  | ok st2 v2 =>
    simp [hanf] at h
    rcases h with ⟨rfl, hm, ht, he⟩
    exact ⟨st2, rfl, hm, ht, he⟩

/-- **Short-Circuit `||` True Skips RHS**: Whenever `l` evaluates to a nonzero word `lv` with state
`st1`, the ANF lowering of `l || r` immediately returns `1#64` with exact `st1.mem`, `st1.trace`,
and preserved bindings `< next` without ever executing `r`. -/
theorem anf_or_shortcircuit_true_skips_rhs
    (callee : CalleeModel) (st st1 : AnfState) (l r : SrcExpr) (lv : Word) (next : Nat)
    (hfresh : SrcVarsBelow next (.shortCircuit .orOr l r))
    (hl : evalSrcL2R callee st l = .ok st1 lv) (hnz : lv ≠ 0#64) :
    ∃ st2,
      evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r)) = .ok st2 1#64 ∧
      st2.mem = st1.mem ∧
      st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x) := by
  have h := anf_lowering_preserves_l2r_and_mem callee st (.shortCircuit .orOr l r) next hfresh
  have hsrc : evalSrcL2R callee st (.shortCircuit .orOr l r) = .ok st1 1#64 := by
    simp [evalSrcL2R, hl, hnz]
  rw [hsrc] at h
  cases hanf : evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r)) with
  | trap _ => simp [hanf] at h
  | ok st2 v2 =>
    simp [hanf] at h
    rcases h with ⟨rfl, hm, ht, he⟩
    exact ⟨st2, rfl, hm, ht, he⟩

/-- **RHS Independence for Short-Circuit `&&`**: When `l` evaluates to `0#64`, substituting ANY
other RHS expression `r2` (including trapping or side-effecting expressions) yields the exact same
ANF result value, memory state, observable trace, and source variables `< next`. -/
theorem anf_and_shortcircuit_rhs_independence
    (callee : CalleeModel) (st st1 : AnfState) (l r1 r2 : SrcExpr) (next : Nat)
    (hfresh1 : SrcVarsBelow next (.shortCircuit .andAnd l r1))
    (hfresh2 : SrcVarsBelow next (.shortCircuit .andAnd l r2))
    (hl : evalSrcL2R callee st l = .ok st1 0#64) :
    ∃ s1 s2,
      evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r1)) = .ok s1 0#64 ∧
      evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r2)) = .ok s2 0#64 ∧
      s1.mem = s2.mem ∧
      s1.trace = s2.trace ∧
      (∀ x < next, s1.env x = s2.env x) := by
  rcases anf_and_shortcircuit_false_skips_rhs callee st st1 l r1 next hfresh1 hl with
    ⟨s1, hs1, hm1, ht1, he1⟩
  rcases anf_and_shortcircuit_false_skips_rhs callee st st1 l r2 next hfresh2 hl with
    ⟨s2, hs2, hm2, ht2, he2⟩
  exact ⟨s1, s2, hs1, hs2, hm1.trans hm2.symm, ht1.trans ht2.symm,
    fun x hx => (he1 x hx).trans (he2 x hx).symm⟩

/-- **RHS Independence for Short-Circuit `||`**: When `l` evaluates to nonzero `lv`, substituting
ANY other RHS expression `r2` yields the exact same ANF result value, memory state, observable
trace, and source variables `< next`. -/
theorem anf_or_shortcircuit_rhs_independence
    (callee : CalleeModel) (st st1 : AnfState) (l r1 r2 : SrcExpr) (lv : Word) (next : Nat)
    (hfresh1 : SrcVarsBelow next (.shortCircuit .orOr l r1))
    (hfresh2 : SrcVarsBelow next (.shortCircuit .orOr l r2))
    (hl : evalSrcL2R callee st l = .ok st1 lv) (hnz : lv ≠ 0#64) :
    ∃ s1 s2,
      evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r1)) = .ok s1 1#64 ∧
      evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r2)) = .ok s2 1#64 ∧
      s1.mem = s2.mem ∧
      s1.trace = s2.trace ∧
      (∀ x < next, s1.env x = s2.env x) := by
  rcases anf_or_shortcircuit_true_skips_rhs callee st st1 l r1 lv next hfresh1 hl hnz with
    ⟨s1, hs1, hm1, ht1, he1⟩
  rcases anf_or_shortcircuit_true_skips_rhs callee st st1 l r2 lv next hfresh2 hl hnz with
    ⟨s2, hs2, hm2, ht2, he2⟩
  exact ⟨s1, s2, hs1, hs2, hm1.trans hm2.symm, ht1.trans ht2.symm,
    fun x hx => (he1 x hx).trans (he2 x hx).symm⟩

/-- When `l` evaluates to nonzero `lv`, ANF lowering of `l && r` evaluates `r` in state `st1`
and normalizes its result to `0#64` / `1#64` (or propagates `.trap` with exact prefix trace). -/
theorem anf_and_shortcircuit_true_evals_rhs
    (callee : CalleeModel) (st st1 : AnfState) (l r : SrcExpr) (lv : Word) (next : Nat)
    (hfresh : SrcVarsBelow next (.shortCircuit .andAnd l r))
    (hl : evalSrcL2R callee st l = .ok st1 lv) (hnz : lv ≠ 0#64) :
    match evalSrcL2R callee st1 r,
          evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r)) with
    | .ok sr vr, .ok sa va =>
      va = boolToWord (vr != 0#64) ∧ sa.mem = sr.mem ∧ sa.trace = sr.trace ∧
      (∀ x < next, sa.env x = sr.env x)
    | .trap sr, .trap sa =>
      sa.mem = sr.mem ∧ sa.trace = sr.trace ∧ (∀ x < next, sa.env x = sr.env x)
    | _, _ => False := by
  have h := anf_lowering_preserves_l2r_and_mem callee st (.shortCircuit .andAnd l r) next hfresh
  cases hr : evalSrcL2R callee st1 r with
  | ok sr vr =>
    have hsrc : evalSrcL2R callee st (.shortCircuit .andAnd l r) =
        .ok sr (boolToWord (vr != 0#64)) := by
      simp [evalSrcL2R, hl, hnz, hr]
    rw [hsrc] at h
    cases hanf : evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r)) <;>
      simp [hanf] at h ⊢ <;> exact h
  | trap sr =>
    have hsrc : evalSrcL2R callee st (.shortCircuit .andAnd l r) = .trap sr := by
      simp [evalSrcL2R, hl, hnz, hr]
    rw [hsrc] at h
    cases hanf : evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r)) <;>
      simp [hanf] at h ⊢ <;> exact h

/-- When `l` evaluates to `0#64`, ANF lowering of `l || r` evaluates `r` in state `st1`
and normalizes its result to `0#64` / `1#64` (or propagates `.trap` with exact prefix trace). -/
theorem anf_or_shortcircuit_false_evals_rhs
    (callee : CalleeModel) (st st1 : AnfState) (l r : SrcExpr) (next : Nat)
    (hfresh : SrcVarsBelow next (.shortCircuit .orOr l r))
    (hl : evalSrcL2R callee st l = .ok st1 0#64) :
    match evalSrcL2R callee st1 r,
          evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r)) with
    | .ok sr vr, .ok sa va =>
      va = boolToWord (vr != 0#64) ∧ sa.mem = sr.mem ∧ sa.trace = sr.trace ∧
      (∀ x < next, sa.env x = sr.env x)
    | .trap sr, .trap sa =>
      sa.mem = sr.mem ∧ sa.trace = sr.trace ∧ (∀ x < next, sa.env x = sr.env x)
    | _, _ => False := by
  have h := anf_lowering_preserves_l2r_and_mem callee st (.shortCircuit .orOr l r) next hfresh
  cases hr : evalSrcL2R callee st1 r with
  | ok sr vr =>
    have hsrc : evalSrcL2R callee st (.shortCircuit .orOr l r) =
        .ok sr (boolToWord (vr != 0#64)) := by
      simp [evalSrcL2R, hl, hr]
    rw [hsrc] at h
    cases hanf : evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r)) <;>
      simp [hanf] at h ⊢ <;> exact h
  | trap sr =>
    have hsrc : evalSrcL2R callee st (.shortCircuit .orOr l r) = .trap sr := by
      simp [evalSrcL2R, hl, hr]
    rw [hsrc] at h
    cases hanf : evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r)) <;>
      simp [hanf] at h ⊢ <;> exact h

/-- Every non-trapping ANF evaluation of a short-circuit `&&` / `||` expression yields a canonical
boolean word (`0#64` or `1#64`). -/
theorem anf_shortcircuit_bool_canonical
    (callee : CalleeModel) (st st2 : AnfState) (op : ShortCircuitOp) (l r : SrcExpr)
    (next : Nat) (v : Word)
    (hfresh : SrcVarsBelow next (.shortCircuit op l r))
    (hanf : evalAnf callee st (lowerToAnf next (.shortCircuit op l r)) = .ok st2 v) :
    v = 0#64 ∨ v = 1#64 := by
  have h := anf_lowering_preserves_l2r_and_mem callee st (.shortCircuit op l r) next hfresh
  rw [hanf] at h
  cases op with
  | andAnd =>
    cases hsrc : evalSrcL2R callee st l with
    | trap _ => simp [evalSrcL2R, hsrc] at h
    | ok st1 lv =>
      by_cases hz : (lv != 0#64) = true
      · cases hr : evalSrcL2R callee st1 r with
        | trap _ => simp [evalSrcL2R, hsrc, hz, hr] at h
        | ok st3 rv =>
          simp [evalSrcL2R, hsrc, hz, hr] at h
          rw [h.1]
          exact boolToWord_canonical (rv != 0#64)
      · simp [evalSrcL2R, hsrc, hz] at h
        exact Or.inl h.1
  | orOr =>
    cases hsrc : evalSrcL2R callee st l with
    | trap _ => simp [evalSrcL2R, hsrc] at h
    | ok st1 lv =>
      by_cases hz : (lv != 0#64) = true
      · simp [evalSrcL2R, hsrc, hz] at h
        exact Or.inr h.1
      · cases hr : evalSrcL2R callee st1 r with
        | trap _ => simp [evalSrcL2R, hsrc, hz, hr] at h
        | ok st3 rv =>
          simp [evalSrcL2R, hsrc, hz, hr] at h
          rw [h.1]
          exact boolToWord_canonical (rv != 0#64)

/-! ### Counterexample Witnesses: Eager RHS Evaluation Triggers Spurious Traps / Side Effects -/

/-- Buggy eager evaluator for `&&` / `||` that always evaluates the RHS operand even when LHS
already determines the boolean result. -/
def evalShortCircuitEager (callee : CalleeModel) (st : AnfState)
    (op : ShortCircuitOp) (l r : SrcExpr) : AnfOutcome :=
  match evalSrcL2R callee st l with
  | .trap st1 => .trap st1
  | .ok st1 lv =>
    match evalSrcL2R callee st1 r with
    | .trap st2 => .trap st2
    | .ok st2 rv =>
      match op with
      | .andAnd => .ok st2 (boolToWord ((lv != 0#64) && (rv != 0#64)))
      | .orOr => .ok st2 (boolToWord ((lv != 0#64) || (rv != 0#64)))

/-- **Counterexample Witness (Eager `&&` Triggers Spurious Divide-by-Zero Trap)**:
For `false && (10 / 0)`, both `evalSrcL2R` and ANF lowering return `.ok _ 0#64` with empty trace,
whereas eager RHS evaluation (`evalShortCircuitEager`) traps on `10 / 0`. -/
theorem eager_and_triggers_spurious_div0_trap_witness :
    let callee : CalleeModel := fun _ _ m => (0#64, m)
    let st0 : AnfState := { env := fun _ => 0#64, mem := fun _ => 1#64, trace := [] }
    let lhs : SrcExpr := .pure (.constBool false)
    let rhs : SrcExpr := .trapBinop .sdiv (.pure (.constInt 10#64)) (.pure (.constInt 0#64))
    let expr : SrcExpr := .shortCircuit .andAnd lhs rhs
    ∃ s1 s2 s3,
      evalSrcL2R callee st0 expr = .ok s1 0#64 ∧
      s1.trace = [] ∧
      evalAnf callee st0 (lowerToAnf 0 expr) = .ok s2 0#64 ∧
      s2.trace = [] ∧
      evalShortCircuitEager callee st0 .andAnd lhs rhs = .trap s3 := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- **Counterexample Witness (Eager `&&` Triggers Spurious Side Effect)**:
For `false && store(0, 99)` with initial `mem 0 = 1#64`, both `evalSrcL2R` and ANF lowering
leave `mem 0 = 1#64` and `trace = []`, whereas eager RHS evaluation mutates `mem 0` to `99#64`
and emits `[.store 0 99#64]`. -/
theorem eager_and_triggers_spurious_store_witness :
    let callee : CalleeModel := fun _ _ m => (0#64, m)
    let st0 : AnfState := { env := fun _ => 0#64, mem := fun _ => 1#64, trace := [] }
    let lhs : SrcExpr := .pure (.constBool false)
    let rhs : SrcExpr := .store (.pure (.constInt 0#64)) (.pure (.constInt 99#64))
    let expr : SrcExpr := .shortCircuit .andAnd lhs rhs
    ∃ s1 s2 s3,
      evalSrcL2R callee st0 expr = .ok s1 0#64 ∧
      s1.mem 0 = 1#64 ∧ s1.trace = [] ∧
      evalAnf callee st0 (lowerToAnf 0 expr) = .ok s2 0#64 ∧
      s2.mem 0 = 1#64 ∧ s2.trace = [] ∧
      evalShortCircuitEager callee st0 .andAnd lhs rhs = .ok s3 0#64 ∧
      s3.mem 0 = 99#64 ∧ s3.trace = [.store 0 99#64] := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Counterexample Witness (Eager `||` Triggers Spurious Side Effect & Trap)**:
For `true || (store(0, 99) + (10 / 0))` with initial `mem 0 = 1#64`, both `evalSrcL2R` and ANF
lowering return `.ok _ 1#64` with `mem 0 = 1#64` and `trace = []`, whereas eager RHS evaluation
writes `mem 0 = 99#64`, emits `[.store 0 99#64]`, and then traps on `10 / 0`. -/
theorem eager_or_triggers_spurious_trap_and_store_witness :
    let callee : CalleeModel := fun _ _ m => (0#64, m)
    let st0 : AnfState := { env := fun _ => 0#64, mem := fun _ => 1#64, trace := [] }
    let lhs : SrcExpr := .pure (.constBool true)
    let rhs : SrcExpr := .binop .add
      (.store (.pure (.constInt 0#64)) (.pure (.constInt 99#64)))
      (.trapBinop .sdiv (.pure (.constInt 10#64)) (.pure (.constInt 0#64)))
    let expr : SrcExpr := .shortCircuit .orOr lhs rhs
    ∃ s1 s2 s3,
      evalSrcL2R callee st0 expr = .ok s1 1#64 ∧
      s1.mem 0 = 1#64 ∧ s1.trace = [] ∧
      evalAnf callee st0 (lowerToAnf 0 expr) = .ok s2 1#64 ∧
      s2.mem 0 = 1#64 ∧ s2.trace = [] ∧
      evalShortCircuitEager callee st0 .orOr lhs rhs = .trap s3 ∧
      s3.mem 0 = 99#64 ∧ s3.trace = [.store 0 99#64] := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Extended `evalExprC23` Semantics with 64-Bit & 32-Bit Div/Mod/Shift UB Boundaries

Conservatively extends `FermixFormal.FCoreV2C23Bridge.evalExprC23` (keeping `evalExprC23` itself
and all `-fwrapv` `add`/`sub`/`mul`/`neg`/bitwise semantics untouched) with recursive signed
division, signed remainder, left shift, and arithmetic right shift at both 64-bit (`Word`) and
32-bit (`BitVec 32`) widths (`Refs: fermix-lang/fermix#552`). -/

/-- Minimum signed 32-bit two's-complement word (`INT32_MIN = -2^31`). -/
def i32MinBv : BitVec 32 := 0x80000000#32

/-- Signed 32-bit two's-complement representation of `-1`. -/
def i32NegOneBv : BitVec 32 := 0xFFFFFFFF#32

/-- Exact guard eliminating C23 UB and trapping for signed 32-bit `/` and `%`:
`divisor ≠ 0 ∧ ¬(lhs = INT32_MIN ∧ rhs = -1)`. -/
def divModGuard32 (lhs rhs : BitVec 32) : Bool :=
  rhs != 0#32 && !(lhs == i32MinBv && rhs == i32NegOneBv)

/-- Exact guard eliminating C23 UB and trapping for 32-bit shift counts:
`0 ≤ shift.toInt ∧ shift.toInt < 32`. -/
def shiftGuard32 (shift : BitVec 32) : Bool :=
  decide (0 ≤ shift.toInt ∧ shift.toInt < 32)

/-- Unified guard predicate for 32-bit `TrapBinOp`. -/
def trapOpGuard32 : TrapBinOp → BitVec 32 → BitVec 32 → Bool
  | .sdiv, l, r => divModGuard32 l r
  | .smod, l, r => divModGuard32 l r
  | .shl, _, r => shiftGuard32 r
  | .shr, _, r => shiftGuard32 r

/-- Exact `BitVec 32` reference semantics for trapping 32-bit scalar operators. -/
def evalTrapBv32 : TrapBinOp → BitVec 32 → BitVec 32 → BitVec 32
  | .sdiv, l, r => l.sdiv r
  | .smod, l, r => l.srem r
  | .shl, l, r => l <<< r.toNat
  | .shr, l, r => l.sshiftRight r.toNat

/-- Restricted C23 semantics for unguarded 32-bit trapping scalar operators:
violating `trapOpGuard32` yields `.ub`, while satisfying it yields `.ok (evalTrapBv32 op l r)`. -/
def evalTrapC23_32 (op : TrapBinOp) (l r : BitVec 32) : C23Outcome (BitVec 32) :=
  if trapOpGuard32 op l r then .ok (evalTrapBv32 op l r) else .ub

/-- C23 semantics for wrapped 32-bit div/mod (`fmx_wrap_div_i32` / `fmx_wrap_mod_i32`):
division/modulo by zero executes a deterministic `.trap`, `(INT32_MIN, -1)` returns
`INT32_MIN` / `0`, and out-of-range shifts still yield `.ub`. -/
def evalWrappedDivModC23_32 (op : TrapBinOp) (l r : BitVec 32) : C23Outcome (BitVec 32) :=
  match op with
  | .sdiv =>
    if r == 0#32 then .trap
    else if l == i32MinBv && r == i32NegOneBv then .ok i32MinBv
    else .ok (l.sdiv r)
  | .smod =>
    if r == 0#32 then .trap
    else if l == i32MinBv && r == i32NegOneBv then .ok 0#32
    else .ok (l.srem r)
  | .shl => evalTrapC23_32 .shl l r
  | .shr => evalTrapC23_32 .shr l r

theorem divModGuard32_eq_true_iff (lhs rhs : BitVec 32) :
    divModGuard32 lhs rhs = true ↔
      rhs ≠ 0#32 ∧ ¬(lhs = i32MinBv ∧ rhs = i32NegOneBv) := by
  by_cases hr : rhs = 0#32 <;>
    by_cases hm : lhs = i32MinBv <;>
    by_cases hn : rhs = i32NegOneBv <;>
    simp [divModGuard32, hr, hm, hn]

theorem shiftGuard32_eq_true_iff (shift : BitVec 32) :
    shiftGuard32 shift = true ↔ 0 ≤ shift.toInt ∧ shift.toInt < 32 := by
  simp [shiftGuard32]

/-- For any 32-bit two's-complement word `shift`, `0 ≤ shift.toInt < 32` holds iff
`shift.toNat < 32` (negative signed shifts have `toNat ≥ 2^31 ≥ 32`). -/
theorem shiftGuard32_iff_toNat_lt_32 (shift : BitVec 32) :
    shiftGuard32 shift = true ↔ shift.toNat < 32 := by
  rw [shiftGuard32_eq_true_iff]
  have htoInt : shift.toInt =
      if 2 * shift.toNat < 2 ^ 32 then (shift.toNat : Int)
      else (shift.toNat : Int) - (2 ^ 32 : Int) :=
    BitVec.toInt_eq_toNat_cond shift
  have hlt : shift.toNat < 2 ^ 32 := shift.isLt
  rw [htoInt]
  split <;> omega

/-- Guarded 32-bit trapping operations refine exact `BitVec 32` semantics with zero C23 UB. -/
theorem guarded_trap_op32_refines_c23 (op : TrapBinOp) (l r : BitVec 32)
    (hg : trapOpGuard32 op l r = true) :
    evalTrapC23_32 op l r = .ok (evalTrapBv32 op l r) ∧
    evalTrapC23_32 op l r ≠ .ub ∧
    evalWrappedDivModC23_32 op l r = .ok (evalTrapBv32 op l r) := by
  have h1 : evalTrapC23_32 op l r = .ok (evalTrapBv32 op l r) := by simp [evalTrapC23_32, hg]
  refine ⟨h1, by simp [h1], ?_⟩
  cases op with
  | sdiv =>
    have ⟨hr0, hnoov⟩ := (divModGuard32_eq_true_iff l r).mp hg
    have hcond : (l == i32MinBv && r == i32NegOneBv) = false := by
      simp
      intro hm hn
      exact hnoov ⟨hm, hn⟩
    simp [evalWrappedDivModC23_32, evalTrapBv32, hr0, hcond]
  | smod =>
    have ⟨hr0, hnoov⟩ := (divModGuard32_eq_true_iff l r).mp hg
    have hcond : (l == i32MinBv && r == i32NegOneBv) = false := by
      simp
      intro hm hn
      exact hnoov ⟨hm, hn⟩
    simp [evalWrappedDivModC23_32, evalTrapBv32, hr0, hcond]
  | shl => simpa [evalWrappedDivModC23_32] using h1
  | shr => simpa [evalWrappedDivModC23_32] using h1

/-- Wrapped 32-bit signed division refines `BitVec 32` `sdiv` with zero UB for every nonzero
divisor, including `(INT32_MIN, -1)`. -/
theorem nonzero_wrap_div32_refines_bv32 (l r : BitVec 32) (hz : r ≠ 0#32) :
    evalWrappedDivModC23_32 .sdiv l r = .ok (l.sdiv r) ∧
    evalWrappedDivModC23_32 .sdiv l r ≠ .ub := by
  have hmin : i32MinBv.sdiv i32NegOneBv = i32MinBv := by decide
  simp only [evalWrappedDivModC23_32, beq_iff_eq, hz, ↓reduceIte]
  by_cases hov : l = i32MinBv ∧ r = i32NegOneBv
  · rcases hov with ⟨rfl, rfl⟩
    simp [hmin]
  · have hcond : (l == i32MinBv && r == i32NegOneBv) = false := by
      simp
      intro hm hn
      exact hov ⟨hm, hn⟩
    simp [hcond]

/-- Wrapped 32-bit signed remainder refines `BitVec 32` `srem` with zero UB for every nonzero
divisor, including `(INT32_MIN, -1)`. -/
theorem nonzero_wrap_mod32_refines_bv32 (l r : BitVec 32) (hz : r ≠ 0#32) :
    evalWrappedDivModC23_32 .smod l r = .ok (l.srem r) ∧
    evalWrappedDivModC23_32 .smod l r ≠ .ub := by
  have hmin : i32MinBv.srem i32NegOneBv = 0#32 := by decide
  simp only [evalWrappedDivModC23_32, beq_iff_eq, hz, ↓reduceIte]
  by_cases hov : l = i32MinBv ∧ r = i32NegOneBv
  · rcases hov with ⟨rfl, rfl⟩
    simp [hmin]
  · have hcond : (l == i32MinBv && r == i32NegOneBv) = false := by
      simp
      intro hm hn
      exact hov ⟨hm, hn⟩
    simp [hcond]

/-- Extended C23 expression AST conservatively extending `FCoreV2.Expr` with 64-bit and 32-bit
signed division, signed remainder, left shift, and arithmetic right shift. -/
inductive C23FullExpr where
  | const (v : Word)
  | var (id : Nat)
  | unop (op : UnOp) (e : C23FullExpr)
  | binop (op : BinOp) (lhs rhs : C23FullExpr)
  | trapBinop (op : TrapBinOp) (lhs rhs : C23FullExpr)
  | trapBinop32 (op : TrapBinOp) (lhs rhs : C23FullExpr)
  deriving DecidableEq, Repr

/-- Conservative embedding of pure `FCoreV2.Expr` into `C23FullExpr`. -/
def embedExprToFull : Expr → C23FullExpr
  | .const v => .const v
  | .var id => .var id
  | .unop op e => .unop op (embedExprToFull e)
  | .binop op l r => .binop op (embedExprToFull l) (embedExprToFull r)

/-- Map a `C23Outcome α` without altering `.trap` or `.ub`. -/
private def mapOutcome {α β : Type} (f : α → β) : C23Outcome α → C23Outcome β
  | .ok v => .ok (f v)
  | .trap => .trap
  | .ub => .ub

/-- Extended restricted C23 expression evaluator unifying `FCoreV2C23Bridge.evalExprC23`
(`-fwrapv` signed arithmetic & bitwise ops) with 64-bit and 32-bit div/mod/shift UB boundaries.
- `wrapv = true`: `-fwrapv` wraparound for `neg`/`add`/`sub`/`mul`.
- `wrappedDivMod = false`: unguarded C23 div/mod (div/mod by zero and `INT_MIN / -1` /
  `INT_MIN % -1` produce `.ub`).
- `wrappedDivMod = true`: Fermix wrapped div/mod helpers (div/mod by zero produces deterministic
  `.trap`, `(INT_MIN, -1)` produces `.ok INT_MIN` / `.ok 0`).
32-bit nodes truncate operands to `BitVec 32` (matching C23 `int32_t` operand conversion) and
sign-extend `.ok` results back to `BitVec 64`. Out-of-range shifts (`sh < 0` or `sh ≥ width`)
always yield `.ub`. -/
def evalExprC23Full (wrapv wrappedDivMod : Bool) (env : ExprEnv) :
    C23FullExpr → C23Outcome Word
  | .const v => .ok v
  | .var id => .ok (env id)
  | .unop .neg e =>
    match evalExprC23Full wrapv wrappedDivMod env e with
    | .ok v => evalC23Arith wrapv .sub 0#64 v
    | .trap => .trap
    | .ub => .ub
  | .unop .bitNot e =>
    match evalExprC23Full wrapv wrappedDivMod env e with
    | .ok v => .ok (~~~v)
    | .trap => .trap
    | .ub => .ub
  | .binop op l r =>
    match evalExprC23Full wrapv wrappedDivMod env l, evalExprC23Full wrapv wrappedDivMod env r with
    | .ok vl, .ok vr =>
      match op with
      | .add => evalC23Arith wrapv .add vl vr
      | .sub => evalC23Arith wrapv .sub vl vr
      | .mul => evalC23Arith wrapv .mul vl vr
      | .bitAnd => .ok (vl &&& vr)
      | .bitOr => .ok (vl ||| vr)
      | .bitXor => .ok (vl ^^^ vr)
    | .ub, _ => .ub
    | _, .ub => .ub
    | .trap, _ => .trap
    | _, .trap => .trap
  | .trapBinop op l r =>
    match evalExprC23Full wrapv wrappedDivMod env l, evalExprC23Full wrapv wrappedDivMod env r with
    | .ok vl, .ok vr =>
      if wrappedDivMod then evalWrappedDivModC23 op vl vr
      else evalTrapC23 op vl vr
    | .ub, _ => .ub
    | _, .ub => .ub
    | .trap, _ => .trap
    | _, .trap => .trap
  | .trapBinop32 op l r =>
    match evalExprC23Full wrapv wrappedDivMod env l, evalExprC23Full wrapv wrappedDivMod env r with
    | .ok vl, .ok vr =>
      let l32 := vl.truncate 32
      let r32 := vr.truncate 32
      mapOutcome (fun w => w.signExtend 64)
        (if wrappedDivMod then evalWrappedDivModC23_32 op l32 r32
         else evalTrapC23_32 op l32 r32)
    | .ub, _ => .ub
    | _, .ub => .ub
    | .trap, _ => .trap
    | _, .trap => .trap

/-- Pure guarded reference evaluator for `C23FullExpr`: returns `none` iff some `trapBinop` or
`trapBinop32` violates its exact guard predicate (`trapOpGuard` / `trapOpGuard32`). -/
def evalExprC23FullGuarded (env : ExprEnv) : C23FullExpr → Option Word
  | .const v => some v
  | .var id => some (env id)
  | .unop .neg e => (evalExprC23FullGuarded env e).map (-·)
  | .unop .bitNot e => (evalExprC23FullGuarded env e).map (~~~·)
  | .binop op l r =>
    match evalExprC23FullGuarded env l, evalExprC23FullGuarded env r with
    | some vl, some vr =>
      match op with
      | .add => some (vl + vr)
      | .sub => some (vl - vr)
      | .mul => some (vl * vr)
      | .bitAnd => some (vl &&& vr)
      | .bitOr => some (vl ||| vr)
      | .bitXor => some (vl ^^^ vr)
    | _, _ => none
  | .trapBinop op l r =>
    match evalExprC23FullGuarded env l, evalExprC23FullGuarded env r with
    | some vl, some vr =>
      if trapOpGuard op vl vr then some (evalTrapBv64 op vl vr) else none
    | _, _ => none
  | .trapBinop32 op l r =>
    match evalExprC23FullGuarded env l, evalExprC23FullGuarded env r with
    | some vl, some vr =>
      let l32 := vl.truncate 32
      let r32 := vr.truncate 32
      if trapOpGuard32 op l32 r32 then some ((evalTrapBv32 op l32 r32).signExtend 64) else none
    | _, _ => none

/-- Predicate asserting that every shift node inside `e` satisfies its exact width guard
(`0 ≤ sh < 64` for `trapBinop`, `0 ≤ sh < 32` for `trapBinop32`). -/
def allShiftsGuarded (env : ExprEnv) : C23FullExpr → Prop
  | .const _ | .var _ => True
  | .unop _ e => allShiftsGuarded env e
  | .binop _ l r => allShiftsGuarded env l ∧ allShiftsGuarded env r
  | .trapBinop op l r =>
    allShiftsGuarded env l ∧ allShiftsGuarded env r ∧
    (∀ vl vr, evalExprC23Full true true env l = .ok vl →
      evalExprC23Full true true env r = .ok vr →
      (op = .shl ∨ op = .shr) → shiftGuard vr = true)
  | .trapBinop32 op l r =>
    allShiftsGuarded env l ∧ allShiftsGuarded env r ∧
    (∀ vl vr, evalExprC23Full true true env l = .ok vl →
      evalExprC23Full true true env r = .ok vr →
      (op = .shl ∨ op = .shr) → shiftGuard32 (vr.truncate 32) = true)

/-- **Conservative Extension of `evalExprC23`**: for every pure `FCoreV2.Expr` and every
combination of `wrapv` / `wrappedDivMod` flags, `evalExprC23Full` agrees identically with
`FCoreV2C23Bridge.evalExprC23`. -/
theorem evalExprC23Full_embedExpr_eq_evalExprC23 (wrapv wrappedDivMod : Bool)
    (env : ExprEnv) (e : Expr) :
    evalExprC23Full wrapv wrappedDivMod env (embedExprToFull e) =
      evalExprC23 wrapv env e := by
  induction e with
  | const v => rfl
  | var id => rfl
  | unop op e ih =>
    cases op <;> simp only [embedExprToFull, evalExprC23Full, evalExprC23, ih] <;>
      cases evalExprC23 wrapv env e <;> rfl
  | binop op l r ihl ihr =>
    cases op <;> simp only [embedExprToFull, evalExprC23Full, evalExprC23, ihl, ihr] <;>
      cases evalExprC23 wrapv env l <;> cases evalExprC23 wrapv env r <;> rfl

/-- Under `-fwrapv`, embedded pure `FCoreV2.Expr` nodes still evaluate to `.ok (evalExpr env e)`
with zero UB. -/
theorem evalExprC23Full_embedExpr_wrapv_refines (env : ExprEnv) (e : Expr) :
    evalExprC23Full true false env (embedExprToFull e) = .ok (evalExpr env e) ∧
    evalExprC23Full true false env (embedExprToFull e) ≠ .ub := by
  rw [evalExprC23Full_embedExpr_eq_evalExprC23]
  exact fcore_v2_expr_wrapv_refines_c23 env e

/-- **Exact Characterization of `-fwrapv` Unguarded C23 Evaluation**:
Every `C23FullExpr` under `wrapv = true, wrappedDivMod = false` evaluates to
`.ok v` when `evalExprC23FullGuarded env e = some v` and to `.ub` when
`evalExprC23FullGuarded env e = none` (never `.trap`, and zero hidden UB cases). -/
theorem evalExprC23Full_wrapv_eq_guarded (env : ExprEnv) (e : C23FullExpr) :
    evalExprC23Full true false env e =
      match evalExprC23FullGuarded env e with
      | some v => .ok v
      | none => .ub := by
  induction e with
  | const v => rfl
  | var id => rfl
  | unop op e ih =>
    cases op with
    | neg =>
      simp only [evalExprC23Full, evalExprC23FullGuarded, ih]
      cases evalExprC23FullGuarded env e with
      | none => rfl
      | some v =>
        have hsub := (wrapv_sub_refines_core_bv64 0#64 v).1
        simpa [evalCoreBv64] using hsub
    | bitNot =>
      simp only [evalExprC23Full, evalExprC23FullGuarded, ih]
      cases evalExprC23FullGuarded env e <;> rfl
  | binop op l r ihl ihr =>
    simp only [evalExprC23Full, evalExprC23FullGuarded, ihl, ihr]
    cases evalExprC23FullGuarded env l with
    | none =>
      cases evalExprC23FullGuarded env r <;> rfl
    | some vl =>
      cases evalExprC23FullGuarded env r with
      | none => rfl
      | some vr =>
        cases op with
        | add => simpa [evalCoreBv64] using (wrapv_add_refines_core_bv64 vl vr).1
        | sub => simpa [evalCoreBv64] using (wrapv_sub_refines_core_bv64 vl vr).1
        | mul => simpa [evalCoreBv64] using (wrapv_mul_refines_core_bv64 vl vr).1
        | bitAnd => rfl
        | bitOr => rfl
        | bitXor => rfl
  | trapBinop op l r ihl ihr =>
    simp only [evalExprC23Full, evalExprC23FullGuarded, ihl, ihr]
    cases evalExprC23FullGuarded env l with
    | none =>
      cases evalExprC23FullGuarded env r <;> rfl
    | some vl =>
      cases evalExprC23FullGuarded env r with
      | none => rfl
      | some vr =>
        cases hg : trapOpGuard op vl vr <;> simp [evalTrapC23, hg]
  | trapBinop32 op l r ihl ihr =>
    simp only [evalExprC23Full, evalExprC23FullGuarded, ihl, ihr]
    cases evalExprC23FullGuarded env l with
    | none =>
      cases evalExprC23FullGuarded env r <;> rfl
    | some vl =>
      cases evalExprC23FullGuarded env r with
      | none => rfl
      | some vr =>
        cases hg : trapOpGuard32 op (vl.truncate 32) (vr.truncate 32) <;>
          simp [evalTrapC23_32, mapOutcome, hg]

private theorem evalExprC23Full_wrapped_eq_ok_of_guarded (env : ExprEnv) (e : C23FullExpr)
    (v : Word) (hg : evalExprC23FullGuarded env e = some v) :
    evalExprC23Full true true env e = .ok v := by
  induction e generalizing v with
  | const c =>
    simpa [evalExprC23FullGuarded, evalExprC23Full] using hg
  | var id =>
    simpa [evalExprC23FullGuarded, evalExprC23Full] using hg
  | unop op e ih =>
    cases op with
    | neg =>
      simp only [evalExprC23FullGuarded] at hg
      cases he : evalExprC23FullGuarded env e with
      | none => simp [he] at hg
      | some u =>
        simp [he] at hg
        subst hg
        have hsub := (wrapv_sub_refines_core_bv64 0#64 u).1
        simpa [evalExprC23Full, ih u he, evalCoreBv64] using hsub
    | bitNot =>
      simp only [evalExprC23FullGuarded] at hg
      cases he : evalExprC23FullGuarded env e with
      | none => simp [he] at hg
      | some u =>
        simp [he] at hg
        subst hg
        simp [evalExprC23Full, ih u he]
  | binop op l r ihl ihr =>
    simp only [evalExprC23FullGuarded] at hg
    cases hl : evalExprC23FullGuarded env l with
    | none => simp [hl] at hg
    | some vl =>
      cases hr : evalExprC23FullGuarded env r with
      | none => simp [hl, hr] at hg
      | some vr =>
        simp [hl, hr] at hg
        have h1 := ihl vl hl
        have h2 := ihr vr hr
        cases op with
        | add =>
          simp at hg; subst hg
          simpa [evalExprC23Full, h1, h2, evalCoreBv64] using (wrapv_add_refines_core_bv64 vl vr).1
        | sub =>
          simp at hg; subst hg
          simpa [evalExprC23Full, h1, h2, evalCoreBv64] using (wrapv_sub_refines_core_bv64 vl vr).1
        | mul =>
          simp at hg; subst hg
          simpa [evalExprC23Full, h1, h2, evalCoreBv64] using (wrapv_mul_refines_core_bv64 vl vr).1
        | bitAnd =>
          simp at hg; subst hg; simp [evalExprC23Full, h1, h2]
        | bitOr =>
          simp at hg; subst hg; simp [evalExprC23Full, h1, h2]
        | bitXor =>
          simp at hg; subst hg; simp [evalExprC23Full, h1, h2]
  | trapBinop op l r ihl ihr =>
    simp only [evalExprC23FullGuarded] at hg
    cases hl : evalExprC23FullGuarded env l with
    | none => simp [hl] at hg
    | some vl =>
      cases hr : evalExprC23FullGuarded env r with
      | none => simp [hl, hr] at hg
      | some vr =>
        simp only [hl, hr] at hg
        cases htop : trapOpGuard op vl vr with
        | false => simp [htop] at hg
        | true =>
          simp [htop] at hg
          subst hg
          have h1 := ihl vl hl
          have h2 := ihr vr hr
          have htrap := (guarded_trap_op_refines_c23 op vl vr htop).1
          cases op with
          | sdiv =>
            have hz : vr ≠ 0#64 := ((divModGuard_eq_true_iff vl vr).mp htop).1
            simpa [evalExprC23Full, h1, h2, evalTrapBv64] using
              (nonzero_wrap_div_refines_bv64 vl vr hz).1
          | smod =>
            have hz : vr ≠ 0#64 := ((divModGuard_eq_true_iff vl vr).mp htop).1
            simpa [evalExprC23Full, h1, h2, evalTrapBv64] using
              (nonzero_wrap_mod_refines_bv64 vl vr hz).1
          | shl =>
            simpa [evalExprC23Full, h1, h2, evalWrappedDivModC23] using htrap
          | shr =>
            simpa [evalExprC23Full, h1, h2, evalWrappedDivModC23] using htrap
  | trapBinop32 op l r ihl ihr =>
    simp only [evalExprC23FullGuarded] at hg
    cases hl : evalExprC23FullGuarded env l with
    | none => simp [hl] at hg
    | some vl =>
      cases hr : evalExprC23FullGuarded env r with
      | none => simp [hl, hr] at hg
      | some vr =>
        simp only [hl, hr] at hg
        cases htop : trapOpGuard32 op (vl.truncate 32) (vr.truncate 32) with
        | false => simp [htop] at hg
        | true =>
          simp [htop] at hg
          subst hg
          have h1 := ihl vl hl
          have h2 := ihr vr hr
          have hwrap := (guarded_trap_op32_refines_c23 op (vl.truncate 32) (vr.truncate 32) htop).2.2
          simp [evalExprC23Full, h1, h2, hwrap, mapOutcome]

/-- **Guarded Defense Theorem**: whenever `evalExprC23FullGuarded env e = some v`, both raw
C23 (`wrappedDivMod = false`) and wrapped Fermix (`wrappedDivMod = true`) evaluation under
`-fwrapv` return `.ok v` with zero UB. -/
theorem evalExprC23Full_wrapv_guarded_refines (env : ExprEnv) (e : C23FullExpr) (v : Word)
    (hg : evalExprC23FullGuarded env e = some v) :
    evalExprC23Full true false env e = .ok v ∧
    evalExprC23Full true false env e ≠ .ub ∧
    evalExprC23Full true true env e = .ok v := by
  have hraw : evalExprC23Full true false env e = .ok v := by
    rw [evalExprC23Full_wrapv_eq_guarded, hg]
  exact ⟨hraw, by simp [hraw], evalExprC23Full_wrapped_eq_ok_of_guarded env e v hg⟩

/-- **Wrapped Div/Mod UB-Freedom Theorem**: with Fermix wrapped div/mod (`wrappedDivMod = true`)
and `-fwrapv`, as long as every shift operand satisfies its width guard (`allShiftsGuarded`),
`evalExprC23Full` never produces `.ub` (division/modulo by zero deterministically yields `.trap`). -/
theorem evalExprC23Full_wrapv_wrapped_shifts_ub_free (env : ExprEnv) (e : C23FullExpr)
    (hsh : allShiftsGuarded env e) :
    evalExprC23Full true true env e ≠ .ub := by
  induction e with
  | const _ => simp [evalExprC23Full]
  | var _ => simp [evalExprC23Full]
  | unop op e ih =>
    have hne := ih hsh
    cases op with
    | neg =>
      simp only [evalExprC23Full]
      cases he : evalExprC23Full true true env e with
      | ok v => exact (wrapv_sub_refines_core_bv64 0#64 v).2
      | trap => simp
      | ub => exact absurd he hne
    | bitNot =>
      simp only [evalExprC23Full]
      cases he : evalExprC23Full true true env e with
      | ok _ => simp
      | trap => simp
      | ub => exact absurd he hne
  | binop op l r ihl ihr =>
    have hnl := ihl hsh.1
    have hnr := ihr hsh.2
    simp only [evalExprC23Full]
    cases hl : evalExprC23Full true true env l with
    | ub => exact absurd hl hnl
    | trap => simp
    | ok vl =>
      cases hr : evalExprC23Full true true env r with
      | ub => exact absurd hr hnr
      | trap => simp
      | ok vr =>
        cases op with
        | add => exact (wrapv_add_refines_core_bv64 vl vr).2
        | sub => exact (wrapv_sub_refines_core_bv64 vl vr).2
        | mul => exact (wrapv_mul_refines_core_bv64 vl vr).2
        | bitAnd => simp
        | bitOr => simp
        | bitXor => simp
  | trapBinop op l r ihl ihr =>
    have hnl := ihl hsh.1
    have hnr := ihr hsh.2.1
    have hguard := hsh.2.2
    simp only [evalExprC23Full]
    cases hl : evalExprC23Full true true env l with
    | ub => exact absurd hl hnl
    | trap => simp
    | ok vl =>
      cases hr : evalExprC23Full true true env r with
      | ub => exact absurd hr hnr
      | trap => simp
      | ok vr =>
        cases op with
        | sdiv =>
          by_cases hz : vr = 0#64
          · simp [evalWrappedDivModC23, hz]
          · exact (nonzero_wrap_div_refines_bv64 vl vr hz).2
        | smod =>
          by_cases hz : vr = 0#64
          · simp [evalWrappedDivModC23, hz]
          · exact (nonzero_wrap_mod_refines_bv64 vl vr hz).2
        | shl =>
          have hsg := hguard vl vr hl hr (Or.inl rfl)
          exact (guarded_trap_op_refines_c23 .shl vl vr hsg).2.1
        | shr =>
          have hsg := hguard vl vr hl hr (Or.inr rfl)
          exact (guarded_trap_op_refines_c23 .shr vl vr hsg).2.1
  | trapBinop32 op l r ihl ihr =>
    have hnl := ihl hsh.1
    have hnr := ihr hsh.2.1
    have hguard := hsh.2.2
    simp only [evalExprC23Full]
    cases hl : evalExprC23Full true true env l with
    | ub => exact absurd hl hnl
    | trap => simp
    | ok vl =>
      cases hr : evalExprC23Full true true env r with
      | ub => exact absurd hr hnr
      | trap => simp
      | ok vr =>
        cases op with
        | sdiv =>
          by_cases hz : vr.truncate 32 = 0#32
          · simp [evalWrappedDivModC23_32, hz, mapOutcome]
          · have hok := (nonzero_wrap_div32_refines_bv32 (vl.truncate 32) (vr.truncate 32) hz).1
            simp [hok, mapOutcome]
        | smod =>
          by_cases hz : vr.truncate 32 = 0#32
          · simp [evalWrappedDivModC23_32, hz, mapOutcome]
          · have hok := (nonzero_wrap_mod32_refines_bv32 (vl.truncate 32) (vr.truncate 32) hz).1
            simp [hok, mapOutcome]
        | shl =>
          have hsg := hguard vl vr hl hr (Or.inl rfl)
          have hok := (guarded_trap_op32_refines_c23 .shl (vl.truncate 32) (vr.truncate 32) hsg).1
          simp [evalWrappedDivModC23_32, hok, mapOutcome]
        | shr =>
          have hsg := hguard vl vr hl hr (Or.inr rfl)
          have hok := (guarded_trap_op32_refines_c23 .shr (vl.truncate 32) (vr.truncate 32) hsg).1
          simp [evalWrappedDivModC23_32, hok, mapOutcome]

/-! ### Kernel-Verified Counterexample Witnesses for `evalExprC23Full` (i64 & i32) -/

/-- **Counterexample Witness (64-Bit Div/Mod by Zero & UB Propagation)**:
Under raw C23, `42 / 0`, `42 % 0`, and nested `1 + (42 / 0)` evaluate to `.ub` even with
`-fwrapv`. Under wrapped Fermix semantics, they deterministically evaluate to `.trap` (≠ `.ub`). -/
theorem full_expr_div_by_zero_ub_witness :
    let env : ExprEnv := fun _ => 0#64
    let eDiv : C23FullExpr := .trapBinop .sdiv (.const 42#64) (.const 0#64)
    let eMod : C23FullExpr := .trapBinop .smod (.const 42#64) (.const 0#64)
    let eNested : C23FullExpr := .binop .add (.const 1#64) eDiv
    evalExprC23Full true false env eDiv = .ub ∧
    evalExprC23Full true false env eMod = .ub ∧
    evalExprC23Full true false env eNested = .ub ∧
    evalExprC23Full true true env eDiv = .trap ∧
    evalExprC23Full true true env eMod = .trap ∧
    evalExprC23Full true true env eNested = .trap := by
  decide

/-- **Counterexample Witness (64-Bit `INT64_MIN / -1` and `INT64_MIN % -1`)**:
Under raw C23 with `-fwrapv`, `INT64_MIN / -1` and `INT64_MIN % -1` both trigger `.ub`.
Under wrapped Fermix semantics, they return `.ok INT64_MIN` and `.ok 0`. -/
theorem full_expr_int64_min_neg1_ub_witness :
    let env : ExprEnv := fun _ => 0#64
    let eDiv : C23FullExpr := .trapBinop .sdiv (.const i64MinWord) (.const i64NegOneWord)
    let eMod : C23FullExpr := .trapBinop .smod (.const i64MinWord) (.const i64NegOneWord)
    evalExprC23Full true false env eDiv = .ub ∧
    evalExprC23Full true false env eMod = .ub ∧
    evalExprC23Full true true env eDiv = .ok i64MinWord ∧
    evalExprC23Full true true env eMod = .ok 0#64 := by
  decide

/-- **Counterexample Witness (32-Bit `INT32_MIN / -1`, `INT32_MIN % -1`, and Div/Mod by Zero)**:
Under raw 32-bit C23, `INT32_MIN / -1`, `INT32_MIN % -1`, `42 / 0`, and `42 % 0` all trigger
`.ub`. Under wrapped 32-bit semantics, overflow wraps to sign-extended `INT32_MIN` / `0` and
div/mod by zero deterministically yields `.trap`. -/
theorem full_expr_int32_min_neg1_ub_witness :
    let env : ExprEnv := fun _ => 0#64
    let i32Min64 : Word := i32MinBv.signExtend 64
    let eDivOv : C23FullExpr := .trapBinop32 .sdiv (.const i32Min64) (.const i64NegOneWord)
    let eModOv : C23FullExpr := .trapBinop32 .smod (.const i32Min64) (.const i64NegOneWord)
    let eDiv0 : C23FullExpr := .trapBinop32 .sdiv (.const 42#64) (.const 0#64)
    let eMod0 : C23FullExpr := .trapBinop32 .smod (.const 42#64) (.const 0#64)
    evalExprC23Full true false env eDivOv = .ub ∧
    evalExprC23Full true false env eModOv = .ub ∧
    evalExprC23Full true false env eDiv0 = .ub ∧
    evalExprC23Full true false env eMod0 = .ub ∧
    evalExprC23Full true true env eDivOv = .ok i32Min64 ∧
    evalExprC23Full true true env eModOv = .ok 0#64 ∧
    evalExprC23Full true true env eDiv0 = .trap ∧
    evalExprC23Full true true env eMod0 = .trap := by
  decide

/-- **Counterexample Witness (64-Bit Negative & Over-Width Shifts)**:
Shift counts `-1`, `-64`, `64`, and `65` trigger `.ub` for both `<<` and `>>`, while boundary
counts `0` and `63` evaluate cleanly to `.ok`. -/
theorem full_expr_shift64_ub_witness :
    let env : ExprEnv := fun _ => 0#64
    let neg64 : Word := BitVec.ofInt 64 (-64)
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shr (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const neg64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 64#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shr (.const 1#64) (.const 64#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 65#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 0#64)) = .ok 1#64 ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 63#64)) = .ok i64MinWord := by
  decide

/-- **Counterexample Witness (32-Bit Negative & Over-Width Shifts)**:
Shift counts `-1`, `-32`, `32`, and `33` trigger `.ub` for both 32-bit `<<` and `>>`, while
boundary counts `0` and `31` evaluate cleanly to `.ok` (sign-extended `INT32_MIN` for `1 << 31`). -/
theorem full_expr_shift32_ub_witness :
    let env : ExprEnv := fun _ => 0#64
    let neg32 : Word := BitVec.ofInt 64 (-32)
    let i32Min64 : Word := i32MinBv.signExtend 64
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shr (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const neg32)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 32#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shr (.const 1#64) (.const 32#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 33#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 0#64)) = .ok 1#64 ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 31#64)) = .ok i32Min64 := by
  decide

end FermixFormal.FCoreV2TrappingAndShortCircuit
