import FermixFormal.FCoreV2PureExprAnf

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

end FermixFormal.FCoreV2TrappingAndShortCircuit
