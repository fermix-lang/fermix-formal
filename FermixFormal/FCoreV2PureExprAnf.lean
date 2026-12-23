import FermixFormal.FCoreV2
import FermixFormal.C23Refinement

/-!
# `FermixFormal.FCoreV2PureExprAnf` — Pure Scalar Comparisons, `logNot`, and ANF-Sequencing Soundness

Pure-kernel Lean 4 formalization extending F-Core v2 Table 3 (`FermixFormal.FCoreV2`) to match
the exact `fc2_expr_is_pure_scalar` fragment in `fermix` (`bootstrap/stage1/src/fcore_v2.fmx`):

1. **Pure Scalar Comparison & Logical-Not Semantics (`PureExpr`)**:
   - Adds `logNot` (`TOK_BANG`) and signed comparisons / equality (`eq`, `ne`, `slt`, `sle`,
     `sgt`, `sge`) plus `constBool` to the existing pure arithmetic and bitwise fragment
     (`neg`, `bitNot`, `add`, `sub`, `mul`, `bitAnd`, `bitOr`, `bitXor`).
   - Proves exact deterministic evaluation (`fcore_v2_pure_expr_eval_deterministic`),
     conservative embedding of `FCoreV2.Expr` (`evalPureExpr_embedExpr`), canonical boolean
     word representation (`0#64` / `1#64`), and UB-free C23 two's-complement (`fmx_wrap_*_i64` /
     `-fwrapv`) refinement (`pure_expr_wrapv_refines_c23`).
   - Explicitly classifies `fc2_expr_is_pure_scalar` operator tags and proves that
     side-effecting, trapping (`/`, `%`, `<<`, `>>`), and short-circuiting (`&&`, `||`)
     operators are excluded from direct pure-scalar emission.
2. **Explicit ANF-Sequencing Soundness (`SrcExpr` → `AnfExpr`)**:
   - Models source expressions with `call`, `load`, `store`, trapping `sdiv`/`smod`/`shl`/`shr`,
     and short-circuiting `&&`/`||`.
   - Defines CPS-style ANF lowering `lowerToAnf` that sequences all effectful, trapping, and
     short-circuiting operations into explicit temporary bindings with pure Table 3 `PureExpr`
     operands.
   - Proves exact left-to-right observable trace, memory state, result value, and trap-prefix
     preservation (`anf_lowering_preserves_l2r_and_mem`).
3. **Kernel-Verified Counterexample Witnesses**:
   - `pure_cmp_lognot_c23_ub_free_witness`: signed boundary comparisons (`INT64_MIN < 0`,
     `INT64_MAX > INT64_MIN`), equality, and `logNot` refine cleanly under `-fwrapv`.
   - `unordered_c_binop_violates_determinism_witness`: mixing `store(0, 10)` and `load(0)`
     directly inside an unordered C binary expression yields divergent values (`20#64` vs
     `11#64`) and divergent observable traces under L2R vs R2L evaluation, whereas ANF lowering
     deterministically locks left-to-right order.
-/

namespace FermixFormal.FCoreV2PureExprAnf

open FermixFormal.FCoreV2
open FermixFormal.C23Refinement

/-! ## 1. Pure Scalar Comparison & Logical-Not Fragment (`fc2_expr_is_pure_scalar`) -/

/-- Canonical encoding of a boolean scalar into a 64-bit F-Core v2 word (`false ↦ 0`, `true ↦ 1`). -/
def boolToWord (b : Bool) : Word :=
  if b then 1#64 else 0#64

theorem boolToWord_canonical (b : Bool) :
    boolToWord b = 0#64 ∨ boolToWord b = 1#64 := by
  cases b <;> simp [boolToWord]

/-- Pure scalar unary operators matching `fc2_expr_is_pure_scalar` (`TOK_MINUS`, `TOK_TILDE`,
`TOK_BANG`). -/
inductive PureUnOp where
  | neg
  | bitNot
  | logNot
  deriving DecidableEq, Repr

/-- Pure scalar binary operators matching `fc2_expr_is_pure_scalar` (arithmetic, bitwise,
equality, and signed comparisons). -/
inductive PureBinOp where
  | add
  | sub
  | mul
  | bitAnd
  | bitOr
  | bitXor
  | eq
  | ne
  | slt
  | sle
  | sgt
  | sge
  deriving DecidableEq, Repr

/-- Pure scalar Table 3 expression fragment aligned with `fc2_expr_is_pure_scalar`. -/
inductive PureExpr where
  | constInt (v : Word)
  | constBool (b : Bool)
  | var (id : Nat)
  | unop (op : PureUnOp) (e : PureExpr)
  | binop (op : PureBinOp) (lhs rhs : PureExpr)
  deriving DecidableEq, Repr

/-- Evaluate a pure unary operator over exact 64-bit two's-complement words. -/
def evalPureUnOp : PureUnOp → Word → Word
  | .neg, v => -v
  | .bitNot, v => ~~~v
  | .logNot, v => boolToWord (v == 0#64)

/-- Evaluate a pure binary operator over exact 64-bit two's-complement words. -/
def evalPureBinOp : PureBinOp → Word → Word → Word
  | .add, l, r => l + r
  | .sub, l, r => l - r
  | .mul, l, r => l * r
  | .bitAnd, l, r => l &&& r
  | .bitOr, l, r => l ||| r
  | .bitXor, l, r => l ^^^ r
  | .eq, l, r => boolToWord (l == r)
  | .ne, l, r => boolToWord (l != r)
  | .slt, l, r => boolToWord (l.slt r)
  | .sle, l, r => boolToWord (l.sle r)
  | .sgt, l, r => boolToWord (r.slt l)
  | .sge, l, r => boolToWord (r.sle l)

/-- Deterministic pure evaluator for `PureExpr`. -/
def evalPureExpr (env : ExprEnv) : PureExpr → Word
  | .constInt v => v
  | .constBool b => boolToWord b
  | .var id => env id
  | .unop op e => evalPureUnOp op (evalPureExpr env e)
  | .binop op l r => evalPureBinOp op (evalPureExpr env l) (evalPureExpr env r)

/-- Big-step evaluation relation for `PureExpr` (to state determinism explicitly). -/
inductive EvalPureExprRel (env : ExprEnv) : PureExpr → Word → Prop where
  | constInt (v : Word) : EvalPureExprRel env (.constInt v) v
  | constBool (b : Bool) : EvalPureExprRel env (.constBool b) (boolToWord b)
  | var (id : Nat) : EvalPureExprRel env (.var id) (env id)
  | unop {op : PureUnOp} {e : PureExpr} {v : Word} :
      EvalPureExprRel env e v →
      EvalPureExprRel env (.unop op e) (evalPureUnOp op v)
  | binop {op : PureBinOp} {l r : PureExpr} {vl vr : Word} :
      EvalPureExprRel env l vl → EvalPureExprRel env r vr →
      EvalPureExprRel env (.binop op l r) (evalPureBinOp op vl vr)

theorem evalPureExprRel_eq_evalPureExpr (env : ExprEnv) (e : PureExpr) (v : Word)
    (h : EvalPureExprRel env e v) : v = evalPureExpr env e := by
  induction h with
  | constInt _ => rfl
  | constBool _ => rfl
  | var _ => rfl
  | unop _ ih => simp [evalPureExpr, ih]
  | binop _ _ ihl ihr => simp [evalPureExpr, ihl, ihr]

/-- **Pure Scalar Expression Evaluation Determinism**: Any two derivations of `EvalPureExprRel`
yield the exact same 64-bit word. -/
theorem fcore_v2_pure_expr_eval_deterministic (env : ExprEnv) (e : PureExpr) (v1 v2 : Word)
    (h1 : EvalPureExprRel env e v1) (h2 : EvalPureExprRel env e v2) :
    v1 = v2 := by
  rw [evalPureExprRel_eq_evalPureExpr env e v1 h1, evalPureExprRel_eq_evalPureExpr env e v2 h2]

/-- Conservative embedding of existing `FCoreV2.Expr` into `PureExpr`. -/
def embedExpr : Expr → PureExpr
  | .const v => .constInt v
  | .var id => .var id
  | .unop .neg e => .unop .neg (embedExpr e)
  | .unop .bitNot e => .unop .bitNot (embedExpr e)
  | .binop .add l r => .binop .add (embedExpr l) (embedExpr r)
  | .binop .sub l r => .binop .sub (embedExpr l) (embedExpr r)
  | .binop .mul l r => .binop .mul (embedExpr l) (embedExpr r)
  | .binop .bitAnd l r => .binop .bitAnd (embedExpr l) (embedExpr r)
  | .binop .bitOr l r => .binop .bitOr (embedExpr l) (embedExpr r)
  | .binop .bitXor l r => .binop .bitXor (embedExpr l) (embedExpr r)

/-- Embedding `FCoreV2.Expr` into `PureExpr` preserves evaluation bit-for-bit. -/
theorem evalPureExpr_embedExpr (env : ExprEnv) (e : Expr) :
    evalPureExpr env (embedExpr e) = evalExpr env e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | unop op e ih =>
    cases op <;> simp [embedExpr, evalPureExpr, evalPureUnOp, evalExpr, ih]
  | binop op l r ihl ihr =>
    cases op <;> simp [embedExpr, evalPureExpr, evalPureBinOp, evalExpr, ihl, ihr]

/-- Operator-tag vocabulary for the `fc2_expr_is_pure_scalar` classifier check. -/
inductive Fc2ExprOpTag where
  | constInt | constBool | ident
  | unNeg | unBitNot | unLogNot
  | binAdd | binSub | binMul | binBitAnd | binBitOr | binBitXor
  | binEq | binNe | binSlt | binSle | binSgt | binSge
  | binDiv | binMod | binShl | binShr
  | binAndAnd | binOrOr
  | call | load | store
  deriving DecidableEq, Repr

/-- Exact Boolean classifier mirroring `fc2_expr_is_pure_scalar` in `fcore_v2.fmx`. -/
def isFc2PureScalarOp : Fc2ExprOpTag → Bool
  | .constInt | .constBool | .ident => true
  | .unNeg | .unBitNot | .unLogNot => true
  | .binAdd | .binSub | .binMul | .binBitAnd | .binBitOr | .binBitXor => true
  | .binEq | .binNe | .binSlt | .binSle | .binSgt | .binSge => true
  | .binDiv | .binMod | .binShl | .binShr => false
  | .binAndAnd | .binOrOr => false
  | .call | .load | .store => false

/-- All trapping (`/`, `%`, `<<`, `>>`), short-circuiting (`&&`, `||`), and memory/call
operators are excluded from direct pure-scalar C23 emission. -/
theorem pure_scalar_classifier_excludes_effectful_ops :
    isFc2PureScalarOp .binDiv = false ∧
    isFc2PureScalarOp .binMod = false ∧
    isFc2PureScalarOp .binShl = false ∧
    isFc2PureScalarOp .binShr = false ∧
    isFc2PureScalarOp .binAndAnd = false ∧
    isFc2PureScalarOp .binOrOr = false ∧
    isFc2PureScalarOp .call = false ∧
    isFc2PureScalarOp .load = false ∧
    isFc2PureScalarOp .store = false := by
  decide

/-! ## 2. C23 Two's-Complement (`fmx_wrap_*_i64` / `-fwrapv`) Refinement -/

/-- Restricted C23 evaluation of `PureExpr`, routing signed arithmetic (`neg`, `add`, `sub`,
`mul`) through `evalC23Arith wrapv` (modeling `fmx_wrap_*_i64` / `-fwrapv`) and keeping bitwise,
comparison, and `logNot` ops total and UB-free. -/
def evalPureExprC23 (wrapv : Bool) (env : ExprEnv) : PureExpr → C23Outcome Word
  | .constInt v => .ok v
  | .constBool b => .ok (boolToWord b)
  | .var id => .ok (env id)
  | .unop .neg e =>
    match evalPureExprC23 wrapv env e with
    | .ok v => evalC23Arith wrapv .sub 0#64 v
    | .trap => .trap
    | .ub => .ub
  | .unop .bitNot e =>
    match evalPureExprC23 wrapv env e with
    | .ok v => .ok (~~~v)
    | .trap => .trap
    | .ub => .ub
  | .unop .logNot e =>
    match evalPureExprC23 wrapv env e with
    | .ok v => .ok (boolToWord (v == 0#64))
    | .trap => .trap
    | .ub => .ub
  | .binop op l r =>
    match evalPureExprC23 wrapv env l, evalPureExprC23 wrapv env r with
    | .ok vl, .ok vr =>
      match op with
      | .add => evalC23Arith wrapv .add vl vr
      | .sub => evalC23Arith wrapv .sub vl vr
      | .mul => evalC23Arith wrapv .mul vl vr
      | other => .ok (evalPureBinOp other vl vr)
    | .ub, _ => .ub
    | _, .ub => .ub
    | .trap, _ => .trap
    | _, .trap => .trap

/-- **Pure Scalar `PureExpr` → C23 `-fwrapv` / `fmx_wrap_*_i64` Refinement & UB-Freedom**:
When two's-complement wrapping is enabled (`wrapv = true`), every expression in the
`fc2_expr_is_pure_scalar` fragment evaluates to `.ok (evalPureExpr env e)` with zero UB. -/
theorem pure_expr_wrapv_refines_c23 (env : ExprEnv) (e : PureExpr) :
    evalPureExprC23 true env e = .ok (evalPureExpr env e) ∧
    evalPureExprC23 true env e ≠ .ub := by
  induction e with
  | constInt v => simp [evalPureExprC23, evalPureExpr]
  | constBool b => simp [evalPureExprC23, evalPureExpr]
  | var id => simp [evalPureExprC23, evalPureExpr]
  | unop op e ih =>
    cases op with
    | neg =>
      have hsub := wrapv_sub_refines_core_bv64 0#64 (evalPureExpr env e)
      have hzero : evalCoreBv64 .sub 0#64 (evalPureExpr env e) = -evalPureExpr env e := by
        simp [evalCoreBv64]
      rw [hzero] at hsub
      simp only [evalPureExprC23, evalPureExpr, evalPureUnOp, ih.1]
      exact hsub
    | bitNot =>
      simp [evalPureExprC23, evalPureExpr, evalPureUnOp, ih.1]
    | logNot =>
      simp [evalPureExprC23, evalPureExpr, evalPureUnOp, ih.1]
  | binop op l r ihl ihr =>
    cases op with
    | add =>
      have h := wrapv_add_refines_core_bv64 (evalPureExpr env l) (evalPureExpr env r)
      simp only [evalPureExprC23, evalPureExpr, evalPureBinOp, ihl.1, ihr.1]
      exact h
    | sub =>
      have h := wrapv_sub_refines_core_bv64 (evalPureExpr env l) (evalPureExpr env r)
      simp only [evalPureExprC23, evalPureExpr, evalPureBinOp, ihl.1, ihr.1]
      exact h
    | mul =>
      have h := wrapv_mul_refines_core_bv64 (evalPureExpr env l) (evalPureExpr env r)
      simp only [evalPureExprC23, evalPureExpr, evalPureBinOp, ihl.1, ihr.1]
      exact h
    | bitAnd | bitOr | bitXor | eq | ne | slt | sle | sgt | sge =>
      simp [evalPureExprC23, evalPureExpr, evalPureBinOp, ihl.1, ihr.1]

/-- All comparison operators always produce canonical `0#64` or `1#64` words. -/
theorem pure_cmp_produces_canonical_bool (env : ExprEnv) (op : PureBinOp) (l r : PureExpr)
    (hcmp : op = .eq ∨ op = .ne ∨ op = .slt ∨ op = .sle ∨ op = .sgt ∨ op = .sge) :
    evalPureExpr env (.binop op l r) = 0#64 ∨ evalPureExpr env (.binop op l r) = 1#64 := by
  rcases hcmp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalPureExpr, evalPureBinOp, boolToWord_canonical]

/-- Concrete kernel-verified witness for signed comparisons, equality, `logNot`, and `-fwrapv`
negation of `INT64_MIN`. -/
theorem pure_cmp_lognot_c23_ub_free_witness :
    let env : ExprEnv := fun _ => 0#64
    let i64Min : Word := 0x8000000000000000#64
    let i64Max : Word := 0x7FFFFFFFFFFFFFFF#64
    evalPureExprC23 true env (.binop .slt (.constInt i64Min) (.constInt 0#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .sgt (.constInt i64Max) (.constInt i64Min)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .sle (.constInt i64Min) (.constInt i64Min)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .sge (.constInt 0#64) (.constInt i64Max)) = .ok 0#64 ∧
    evalPureExprC23 true env (.binop .eq (.constInt 7#64) (.constInt 7#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .ne (.constInt 7#64) (.constInt 8#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.unop .logNot (.constInt 0#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.unop .logNot (.constInt 42#64)) = .ok 0#64 ∧
    evalPureExprC23 false env (.unop .neg (.constInt i64Min)) = .ub ∧
    evalPureExprC23 true env (.unop .neg (.constInt i64Min)) = .ok i64Min := by
  decide

/-! ## 3. Explicit ANF-Sequencing Soundness (`SrcExpr` → `AnfExpr`) -/

/-- Trapping binary operators excluded from direct pure-scalar C23 emission. -/
inductive TrapBinOp where
  | sdiv
  | smod
  | shl
  | shr
  deriving DecidableEq, Repr

/-- Short-circuiting logical binary operators excluded from direct pure-scalar C23 emission. -/
inductive ShortCircuitOp where
  | andAnd
  | orOr
  deriving DecidableEq, Repr

/-- Source expression language combining pure Table 3 `PureExpr` with side-effecting (`call`,
`load`, `store`), trapping (`sdiv`, `smod`, `shl`, `shr`), and short-circuiting (`&&`, `||`)
expressions. -/
inductive SrcExpr where
  | pure (e : PureExpr)
  | call (fnId : Nat) (arg : SrcExpr)
  | load (addr : SrcExpr)
  | store (addr val : SrcExpr)
  | binop (op : PureBinOp) (lhs rhs : SrcExpr)
  | trapBinop (op : TrapBinOp) (lhs rhs : SrcExpr)
  | shortCircuit (op : ShortCircuitOp) (lhs rhs : SrcExpr)
  deriving DecidableEq, Repr

/-- Observable side-effect trace event. -/
inductive ObsEvent where
  | call (fnId : Nat) (arg res : Word)
  | load (addr : Nat) (val : Word)
  | store (addr : Nat) (val : Word)
  deriving DecidableEq, Repr

/-- Word-addressed flat memory model for ANF sequencing semantics. -/
abbrev WordMem := Nat → Word

/-- Update a single word cell in `WordMem`. -/
def writeWord (m : WordMem) (a : Nat) (v : Word) : WordMem :=
  fun x => if x = a then v else m x

/-- Update a single variable slot in `ExprEnv`. -/
def updEnv (env : ExprEnv) (k : Nat) (v : Word) : ExprEnv :=
  fun x => if x = k then v else env x

/-- Execution state carrying scalar environment, word memory, and chronological observable
effect trace. -/
structure AnfState where
  env : ExprEnv
  mem : WordMem
  trace : List ObsEvent

/-- Deterministic callee model: maps `(fnId, arg, mem)` to `(result, nextMem)`. -/
abbrev CalleeModel := Nat → Word → WordMem → (Word × WordMem)

/-- Outcome of evaluating a source or ANF expression (traps preserve the executed prefix state
and trace). -/
inductive AnfOutcome where
  | ok (st : AnfState) (val : Word)
  | trap (st : AnfState)

/-- Explicit trap-safe evaluation of `TrapBinOp` (returns `none` on divide-by-zero,
`INT64_MIN / -1`, or out-of-range shift `≥ 64`). -/
def evalTrapBinOp : TrapBinOp → Word → Word → Option Word
  | .sdiv, l, r =>
    if r == 0#64 || (l == 0x8000000000000000#64 && r == 0xFFFFFFFFFFFFFFFF#64) then none
    else some (l.sdiv r)
  | .smod, l, r =>
    if r == 0#64 || (l == 0x8000000000000000#64 && r == 0xFFFFFFFFFFFFFFFF#64) then none
    else some (l.srem r)
  | .shl, l, r =>
    if r.toNat ≥ 64 then none else some (l <<< r.toNat)
  | .shr, l, r =>
    if r.toNat ≥ 64 then none else some (l.sshiftRight r.toNat)

/-- Reference left-to-right operational semantics for `SrcExpr`. -/
def evalSrcL2R (callee : CalleeModel) (st : AnfState) : SrcExpr → AnfOutcome
  | .pure e => .ok st (evalPureExpr st.env e)
  | .call fnId arg =>
    match evalSrcL2R callee st arg with
    | .trap st1 => .trap st1
    | .ok st1 av =>
      let (res, m') := callee fnId av st1.mem
      .ok { st1 with mem := m', trace := st1.trace ++ [.call fnId av res] } res
  | .load addr =>
    match evalSrcL2R callee st addr with
    | .trap st1 => .trap st1
    | .ok st1 av =>
      let a := av.toNat
      let v := st1.mem a
      .ok { st1 with trace := st1.trace ++ [.load a v] } v
  | .store addr val =>
    match evalSrcL2R callee st addr with
    | .trap st1 => .trap st1
    | .ok st1 av =>
      match evalSrcL2R callee st1 val with
      | .trap st2 => .trap st2
      | .ok st2 vv =>
        let a := av.toNat
        .ok { st2 with mem := writeWord st2.mem a vv, trace := st2.trace ++ [.store a vv] } vv
  | .binop op l r =>
    match evalSrcL2R callee st l with
    | .trap st1 => .trap st1
    | .ok st1 lv =>
      match evalSrcL2R callee st1 r with
      | .trap st2 => .trap st2
      | .ok st2 rv => .ok st2 (evalPureBinOp op lv rv)
  | .trapBinop op l r =>
    match evalSrcL2R callee st l with
    | .trap st1 => .trap st1
    | .ok st1 lv =>
      match evalSrcL2R callee st1 r with
      | .trap st2 => .trap st2
      | .ok st2 rv =>
        match evalTrapBinOp op lv rv with
        | some res => .ok st2 res
        | none => .trap st2
  | .shortCircuit .andAnd l r =>
    match evalSrcL2R callee st l with
    | .trap st1 => .trap st1
    | .ok st1 lv =>
      if lv != 0#64 then
        match evalSrcL2R callee st1 r with
        | .trap st2 => .trap st2
        | .ok st2 rv => .ok st2 (boolToWord (rv != 0#64))
      else
        .ok st1 0#64
  | .shortCircuit .orOr l r =>
    match evalSrcL2R callee st l with
    | .trap st1 => .trap st1
    | .ok st1 lv =>
      if lv != 0#64 then
        .ok st1 1#64
      else
        match evalSrcL2R callee st1 r with
        | .trap st2 => .trap st2
        | .ok st2 rv => .ok st2 (boolToWord (rv != 0#64))

/-- Explicit ANF statement language: every operand in every binding and branch condition is a
pure Table 3 `PureExpr` with zero side effects. -/
inductive AnfExpr where
  | retPure (e : PureExpr)
  | letPure (tmp : Nat) (e : PureExpr) (rest : AnfExpr)
  | letCall (tmp : Nat) (fnId : Nat) (arg : PureExpr) (rest : AnfExpr)
  | letLoad (tmp : Nat) (addr : PureExpr) (rest : AnfExpr)
  | letStore (tmp : Nat) (addr val : PureExpr) (rest : AnfExpr)
  | letTrapBin (tmp : Nat) (op : TrapBinOp) (lhs rhs : PureExpr) (rest : AnfExpr)
  | ifElse (cond : PureExpr) (thenBr elseBr : AnfExpr)
  deriving DecidableEq, Repr

/-- Sequential operational semantics for `AnfExpr`. -/
def evalAnf (callee : CalleeModel) (st : AnfState) : AnfExpr → AnfOutcome
  | .retPure e => .ok st (evalPureExpr st.env e)
  | .letPure tmp e rest =>
    let v := evalPureExpr st.env e
    evalAnf callee { st with env := updEnv st.env tmp v } rest
  | .letCall tmp fnId arg rest =>
    let av := evalPureExpr st.env arg
    let (res, m') := callee fnId av st.mem
    evalAnf callee { env := updEnv st.env tmp res, mem := m',
                     trace := st.trace ++ [.call fnId av res] } rest
  | .letLoad tmp addr rest =>
    let a := (evalPureExpr st.env addr).toNat
    let v := st.mem a
    evalAnf callee { env := updEnv st.env tmp v, mem := st.mem,
                     trace := st.trace ++ [.load a v] } rest
  | .letStore tmp addr val rest =>
    let a := (evalPureExpr st.env addr).toNat
    let vv := evalPureExpr st.env val
    evalAnf callee { env := updEnv st.env tmp vv, mem := writeWord st.mem a vv,
                     trace := st.trace ++ [.store a vv] } rest
  | .letTrapBin tmp op lhs rhs rest =>
    let lv := evalPureExpr st.env lhs
    let rv := evalPureExpr st.env rhs
    match evalTrapBinOp op lv rv with
    | some res => evalAnf callee { st with env := updEnv st.env tmp res } rest
    | none => .trap st
  | .ifElse cond thenBr elseBr =>
    if evalPureExpr st.env cond != 0#64 then
      evalAnf callee st thenBr
    else
      evalAnf callee st elseBr

/-- CPS-style ANF lowering from `SrcExpr` into explicit sequential temporary bindings over pure
Table 3 `PureExpr` operands, allocating fresh temporaries monotonically starting at `next`. -/
def lowerAnfWith : SrcExpr → Nat → (Nat → Nat → AnfExpr) → AnfExpr
  | .pure e, next, k =>
    .letPure next e (k next (next + 1))
  | .call fnId arg, next, k =>
    lowerAnfWith arg next (fun av n1 =>
      .letCall n1 fnId (.var av) (k n1 (n1 + 1)))
  | .load addr, next, k =>
    lowerAnfWith addr next (fun av n1 =>
      .letLoad n1 (.var av) (k n1 (n1 + 1)))
  | .store addr val, next, k =>
    lowerAnfWith addr next (fun av n1 =>
      lowerAnfWith val n1 (fun vv n2 =>
        .letStore n2 (.var av) (.var vv) (k n2 (n2 + 1))))
  | .binop op l r, next, k =>
    lowerAnfWith l next (fun lv n1 =>
      lowerAnfWith r n1 (fun rv n2 =>
        .letPure n2 (.binop op (.var lv) (.var rv)) (k n2 (n2 + 1))))
  | .trapBinop op l r, next, k =>
    lowerAnfWith l next (fun lv n1 =>
      lowerAnfWith r n1 (fun rv n2 =>
        .letTrapBin n2 op (.var lv) (.var rv) (k n2 (n2 + 1))))
  | .shortCircuit .andAnd l r, next, k =>
    lowerAnfWith l next (fun lv n1 =>
      .ifElse (.var lv)
        (lowerAnfWith r n1 (fun rv n2 =>
          .letPure n2 (.unop .logNot (.unop .logNot (.var rv))) (k n2 (n2 + 1))))
        (.letPure n1 (.constBool false) (k n1 (n1 + 1))))
  | .shortCircuit .orOr l r, next, k =>
    lowerAnfWith l next (fun lv n1 =>
      .ifElse (.var lv)
        (.letPure n1 (.constBool true) (k n1 (n1 + 1)))
        (lowerAnfWith r n1 (fun rv n2 =>
          .letPure n2 (.unop .logNot (.unop .logNot (.var rv))) (k n2 (n2 + 1)))))

/-- Top-level ANF lowering with fresh temporary supply starting at `next`. -/
def lowerToAnf (next : Nat) (e : SrcExpr) : AnfExpr :=
  lowerAnfWith e next (fun tmp _ => .retPure (.var tmp))

/-- All variable references inside a `PureExpr` are strictly below `bound`. -/
def PureVarsBelow (bound : Nat) : PureExpr → Prop
  | .constInt _ => True
  | .constBool _ => True
  | .var id => id < bound
  | .unop _ e => PureVarsBelow bound e
  | .binop _ l r => PureVarsBelow bound l ∧ PureVarsBelow bound r

/-- All variable references inside a `SrcExpr` are strictly below `bound`. -/
def SrcVarsBelow (bound : Nat) : SrcExpr → Prop
  | .pure e => PureVarsBelow bound e
  | .call _ arg => SrcVarsBelow bound arg
  | .load addr => SrcVarsBelow bound addr
  | .store addr val => SrcVarsBelow bound addr ∧ SrcVarsBelow bound val
  | .binop _ l r => SrcVarsBelow bound l ∧ SrcVarsBelow bound r
  | .trapBinop _ l r => SrcVarsBelow bound l ∧ SrcVarsBelow bound r
  | .shortCircuit _ l r => SrcVarsBelow bound l ∧ SrcVarsBelow bound r

private theorem PureVarsBelow_mono {b1 b2 : Nat} {e : PureExpr}
    (hle : b1 ≤ b2) (h : PureVarsBelow b1 e) : PureVarsBelow b2 e := by
  induction e with
  | constInt _ => trivial
  | constBool _ => trivial
  | var id => exact Nat.lt_of_lt_of_le h hle
  | unop _ e ih => exact ih h
  | binop _ l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩

private theorem SrcVarsBelow_mono {b1 b2 : Nat} {e : SrcExpr}
    (hle : b1 ≤ b2) (h : SrcVarsBelow b1 e) : SrcVarsBelow b2 e := by
  induction e with
  | pure e => exact PureVarsBelow_mono hle h
  | call _ arg ih => exact ih h
  | load addr ih => exact ih h
  | store addr val iha ihv => exact ⟨iha h.1, ihv h.2⟩
  | binop _ l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩
  | trapBinop _ l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩
  | shortCircuit _ l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩

private theorem evalPureExpr_congr_below {bound : Nat} {e1 e2 : ExprEnv} {pe : PureExpr}
    (hb : PureVarsBelow bound pe) (heq : ∀ x < bound, e1 x = e2 x) :
    evalPureExpr e1 pe = evalPureExpr e2 pe := by
  induction pe with
  | constInt _ => rfl
  | constBool _ => rfl
  | var id => exact heq id hb
  | unop op e ih => simp [evalPureExpr, ih hb]
  | binop op l r ihl ihr => simp [evalPureExpr, ihl hb.1, ihr hb.2]

private theorem evalSrcL2R_preserves_env (callee : CalleeModel) (st : AnfState) (se : SrcExpr) :
    match evalSrcL2R callee st se with
    | .ok st' _ => st'.env = st.env
    | .trap st' => st'.env = st.env := by
  induction se generalizing st with
  | pure _ => rfl
  | call fnId arg ih =>
    have h := ih st
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee st arg with
    | trap st1 => simp [h1] at h; exact h
    | ok st1 av => simp [h1] at h; exact h
  | load addr ih =>
    have h := ih st
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee st addr with
    | trap st1 => simp [h1] at h; exact h
    | ok st1 av => simp [h1] at h; exact h
  | store addr val iha ihv =>
    have ha := iha st
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee st addr with
    | trap st1 => simp [h1] at ha; exact ha
    | ok st1 av =>
      simp [h1] at ha
      have hv := ihv st1
      dsimp only
      cases h2 : evalSrcL2R callee st1 val with
      | trap st2 => simp [h2] at hv; exact hv.trans ha
      | ok st2 vv => simp [h2] at hv; exact hv.trans ha
  | binop op l r ihl ihr =>
    have hl := ihl st
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee st l with
    | trap st1 => simp [h1] at hl; exact hl
    | ok st1 lv =>
      simp [h1] at hl
      have hr := ihr st1
      dsimp only
      cases h2 : evalSrcL2R callee st1 r with
      | trap st2 => simp [h2] at hr; exact hr.trans hl
      | ok st2 rv => simp [h2] at hr; exact hr.trans hl
  | trapBinop op l r ihl ihr =>
    have hl := ihl st
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee st l with
    | trap st1 => simp [h1] at hl; exact hl
    | ok st1 lv =>
      simp [h1] at hl
      have hr := ihr st1
      dsimp only
      cases h2 : evalSrcL2R callee st1 r with
      | trap st2 => simp [h2] at hr; exact hr.trans hl
      | ok st2 rv =>
        simp [h2] at hr
        dsimp only
        cases evalTrapBinOp op lv rv <;> exact hr.trans hl
  | shortCircuit op l r ihl ihr =>
    have hl := ihl st
    cases op with
    | andAnd =>
      unfold evalSrcL2R
      cases h1 : evalSrcL2R callee st l with
      | trap st1 => simp [h1] at hl; exact hl
      | ok st1 lv =>
        simp [h1] at hl
        dsimp only
        by_cases hc : (lv != 0#64) = true
        · simp only [hc, ↓reduceIte]
          have hr := ihr st1
          cases h2 : evalSrcL2R callee st1 r with
          | trap st2 => simp [h2] at hr; exact hr.trans hl
          | ok st2 rv => simp [h2] at hr; exact hr.trans hl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact hl
    | orOr =>
      unfold evalSrcL2R
      cases h1 : evalSrcL2R callee st l with
      | trap st1 => simp [h1] at hl; exact hl
      | ok st1 lv =>
        simp [h1] at hl
        dsimp only
        by_cases hc : (lv != 0#64) = true
        · simp only [hc, ↓reduceIte]
          exact hl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          have hr := ihr st1
          cases h2 : evalSrcL2R callee st1 r with
          | trap st2 => simp [h2] at hr; exact hr.trans hl
          | ok st2 rv => simp [h2] at hr; exact hr.trans hl

/-- Evaluating a `SrcExpr` only reads variables below `bound`, so replacing `env` with any
extension `env'` agreeing on `< bound` yields the exact same result, memory, and trace. -/
private theorem evalSrcL2R_congr_env (callee : CalleeModel) {bound : Nat}
    {se : SrcExpr} {e1 e2 : ExprEnv} {m : WordMem} {tr : List ObsEvent}
    (hb : SrcVarsBelow bound se) (heq : ∀ x < bound, e1 x = e2 x) :
    match evalSrcL2R callee ⟨e1, m, tr⟩ se, evalSrcL2R callee ⟨e2, m, tr⟩ se with
    | .ok s1 v1, .ok s2 v2 => v1 = v2 ∧ s1.mem = s2.mem ∧ s1.trace = s2.trace
    | .trap s1, .trap s2 => s1.mem = s2.mem ∧ s1.trace = s2.trace
    | _, _ => False := by
  induction se generalizing m tr with
  | pure pe =>
    exact ⟨evalPureExpr_congr_below hb heq, rfl, rfl⟩
  | call fnId arg ih =>
    have ha := ih (m := m) (tr := tr) hb
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee ⟨e1, m, tr⟩ arg with
    | trap s1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ arg with
      | trap s2 => simp [h1, h2] at ha ⊢; exact ha
      | ok s2 v2 => simp [h1, h2] at ha
    | ok s1 v1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ arg with
      | trap s2 => simp [h1, h2] at ha
      | ok s2 v2 =>
        simp [h1, h2] at ha ⊢
        rcases ha with ⟨rfl, hm, ht⟩
        simp [hm, ht]
  | load addr ih =>
    have ha := ih (m := m) (tr := tr) hb
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee ⟨e1, m, tr⟩ addr with
    | trap s1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ addr with
      | trap s2 => simp [h1, h2] at ha ⊢; exact ha
      | ok s2 v2 => simp [h1, h2] at ha
    | ok s1 v1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ addr with
      | trap s2 => simp [h1, h2] at ha
      | ok s2 v2 =>
        simp [h1, h2] at ha ⊢
        rcases ha with ⟨rfl, hm, ht⟩
        simp [hm, ht]
  | store addr val iha ihv =>
    have ha := iha (m := m) (tr := tr) hb.1
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee ⟨e1, m, tr⟩ addr with
    | trap s1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ addr with
      | trap s2 => simp [h1, h2] at ha ⊢; exact ha
      | ok s2 v2 => simp [h1, h2] at ha
    | ok s1 av1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ addr with
      | trap s2 => simp [h1, h2] at ha
      | ok s2 av2 =>
        simp [h1, h2] at ha
        rcases ha with ⟨hav, hm, ht⟩
        have he1 : s1.env = e1 := by
          have := evalSrcL2R_preserves_env callee ⟨e1, m, tr⟩ addr
          simpa [h1] using this
        have he2 : s2.env = e2 := by
          have := evalSrcL2R_preserves_env callee ⟨e2, m, tr⟩ addr
          simpa [h2] using this
        have hs1 : s1 = ⟨e1, s1.mem, s1.trace⟩ := by cases s1; simp at he1; subst he1; rfl
        have hs2 : s2 = ⟨e2, s1.mem, s1.trace⟩ := by
          cases s2; simp at he2 hm ht; subst he2; subst hm; subst ht; rfl
        have hv := ihv (m := s1.mem) (tr := s1.trace) hb.2
        dsimp only
        rw [hs1, hs2, hav]
        cases hv1 : evalSrcL2R callee ⟨e1, s1.mem, s1.trace⟩ val with
        | trap t1 =>
          cases hv2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ val with
          | trap t2 => simp [hv1, hv2] at hv ⊢; exact hv
          | ok t2 _ => simp [hv1, hv2] at hv
        | ok t1 vv1 =>
          cases hv2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ val with
          | trap t2 => simp [hv1, hv2] at hv
          | ok t2 vv2 =>
            simp [hv1, hv2] at hv ⊢
            rcases hv with ⟨rfl, hmt, htt⟩
            simp [hmt, htt]
  | binop op l r ihl ihr =>
    have hl := ihl (m := m) (tr := tr) hb.1
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee ⟨e1, m, tr⟩ l with
    | trap s1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
      | trap s2 => simp [h1, h2] at hl ⊢; exact hl
      | ok s2 _ => simp [h1, h2] at hl
    | ok s1 lv1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
      | trap s2 => simp [h1, h2] at hl
      | ok s2 lv2 =>
        simp [h1, h2] at hl
        rcases hl with ⟨hlv, hm, ht⟩
        have he1 : s1.env = e1 := by
          have := evalSrcL2R_preserves_env callee ⟨e1, m, tr⟩ l
          simpa [h1] using this
        have he2 : s2.env = e2 := by
          have := evalSrcL2R_preserves_env callee ⟨e2, m, tr⟩ l
          simpa [h2] using this
        have hs1 : s1 = ⟨e1, s1.mem, s1.trace⟩ := by cases s1; simp at he1; subst he1; rfl
        have hs2 : s2 = ⟨e2, s1.mem, s1.trace⟩ := by
          cases s2; simp at he2 hm ht; subst he2; subst hm; subst ht; rfl
        have hr := ihr (m := s1.mem) (tr := s1.trace) hb.2
        dsimp only
        rw [hs1, hs2, hlv]
        cases hr1 : evalSrcL2R callee ⟨e1, s1.mem, s1.trace⟩ r with
        | trap t1 =>
          cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
          | trap t2 => simp [hr1, hr2] at hr ⊢; exact hr
          | ok t2 _ => simp [hr1, hr2] at hr
        | ok t1 rv1 =>
          cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
          | trap t2 => simp [hr1, hr2] at hr
          | ok t2 rv2 =>
            simp [hr1, hr2] at hr ⊢
            rcases hr with ⟨rfl, hmt, htt⟩
            simp [hmt, htt]
  | trapBinop op l r ihl ihr =>
    have hl := ihl (m := m) (tr := tr) hb.1
    unfold evalSrcL2R
    cases h1 : evalSrcL2R callee ⟨e1, m, tr⟩ l with
    | trap s1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
      | trap s2 => simp [h1, h2] at hl ⊢; exact hl
      | ok s2 _ => simp [h1, h2] at hl
    | ok s1 lv1 =>
      cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
      | trap s2 => simp [h1, h2] at hl
      | ok s2 lv2 =>
        simp [h1, h2] at hl
        rcases hl with ⟨hlv, hm, ht⟩
        have he1 : s1.env = e1 := by
          have := evalSrcL2R_preserves_env callee ⟨e1, m, tr⟩ l
          simpa [h1] using this
        have he2 : s2.env = e2 := by
          have := evalSrcL2R_preserves_env callee ⟨e2, m, tr⟩ l
          simpa [h2] using this
        have hs1 : s1 = ⟨e1, s1.mem, s1.trace⟩ := by cases s1; simp at he1; subst he1; rfl
        have hs2 : s2 = ⟨e2, s1.mem, s1.trace⟩ := by
          cases s2; simp at he2 hm ht; subst he2; subst hm; subst ht; rfl
        have hr := ihr (m := s1.mem) (tr := s1.trace) hb.2
        dsimp only
        rw [hs1, hs2, hlv]
        cases hr1 : evalSrcL2R callee ⟨e1, s1.mem, s1.trace⟩ r with
        | trap t1 =>
          cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
          | trap t2 => simp [hr1, hr2] at hr ⊢; exact hr
          | ok t2 _ => simp [hr1, hr2] at hr
        | ok t1 rv1 =>
          cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
          | trap t2 => simp [hr1, hr2] at hr
          | ok t2 rv2 =>
            simp [hr1, hr2] at hr ⊢
            rcases hr with ⟨rfl, hmt, htt⟩
            cases evalTrapBinOp op lv2 rv1 <;> simp [hmt, htt]
  | shortCircuit op l r ihl ihr =>
    have hl := ihl (m := m) (tr := tr) hb.1
    cases op with
    | andAnd =>
      unfold evalSrcL2R
      cases h1 : evalSrcL2R callee ⟨e1, m, tr⟩ l with
      | trap s1 =>
        cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
        | trap s2 => simp [h1, h2] at hl ⊢; exact hl
        | ok s2 _ => simp [h1, h2] at hl
      | ok s1 lv1 =>
        cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
        | trap s2 => simp [h1, h2] at hl
        | ok s2 lv2 =>
          simp [h1, h2] at hl
          rcases hl with ⟨hlv, hm, ht⟩
          have he1 : s1.env = e1 := by
            have := evalSrcL2R_preserves_env callee ⟨e1, m, tr⟩ l
            simpa [h1] using this
          have he2 : s2.env = e2 := by
            have := evalSrcL2R_preserves_env callee ⟨e2, m, tr⟩ l
            simpa [h2] using this
          have hs1 : s1 = ⟨e1, s1.mem, s1.trace⟩ := by cases s1; simp at he1; subst he1; rfl
          have hs2 : s2 = ⟨e2, s1.mem, s1.trace⟩ := by
            cases s2; simp at he2 hm ht; subst he2; subst hm; subst ht; rfl
          dsimp only
          rw [hs1, hs2, hlv]
          by_cases hc : (lv2 != 0#64) = true
          · simp only [hc, ↓reduceIte]
            have hr := ihr (m := s1.mem) (tr := s1.trace) hb.2
            cases hr1 : evalSrcL2R callee ⟨e1, s1.mem, s1.trace⟩ r with
            | trap t1 =>
              cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
              | trap t2 => simp [hr1, hr2] at hr ⊢; exact hr
              | ok t2 _ => simp [hr1, hr2] at hr
            | ok t1 rv1 =>
              cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
              | trap t2 => simp [hr1, hr2] at hr
              | ok t2 rv2 =>
                simp [hr1, hr2] at hr ⊢
                rcases hr with ⟨rfl, hmt, htt⟩
                simp [hmt, htt]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, true_and]
    | orOr =>
      unfold evalSrcL2R
      cases h1 : evalSrcL2R callee ⟨e1, m, tr⟩ l with
      | trap s1 =>
        cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
        | trap s2 => simp [h1, h2] at hl ⊢; exact hl
        | ok s2 _ => simp [h1, h2] at hl
      | ok s1 lv1 =>
        cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ l with
        | trap s2 => simp [h1, h2] at hl
        | ok s2 lv2 =>
          simp [h1, h2] at hl
          rcases hl with ⟨hlv, hm, ht⟩
          have he1 : s1.env = e1 := by
            have := evalSrcL2R_preserves_env callee ⟨e1, m, tr⟩ l
            simpa [h1] using this
          have he2 : s2.env = e2 := by
            have := evalSrcL2R_preserves_env callee ⟨e2, m, tr⟩ l
            simpa [h2] using this
          have hs1 : s1 = ⟨e1, s1.mem, s1.trace⟩ := by cases s1; simp at he1; subst he1; rfl
          have hs2 : s2 = ⟨e2, s1.mem, s1.trace⟩ := by
            cases s2; simp at he2 hm ht; subst he2; subst hm; subst ht; rfl
          dsimp only
          rw [hs1, hs2, hlv]
          by_cases hc : (lv2 != 0#64) = true
          · simp only [hc, ↓reduceIte, true_and]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hr := ihr (m := s1.mem) (tr := s1.trace) hb.2
            cases hr1 : evalSrcL2R callee ⟨e1, s1.mem, s1.trace⟩ r with
            | trap t1 =>
              cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
              | trap t2 => simp [hr1, hr2] at hr ⊢; exact hr
              | ok t2 _ => simp [hr1, hr2] at hr
            | ok t1 rv1 =>
              cases hr2 : evalSrcL2R callee ⟨e2, s1.mem, s1.trace⟩ r with
              | trap t2 => simp [hr1, hr2] at hr
              | ok t2 rv2 =>
                simp [hr1, hr2] at hr ⊢
                rcases hr with ⟨rfl, hmt, htt⟩
                simp [hmt, htt]

/-- Helper turning `evalSrcL2R_congr_env` into clean rewrite equations for `.ok` / `.trap`. -/
private theorem evalSrcL2R_extend_ok (callee : CalleeModel) {bound : Nat}
    {se : SrcExpr} {e1 e2 : ExprEnv} {m m' : WordMem} {tr tr' : List ObsEvent} {v : Word}
    (hb : SrcVarsBelow bound se) (heq : ∀ x < bound, e1 x = e2 x)
    (h : evalSrcL2R callee ⟨e1, m, tr⟩ se = .ok ⟨e1, m', tr'⟩ v) :
    evalSrcL2R callee ⟨e2, m, tr⟩ se = .ok ⟨e2, m', tr'⟩ v := by
  have hc := evalSrcL2R_congr_env callee (m := m) (tr := tr) hb heq
  rw [h] at hc
  cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ se with
  | trap s2 => simp [h2] at hc
  | ok s2 v2 =>
    simp [h2] at hc
    rcases hc with ⟨rfl, hm, ht⟩
    have he2 : s2.env = e2 := by
      have := evalSrcL2R_preserves_env callee ⟨e2, m, tr⟩ se
      simpa [h2] using this
    cases s2; simp at he2 hm ht; subst he2; subst hm; subst ht; rfl

private theorem evalSrcL2R_extend_trap (callee : CalleeModel) {bound : Nat}
    {se : SrcExpr} {e1 e2 : ExprEnv} {m m' : WordMem} {tr tr' : List ObsEvent}
    (hb : SrcVarsBelow bound se) (heq : ∀ x < bound, e1 x = e2 x)
    (h : evalSrcL2R callee ⟨e1, m, tr⟩ se = .trap ⟨e1, m', tr'⟩) :
    evalSrcL2R callee ⟨e2, m, tr⟩ se = .trap ⟨e2, m', tr'⟩ := by
  have hc := evalSrcL2R_congr_env callee (m := m) (tr := tr) hb heq
  rw [h] at hc
  cases h2 : evalSrcL2R callee ⟨e2, m, tr⟩ se with
  | ok s2 v2 => simp [h2] at hc
  | trap s2 =>
    simp [h2] at hc
    rcases hc with ⟨hm, ht⟩
    have he2 : s2.env = e2 := by
      have := evalSrcL2R_preserves_env callee ⟨e2, m, tr⟩ se
      simpa [h2] using this
    cases s2; simp at he2 hm ht; subst he2; subst hm; subst ht; rfl

/-- Core CPS soundness lemma for `lowerAnfWith`. -/
private theorem evalAnf_lowerAnfWith (callee : CalleeModel) (se : SrcExpr)
    (next : Nat) (st : AnfState) (k : Nat → Nat → AnfExpr)
    (hfresh : SrcVarsBelow next se) :
    match evalSrcL2R callee st se with
    | .ok st' v =>
      ∃ tmp next' env',
        next ≤ tmp ∧ tmp < next' ∧
        (∀ x < next, env' x = st'.env x) ∧
        env' tmp = v ∧
        evalAnf callee st (lowerAnfWith se next k) =
          evalAnf callee { st' with env := env' } (k tmp next')
    | .trap st' =>
      ∃ env',
        (∀ x < next, env' x = st'.env x) ∧
        evalAnf callee st (lowerAnfWith se next k) =
          .trap { st' with env := env' } := by
  induction se generalizing next st k with
  | pure pe =>
    simp only [evalSrcL2R, lowerAnfWith, evalAnf]
    refine ⟨next, next + 1, updEnv st.env next (evalPureExpr st.env pe),
      Nat.le_refl _, Nat.lt_succ_self _, ?_, ?_, rfl⟩
    · intro x hx
      have hne : x ≠ next := Nat.ne_of_lt hx
      simp [updEnv, hne]
    · simp [updEnv]
  | call fnId arg ih =>
    simp only [lowerAnfWith, evalSrcL2R]
    have harg := ih next st (fun av n1 => .letCall n1 fnId (.var av) (k n1 (n1 + 1))) hfresh
    cases h1 : evalSrcL2R callee st arg with
    | trap st1 =>
      rw [h1] at harg
      exact harg
    | ok st1 av =>
      rw [h1] at harg
      rcases harg with ⟨tmp, n1, env1, hle, hlt, heq, hval, heval⟩
      refine ⟨n1, n1 + 1, updEnv env1 n1 (callee fnId av st1.mem).1,
        by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro x hx
        have hne : x ≠ n1 := by omega
        simp [updEnv, hne, heq x hx]
      · simp [updEnv]
      · rw [heval]
        simp only [evalAnf, evalPureExpr, hval]
  | load addr ih =>
    simp only [lowerAnfWith, evalSrcL2R]
    have haddr := ih next st (fun av n1 => .letLoad n1 (.var av) (k n1 (n1 + 1))) hfresh
    cases h1 : evalSrcL2R callee st addr with
    | trap st1 =>
      rw [h1] at haddr
      exact haddr
    | ok st1 av =>
      rw [h1] at haddr
      rcases haddr with ⟨tmp, n1, env1, hle, hlt, heq, hval, heval⟩
      refine ⟨n1, n1 + 1, updEnv env1 n1 (st1.mem av.toNat),
        by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro x hx
        have hne : x ≠ n1 := by omega
        simp [updEnv, hne, heq x hx]
      · simp [updEnv]
      · rw [heval]
        simp only [evalAnf, evalPureExpr, hval]
  | store addr val iha ihv =>
    simp only [lowerAnfWith, evalSrcL2R]
    have ha := iha next st
      (fun av n1 => lowerAnfWith val n1 (fun vv n2 => .letStore n2 (.var av) (.var vv) (k n2 (n2 + 1))))
      hfresh.1
    cases h1 : evalSrcL2R callee st addr with
    | trap st1 =>
      rw [h1] at ha
      exact ha
    | ok st1 av =>
      rw [h1] at ha
      rcases ha with ⟨avTmp, n1, env1, hle1, hlt1, heq1, hval1, heval1⟩
      have hst1Env : st1.env = st.env := by
        have := evalSrcL2R_preserves_env callee st addr
        simpa [h1] using this
      have hbVal : SrcVarsBelow n1 val := SrcVarsBelow_mono (by omega) hfresh.2
      have hv := ihv n1 { st1 with env := env1 }
        (fun vv n2 => .letStore n2 (.var avTmp) (.var vv) (k n2 (n2 + 1))) hbVal
      cases h2 : evalSrcL2R callee st1 val with
      | trap st2 =>
        have hst2Env : st2.env = st.env := by
          have := evalSrcL2R_preserves_env callee st1 val
          simpa [h2, hst1Env] using this
        have h2' : evalSrcL2R callee { st1 with env := env1 } val =
            .trap { st2 with env := env1 } := by
          have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
          cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
          exact evalSrcL2R_extend_trap callee hfresh.2 heqSub h2
        rw [h2'] at hv
        rcases hv with ⟨env2, heq2, heval2⟩
        simp only [h2]
        refine ⟨env2, ?_, ?_⟩
        · intro x hx
          simp only [heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
        · rw [heval1, heval2]
      | ok st2 vv =>
        have hst2Env : st2.env = st.env := by
          have := evalSrcL2R_preserves_env callee st1 val
          simpa [h2, hst1Env] using this
        have h2' : evalSrcL2R callee { st1 with env := env1 } val =
            .ok { st2 with env := env1 } vv := by
          have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
          cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
          exact evalSrcL2R_extend_ok callee hfresh.2 heqSub h2
        rw [h2'] at hv
        rcases hv with ⟨vvTmp, n2, env2, hle2, hlt2, heq2, hval2, heval2⟩
        simp only [h2]
        have havEq : env2 avTmp = av := by simpa only [hval1] using heq2 avTmp hlt1
        refine ⟨n2, n2 + 1, updEnv env2 n2 vv,
          by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
        · intro x hx
          have hne : x ≠ n2 := by omega
          simp [updEnv, hne, heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
        · simp [updEnv]
        · rw [heval1, heval2]
          simp only [evalAnf, evalPureExpr, havEq, hval2]
  | binop op l r ihl ihr =>
    simp only [lowerAnfWith, evalSrcL2R]
    have hl := ihl next st
      (fun lv n1 => lowerAnfWith r n1 (fun rv n2 => .letPure n2 (.binop op (.var lv) (.var rv)) (k n2 (n2 + 1))))
      hfresh.1
    cases h1 : evalSrcL2R callee st l with
    | trap st1 =>
      rw [h1] at hl
      exact hl
    | ok st1 lv =>
      rw [h1] at hl
      rcases hl with ⟨lvTmp, n1, env1, hle1, hlt1, heq1, hval1, heval1⟩
      have hst1Env : st1.env = st.env := by
        have := evalSrcL2R_preserves_env callee st l
        simpa [h1] using this
      have hbR : SrcVarsBelow n1 r := SrcVarsBelow_mono (by omega) hfresh.2
      have hr := ihr n1 { st1 with env := env1 }
        (fun rv n2 => .letPure n2 (.binop op (.var lvTmp) (.var rv)) (k n2 (n2 + 1))) hbR
      cases h2 : evalSrcL2R callee st1 r with
      | trap st2 =>
        have hst2Env : st2.env = st.env := by
          have := evalSrcL2R_preserves_env callee st1 r
          simpa [h2, hst1Env] using this
        have h2' : evalSrcL2R callee { st1 with env := env1 } r =
            .trap { st2 with env := env1 } := by
          have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
          cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
          exact evalSrcL2R_extend_trap callee hfresh.2 heqSub h2
        rw [h2'] at hr
        rcases hr with ⟨env2, heq2, heval2⟩
        simp only [h2]
        refine ⟨env2, ?_, ?_⟩
        · intro x hx
          simp only [heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
        · rw [heval1, heval2]
      | ok st2 rv =>
        have hst2Env : st2.env = st.env := by
          have := evalSrcL2R_preserves_env callee st1 r
          simpa [h2, hst1Env] using this
        have h2' : evalSrcL2R callee { st1 with env := env1 } r =
            .ok { st2 with env := env1 } rv := by
          have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
          cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
          exact evalSrcL2R_extend_ok callee hfresh.2 heqSub h2
        rw [h2'] at hr
        rcases hr with ⟨rvTmp, n2, env2, hle2, hlt2, heq2, hval2, heval2⟩
        simp only [h2]
        have hlvEq : env2 lvTmp = lv := by simpa only [hval1] using heq2 lvTmp hlt1
        refine ⟨n2, n2 + 1, updEnv env2 n2 (evalPureBinOp op lv rv),
          by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
        · intro x hx
          have hne : x ≠ n2 := by omega
          simp [updEnv, hne, heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
        · simp [updEnv]
        · rw [heval1, heval2]
          simp only [evalAnf, evalPureExpr, hlvEq, hval2]
  | trapBinop op l r ihl ihr =>
    simp only [lowerAnfWith, evalSrcL2R]
    have hl := ihl next st
      (fun lv n1 => lowerAnfWith r n1 (fun rv n2 => .letTrapBin n2 op (.var lv) (.var rv) (k n2 (n2 + 1))))
      hfresh.1
    cases h1 : evalSrcL2R callee st l with
    | trap st1 =>
      rw [h1] at hl
      exact hl
    | ok st1 lv =>
      rw [h1] at hl
      rcases hl with ⟨lvTmp, n1, env1, hle1, hlt1, heq1, hval1, heval1⟩
      have hst1Env : st1.env = st.env := by
        have := evalSrcL2R_preserves_env callee st l
        simpa [h1] using this
      have hbR : SrcVarsBelow n1 r := SrcVarsBelow_mono (by omega) hfresh.2
      have hr := ihr n1 { st1 with env := env1 }
        (fun rv n2 => .letTrapBin n2 op (.var lvTmp) (.var rv) (k n2 (n2 + 1))) hbR
      cases h2 : evalSrcL2R callee st1 r with
      | trap st2 =>
        have hst2Env : st2.env = st.env := by
          have := evalSrcL2R_preserves_env callee st1 r
          simpa [h2, hst1Env] using this
        have h2' : evalSrcL2R callee { st1 with env := env1 } r =
            .trap { st2 with env := env1 } := by
          have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
          cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
          exact evalSrcL2R_extend_trap callee hfresh.2 heqSub h2
        rw [h2'] at hr
        rcases hr with ⟨env2, heq2, heval2⟩
        simp only [h2]
        refine ⟨env2, ?_, ?_⟩
        · intro x hx
          simp only [heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
        · rw [heval1, heval2]
      | ok st2 rv =>
        have hst2Env : st2.env = st.env := by
          have := evalSrcL2R_preserves_env callee st1 r
          simpa [h2, hst1Env] using this
        have h2' : evalSrcL2R callee { st1 with env := env1 } r =
            .ok { st2 with env := env1 } rv := by
          have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
          cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
          exact evalSrcL2R_extend_ok callee hfresh.2 heqSub h2
        rw [h2'] at hr
        rcases hr with ⟨rvTmp, n2, env2, hle2, hlt2, heq2, hval2, heval2⟩
        simp only [h2]
        have hlvEq : env2 lvTmp = lv := by simpa only [hval1] using heq2 lvTmp hlt1
        cases hop : evalTrapBinOp op lv rv with
        | none =>
          refine ⟨env2, ?_, ?_⟩
          · intro x hx
            simp only [heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
          · rw [heval1, heval2]
            simp only [evalAnf, evalPureExpr, hlvEq, hval2, hop]
        | some res =>
          refine ⟨n2, n2 + 1, updEnv env2 n2 res,
            by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
          · intro x hx
            have hne : x ≠ n2 := by omega
            simp [updEnv, hne, heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
          · simp [updEnv]
          · rw [heval1, heval2]
            simp only [evalAnf, evalPureExpr, hlvEq, hval2, hop]
  | shortCircuit op l r ihl ihr =>
    cases op with
    | andAnd =>
      simp only [lowerAnfWith, evalSrcL2R]
      have hl := ihl next st
        (fun lv n1 =>
          .ifElse (.var lv)
            (lowerAnfWith r n1 (fun rv n2 =>
              .letPure n2 (.unop .logNot (.unop .logNot (.var rv))) (k n2 (n2 + 1))))
            (.letPure n1 (.constBool false) (k n1 (n1 + 1))))
        hfresh.1
      cases h1 : evalSrcL2R callee st l with
      | trap st1 =>
        rw [h1] at hl
        exact hl
      | ok st1 lv =>
        rw [h1] at hl
        rcases hl with ⟨lvTmp, n1, env1, hle1, hlt1, heq1, hval1, heval1⟩
        have hst1Env : st1.env = st.env := by
          have := evalSrcL2R_preserves_env callee st l
          simpa [h1] using this
        by_cases hc : (lv != 0#64) = true
        · simp only [hc, ↓reduceIte]
          have hbR : SrcVarsBelow n1 r := SrcVarsBelow_mono (by omega) hfresh.2
          have hr := ihr n1 { st1 with env := env1 }
            (fun rv n2 =>
              .letPure n2 (.unop .logNot (.unop .logNot (.var rv))) (k n2 (n2 + 1))) hbR
          cases h2 : evalSrcL2R callee st1 r with
          | trap st2 =>
            have hst2Env : st2.env = st.env := by
              have := evalSrcL2R_preserves_env callee st1 r
              simpa [h2, hst1Env] using this
            have h2' : evalSrcL2R callee { st1 with env := env1 } r =
                .trap { st2 with env := env1 } := by
              have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
              cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
              exact evalSrcL2R_extend_trap callee hfresh.2 heqSub h2
            rw [h2'] at hr
            rcases hr with ⟨env2, heq2, heval2⟩
            refine ⟨env2, ?_, ?_⟩
            · intro x hx
              simp only [heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
            · rw [heval1]
              simp only [evalAnf, evalPureExpr, hval1, hc, ↓reduceIte]
              exact heval2
          | ok st2 rv =>
            have hst2Env : st2.env = st.env := by
              have := evalSrcL2R_preserves_env callee st1 r
              simpa [h2, hst1Env] using this
            have h2' : evalSrcL2R callee { st1 with env := env1 } r =
                .ok { st2 with env := env1 } rv := by
              have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
              cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
              exact evalSrcL2R_extend_ok callee hfresh.2 heqSub h2
            rw [h2'] at hr
            rcases hr with ⟨rvTmp, n2, env2, hle2, hlt2, heq2, hval2, heval2⟩
            have hdneg : evalPureUnOp .logNot (evalPureUnOp .logNot rv) = boolToWord (rv != 0#64) := by
              by_cases hz : rv = 0#64 <;> simp [hz, evalPureUnOp, boolToWord]
            refine ⟨n2, n2 + 1, updEnv env2 n2 (boolToWord (rv != 0#64)),
              by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
            · intro x hx
              have hne : x ≠ n2 := by omega
              simp [updEnv, hne, heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
            · simp [updEnv]
            · rw [heval1]
              simp only [evalAnf, evalPureExpr, hval1, hc, ↓reduceIte]
              rw [heval2]
              simp only [evalAnf, evalPureExpr, hval2, hdneg]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          refine ⟨n1, n1 + 1, updEnv env1 n1 0#64,
            by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
          · intro x hx
            have hne : x ≠ n1 := by omega
            simp [updEnv, hne, heq1 x hx]
          · simp [updEnv]
          · rw [heval1]
            simp only [evalAnf, evalPureExpr, hval1, hc, Bool.false_eq_true, ↓reduceIte, boolToWord]
    | orOr =>
      simp only [lowerAnfWith, evalSrcL2R]
      have hl := ihl next st
        (fun lv n1 =>
          .ifElse (.var lv)
            (.letPure n1 (.constBool true) (k n1 (n1 + 1)))
            (lowerAnfWith r n1 (fun rv n2 =>
              .letPure n2 (.unop .logNot (.unop .logNot (.var rv))) (k n2 (n2 + 1)))))
        hfresh.1
      cases h1 : evalSrcL2R callee st l with
      | trap st1 =>
        rw [h1] at hl
        exact hl
      | ok st1 lv =>
        rw [h1] at hl
        rcases hl with ⟨lvTmp, n1, env1, hle1, hlt1, heq1, hval1, heval1⟩
        have hst1Env : st1.env = st.env := by
          have := evalSrcL2R_preserves_env callee st l
          simpa [h1] using this
        by_cases hc : (lv != 0#64) = true
        · simp only [hc, ↓reduceIte]
          refine ⟨n1, n1 + 1, updEnv env1 n1 1#64,
            by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
          · intro x hx
            have hne : x ≠ n1 := by omega
            simp [updEnv, hne, heq1 x hx]
          · simp [updEnv]
          · rw [heval1]
            simp only [evalAnf, evalPureExpr, hval1, hc, ↓reduceIte, boolToWord]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          have hbR : SrcVarsBelow n1 r := SrcVarsBelow_mono (by omega) hfresh.2
          have hr := ihr n1 { st1 with env := env1 }
            (fun rv n2 =>
              .letPure n2 (.unop .logNot (.unop .logNot (.var rv))) (k n2 (n2 + 1))) hbR
          cases h2 : evalSrcL2R callee st1 r with
          | trap st2 =>
            have hst2Env : st2.env = st.env := by
              have := evalSrcL2R_preserves_env callee st1 r
              simpa [h2, hst1Env] using this
            have h2' : evalSrcL2R callee { st1 with env := env1 } r =
                .trap { st2 with env := env1 } := by
              have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
              cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
              exact evalSrcL2R_extend_trap callee hfresh.2 heqSub h2
            rw [h2'] at hr
            rcases hr with ⟨env2, heq2, heval2⟩
            refine ⟨env2, ?_, ?_⟩
            · intro x hx
              simp only [heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
            · rw [heval1]
              simp only [evalAnf, evalPureExpr, hval1, hc, Bool.false_eq_true, ↓reduceIte]
              exact heval2
          | ok st2 rv =>
            have hst2Env : st2.env = st.env := by
              have := evalSrcL2R_preserves_env callee st1 r
              simpa [h2, hst1Env] using this
            have h2' : evalSrcL2R callee { st1 with env := env1 } r =
                .ok { st2 with env := env1 } rv := by
              have heqSub : ∀ x < next, st1.env x = env1 x := fun x hx => (heq1 x hx).symm
              cases st1; cases st2; simp at hst1Env hst2Env; subst hst1Env; subst hst2Env
              exact evalSrcL2R_extend_ok callee hfresh.2 heqSub h2
            rw [h2'] at hr
            rcases hr with ⟨rvTmp, n2, env2, hle2, hlt2, heq2, hval2, heval2⟩
            have hdneg : evalPureUnOp .logNot (evalPureUnOp .logNot rv) = boolToWord (rv != 0#64) := by
              by_cases hz : rv = 0#64 <;> simp [hz, evalPureUnOp, boolToWord]
            refine ⟨n2, n2 + 1, updEnv env2 n2 (boolToWord (rv != 0#64)),
              by omega, Nat.lt_succ_self _, ?_, ?_, ?_⟩
            · intro x hx
              have hne : x ≠ n2 := by omega
              simp [updEnv, hne, heq2 x (by omega), heq1 x hx, hst1Env, hst2Env]
            · simp [updEnv]
            · rw [heval1]
              simp only [evalAnf, evalPureExpr, hval1, hc, Bool.false_eq_true, ↓reduceIte]
              rw [heval2]
              simp only [evalAnf, evalPureExpr, hval2, hdneg]

/-- **ANF-Sequencing Soundness**: Lowering any `SrcExpr` (with `call`, `load`, `store`, trapping
`sdiv`/`smod`/`shl`/`shr`, and short-circuiting `&&`/`||`) via `lowerToAnf next` preserves the
exact left-to-right observable trace, final memory state, return value (or trap prefix trace),
and every source variable below `next`. -/
theorem anf_lowering_preserves_l2r_and_mem
    (callee : CalleeModel) (st : AnfState) (se : SrcExpr) (next : Nat)
    (hfresh : SrcVarsBelow next se) :
    match evalSrcL2R callee st se, evalAnf callee st (lowerToAnf next se) with
    | .ok st1 v1, .ok st2 v2 =>
      v2 = v1 ∧ st2.mem = st1.mem ∧ st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x)
    | .trap st1, .trap st2 =>
      st2.mem = st1.mem ∧ st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x)
    | _, _ => False := by
  have h := evalAnf_lowerAnfWith callee se next st (fun tmp _ => .retPure (.var tmp)) hfresh
  simp only [lowerToAnf]
  cases hsrc : evalSrcL2R callee st se with
  | ok st1 v1 =>
    rw [hsrc] at h
    rcases h with ⟨tmp, _, env', _, _, heq, hval, heval⟩
    rw [heval]
    simp only [evalAnf, evalPureExpr, hval]
    exact ⟨trivial, trivial, trivial, heq⟩
  | trap st1 =>
    rw [hsrc] at h
    rcases h with ⟨env', heq, heval⟩
    rw [heval]
    exact ⟨rfl, rfl, heq⟩

/-! ## 4. Counterexample Witness: Unordered C Binary Evaluation Violates Determinism -/

/-- Alternative right-to-left evaluation order for binary expressions (permitted when side-effecting
subexpressions are emitted directly inside unordered C binary operators). -/
def evalBinopR2L (callee : CalleeModel) (st : AnfState) (op : PureBinOp) (l r : SrcExpr) :
    AnfOutcome :=
  match evalSrcL2R callee st r with
  | .trap st1 => .trap st1
  | .ok st1 rv =>
    match evalSrcL2R callee st1 l with
    | .trap st2 => .trap st2
    | .ok st2 lv => .ok st2 (evalPureBinOp op lv rv)

/-- **Counterexample Witness (Unordered C Binary Expression Violates Determinism)**:
Evaluating `(store(0, 10)) + (load(0))` with initial `mem 0 = 1#64`:
- Under left-to-right semantics (`evalSrcL2R`) AND after ANF lowering (`lowerToAnf 0`),
  `store(0, 10)` executes first, so `load(0)` observes `10#64`, producing result `20#64` and
  trace `[store 0 10, load 0 10]`.
- Under right-to-left evaluation (`evalBinopR2L`), legal in unordered C binary expressions,
  `load(0)` executes first and observes `1#64`, producing divergent result `11#64` and
  divergent trace `[load 0 1, store 0 10]`. -/
theorem unordered_c_binop_violates_determinism_witness :
    let callee : CalleeModel := fun _ _ m => (0#64, m)
    let st0 : AnfState := { env := fun _ => 0#64, mem := fun _ => 1#64, trace := [] }
    let lhs : SrcExpr := .store (.pure (.constInt 0#64)) (.pure (.constInt 10#64))
    let rhs : SrcExpr := .load (.pure (.constInt 0#64))
    let expr : SrcExpr := .binop .add lhs rhs
    let l2r := evalSrcL2R callee st0 expr
    let r2l := evalBinopR2L callee st0 .add lhs rhs
    let anf := evalAnf callee st0 (lowerToAnf 0 expr)
    (∃ s1 s2 s3,
      l2r = .ok s1 20#64 ∧
      s1.trace = [.store 0 10#64, .load 0 10#64] ∧
      r2l = .ok s2 11#64 ∧
      s2.trace = [.load 0 1#64, .store 0 10#64] ∧
      anf = .ok s3 20#64 ∧
      s3.trace = s1.trace ∧
      s3.mem 0 = s1.mem 0) := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FermixFormal.FCoreV2PureExprAnf
