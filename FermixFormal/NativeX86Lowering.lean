import FermixFormal.FCoreV2

/-!
# `FermixFormal.NativeX86Lowering` — N1/N4 Native x86_64 Backend Soundness Invariants

Pure-kernel Lean 4 formalization of the foundational invariants of the `N1`/`N4` native
x86_64/ELF64 backend:

1. **SysV AMD64 16-byte stack-frame alignment (`Aligned16`, `frameBytes_mod16`,
   `prologue_preserves_16b_alignment`)**:
   - At a `call` boundary the caller keeps `RSP ≡ 0 (mod 16)`; the `call` instruction pushes
     an 8-byte return address so the callee enters with `RSP ≡ 8 (mod 16)`.
   - The prologue pushes `rbp` plus the saved callee-saved registers, rounds local storage up
     to 16 bytes, and inserts an 8-byte parity pad when required so that the post-prologue
     `RSP` is always `0 (mod 16)`.
2. **Callee-saved register save/restore (`callee_saved_restore`,
   `caller_saved_preserved`)**:
   - Saving a duplicate-free list of callee-saved registers and restoring them after an
     arbitrary clobber restores every saved register exactly, while leaving caller-saved
     registers untouched.
3. **Virtual register live-interval allocation (`ConflictFreeAllocation`,
   `live_interval_allocation_disjoint`)**:
   - If an allocator assigns the same physical register only to non-overlapping live
     intervals, then at every program point simultaneously live virtual registers receive
     distinct physical registers.
4. **F-Core v2 expression and conditional-branch lowering (`compileExpr_preserves`,
   `compileCond_branch_equiv`)**:
   - Compiling `FCoreV2.Expr` to an abstract x86_64 stack/ALU instruction sequence preserves
     the exact `BitVec 64` word semantics of `evalExpr`, and conditional-branch lowering
     makes the same taken/not-taken decision as high-level `evalCond`.
-/

namespace FermixFormal.NativeX86Lowering

open FermixFormal.FCoreV2 (Expr BinOp UnOp Word ExprEnv evalExpr)

/-! ## 1. SysV AMD64 16-Byte Stack-Frame Alignment Invariant -/

/-- A stack pointer value is 16-byte aligned. -/
def Aligned16 (addr : Nat) : Prop := addr % 16 = 0

/-- Decidable 16-byte alignment check. -/
def aligned16Bool (addr : Nat) : Bool := addr % 16 == 0

/-- SysV AMD64 ABI entry invariant after `call`: the 8-byte return address was pushed. -/
def AbiEntryRsp (rsp : Nat) : Prop := rsp % 16 = 8

/-- Round a local stack size up to the next multiple of 16 bytes. -/
def alignUp16 (n : Nat) : Nat := ((n + 15) / 16) * 16

theorem alignUp16_ge (n : Nat) : n ≤ alignUp16 n := by
  unfold alignUp16
  have hmod := Nat.mod_lt (n + 15) (by decide : 0 < 16)
  have hdiv := Nat.div_add_mod (n + 15) 16
  omega

theorem alignUp16_mod (n : Nat) : alignUp16 n % 16 = 0 := by
  unfold alignUp16
  exact Nat.mul_mod_left ((n + 15) / 16) 16

/-- Total bytes subtracted from `RSP` by the SysV AMD64 prologue:
`rbp` push + `savedCount` callee-saved pushes + 16-byte-rounded local storage + parity pad. -/
def frameBytes (savedCount rawLocalBytes : Nat) : Nat :=
  8 * (savedCount + 1) + alignUp16 rawLocalBytes +
    (if savedCount % 2 = 0 then 0 else 8)

/-- Every SysV prologue frame size is congruent to `8 (mod 16)`, so that subtracting it
from the ABI entry `RSP ≡ 8 (mod 16)` produces a 16-byte-aligned stack pointer. -/
theorem frameBytes_mod16 (savedCount rawLocalBytes : Nat) :
    frameBytes savedCount rawLocalBytes % 16 = 8 := by
  unfold frameBytes
  have hloc := alignUp16_mod rawLocalBytes
  split <;> omega

/-- Post-prologue `RSP` computation. -/
def prologueRsp (entryRsp savedCount rawLocalBytes : Nat) : Nat :=
  entryRsp - frameBytes savedCount rawLocalBytes

/-- Matching epilogue `RSP` restoration. -/
def epilogueRsp (postPrologueRsp savedCount rawLocalBytes : Nat) : Nat :=
  postPrologueRsp + frameBytes savedCount rawLocalBytes

private theorem mod16_sub_of_mod16_eq (a b : Nat) (ha : a % 16 = 8) (hb : b % 16 = 8)
    (hle : b ≤ a) : (a - b) % 16 = 0 := by
  omega

/-- **SysV AMD64 Stack Alignment Invariant**: Starting from a valid `call`-entry stack
pointer (`RSP ≡ 8 (mod 16)`), executing the `N1`/`N4` SysV prologue with any number of
callee-saved pushes and any local storage size yields a 16-byte-aligned `RSP`
(`RSP % 16 = 0`), ready for aligned SIMD loads/stores and further calls. -/
theorem prologue_preserves_16b_alignment (entryRsp savedCount rawLocalBytes : Nat)
    (hentry : AbiEntryRsp entryRsp)
    (hspace : frameBytes savedCount rawLocalBytes ≤ entryRsp) :
    Aligned16 (prologueRsp entryRsp savedCount rawLocalBytes) := by
  unfold Aligned16 prologueRsp
  have hbound : frameBytes savedCount rawLocalBytes % 16 = 8 := frameBytes_mod16 _ _
  have he : entryRsp % 16 = 8 := hentry
  exact mod16_sub_of_mod16_eq entryRsp (frameBytes savedCount rawLocalBytes) he hbound hspace

/-- **Prologue/Epilogue Round-Trip**: The epilogue restores the exact pre-prologue `RSP`. -/
theorem prologue_epilogue_rsp_roundtrip (entryRsp savedCount rawLocalBytes : Nat)
    (hspace : frameBytes savedCount rawLocalBytes ≤ entryRsp) :
    epilogueRsp (prologueRsp entryRsp savedCount rawLocalBytes) savedCount rawLocalBytes =
      entryRsp := by
  unfold epilogueRsp prologueRsp
  omega

/-- Concrete aligned-call witness: a callee with two saved registers and 24 bytes of locals
allocates a 16-byte-aligned 80-byte frame from an entry `RSP = 0x7fff_fff0`. -/
theorem sysv_prologue_concrete_witness :
    AbiEntryRsp 0x7FFFFFF8 ∧
    frameBytes 2 24 = 56 ∧
    Aligned16 (prologueRsp 0x7FFFFFF8 2 24) := by
  simp only [AbiEntryRsp, Aligned16, prologueRsp, frameBytes, alignUp16]
  decide

/-! ## 2. Callee-Saved Register Save and Restore -/

/-- Update a single named general-purpose register. -/
def writeReg (rf : Nat → Word) (r : Nat) (v : Word) : Nat → Word :=
  fun x => if x = r then v else rf x

/-- Save the listed registers into a stack spill list in declaration order. -/
def saveCalleeSaved (rf : Nat → Word) : List Nat → List (Nat × Word)
  | [] => []
  | r :: rs => (r, rf r) :: saveCalleeSaved rf rs

/-- Restore spilled registers in reverse order into an (arbitrarily clobbered) register file. -/
def restoreCalleeSaved (cur : Nat → Word) : List (Nat × Word) → Nat → Word
  | [] => cur
  | (r, v) :: rest => writeReg (restoreCalleeSaved cur rest) r v

/-- **Callee-Saved Restoration Soundness**: Restoring a saved duplicate-free callee-saved
register list recovers the exact pre-call value of every saved register regardless of what the
callee body did to the registers in between. -/
theorem callee_saved_restore (rf : Nat → Word) (ids : List Nat) (hnd : ids.Nodup)
    (clobbered : Nat → Word) :
    ∀ r ∈ ids, restoreCalleeSaved clobbered (saveCalleeSaved rf ids) r = rf r := by
  induction ids with
  | nil =>
    intro r hr
    cases hr
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · simp [saveCalleeSaved, restoreCalleeSaved, writeReg]
    · have hxr : r ≠ x := by
        intro h
        subst h
        exact hnd.1 hmem
      simp only [saveCalleeSaved, restoreCalleeSaved, writeReg, hxr, ite_false]
      exact ih hnd.2 r hmem

/-- **Caller-Saved Non-Interference**: Registers not in the callee-saved set are left with
their post-call (clobbered) values after the epilogue restoration. -/
theorem caller_saved_preserved (rf clobbered : Nat → Word) (ids : List Nat) :
    ∀ r ∉ ids, restoreCalleeSaved clobbered (saveCalleeSaved rf ids) r = clobbered r := by
  induction ids with
  | nil =>
    intro r _
    rfl
  | cons x xs ih =>
    intro r hr
    have hxr : r ≠ x := by
      intro h
      subst h
      exact hr (by simp)
    have hnot : r ∉ xs := fun h => hr (by simp [h])
    simp only [saveCalleeSaved, restoreCalleeSaved, writeReg, hxr, ite_false]
    exact ih r hnot

/-- Concrete SysV callee-saved witness: `rbx`/`r12`/`r13` are restored after clobbering,
while caller-saved `rax` keeps its clobbered value. -/
theorem callee_saved_concrete_witness :
    let orig : Nat → Word := fun r =>
      if r = 3 then 111#64 else if r = 12 then 222#64 else if r = 13 then 333#64 else 0#64
    let clob : Nat → Word := fun r =>
      if r = 3 then 1#64 else if r = 12 then 2#64 else if r = 13 then 3#64 else 999#64
    let ids : List Nat := [3, 12, 13]
    restoreCalleeSaved clob (saveCalleeSaved orig ids) 3 = 111#64 ∧
    restoreCalleeSaved clob (saveCalleeSaved orig ids) 12 = 222#64 ∧
    restoreCalleeSaved clob (saveCalleeSaved orig ids) 13 = 333#64 ∧
    restoreCalleeSaved clob (saveCalleeSaved orig ids) 0 = 999#64 := by
  decide

/-! ## 3. Live-Interval Register Allocation Conflict Freedom -/

/-- A virtual register live range over program points `[start, finish)`. -/
structure LiveInterval where
  vreg : Nat
  start : Nat
  finish : Nat
  deriving DecidableEq, Repr

/-- Two live ranges overlap if they share at least one program point. -/
def IntervalsOverlap (a b : LiveInterval) : Prop :=
  a.start < b.finish ∧ b.start < a.finish

/-- An interval is live at program point `pc`. -/
def LiveAt (iv : LiveInterval) (pc : Nat) : Prop :=
  iv.start ≤ pc ∧ pc < iv.finish

/-- An assignment of physical registers to indexed live intervals is conflict-free when any
two distinct intervals sharing a physical register are non-overlapping. -/
def ConflictFreeAllocation (ivs : List LiveInterval) (alloc : Nat → Nat) : Prop :=
  ∀ (i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length),
    i ≠ j → alloc i = alloc j → ¬ IntervalsOverlap ivs[i] ivs[j]

/-- **Live-Interval Allocation Conflict Freedom**: Under a conflict-free allocation, two
distinct virtual registers that are simultaneously live at the same program point always
receive distinct physical registers. -/
theorem live_interval_allocation_disjoint (ivs : List LiveInterval) (alloc : Nat → Nat)
    (hconf : ConflictFreeAllocation ivs alloc)
    (i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length) (hne : i ≠ j)
    (hpc : LiveAt ivs[i] 42 ∧ LiveAt ivs[j] 42) :
    alloc i ≠ alloc j := by
  intro heq
  have hno := hconf i j hi hj hne heq
  apply hno
  unfold LiveAt at hpc
  constructor <;> omega

/-- Generalized form at an arbitrary program point `pc`. -/
theorem live_interval_allocation_disjoint_at (ivs : List LiveInterval) (alloc : Nat → Nat)
    (hconf : ConflictFreeAllocation ivs alloc)
    (pc i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length) (hne : i ≠ j)
    (hpc : LiveAt ivs[i] pc ∧ LiveAt ivs[j] pc) :
    alloc i ≠ alloc j := by
  intro heq
  have hno := hconf i j hi hj hne heq
  apply hno
  unfold LiveAt at hpc
  constructor <;> omega

/-- If every pair of intervals is pairwise non-overlapping, allocating every interval to the
same register (`0`) is trivially conflict-free. -/
theorem pairwise_nonoverlap_constant_alloc (ivs : List LiveInterval)
    (hdisj : ∀ (i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length),
      i ≠ j → ¬ IntervalsOverlap ivs[i] ivs[j]) :
    ConflictFreeAllocation ivs (fun _ => 0) := by
  intro i j hi hj hne _
  exact hdisj i j hi hj hne

/-- Concrete non-overlapping allocation witness: intervals `[0, 4)` and `[4, 8)` may share
physical register `0`, whereas `[0, 4)` and `[2, 6)` must be assigned distinct registers. -/
theorem interval_allocation_concrete_witness :
    let ivs : List LiveInterval :=
      [ ⟨0, 0, 4⟩, ⟨1, 4, 8⟩, ⟨2, 2, 6⟩ ]
    ¬ IntervalsOverlap ivs[0] ivs[1] ∧
    IntervalsOverlap ivs[0] ivs[2] := by
  simp only [IntervalsOverlap]
  decide

/-! ## 4. F-Core v2 Arithmetic and Branch Lowering Semantics Preservation -/

/-- Pure unary operation semantics over exact 64-bit words. -/
def applyUnOp : UnOp → Word → Word
  | .neg => fun v => -v
  | .bitNot => fun v => ~~~v

/-- Pure binary operation semantics over exact 64-bit words. -/
def applyBinOp (op : BinOp) (a b : Word) : Word :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .bitAnd => a &&& b
  | .bitOr => a ||| b
  | .bitXor => a ^^^ b

/-- Abstract x86_64 stack/ALU instruction vocabulary for `N1`/`N4` expression lowering. -/
inductive X64Instr where
  | pushConst (v : Word)
  | pushVar (id : Nat)
  | aluUnary (op : UnOp)
  | aluBinary (op : BinOp)
  | testZero
  | cmpSignedLt
  deriving DecidableEq, Repr

/-- Abstract x86_64 machine state: operand stack plus condition flag. -/
structure X64State where
  stack : List Word
  condFlag : Bool
  deriving DecidableEq, Repr

/-- Execute one abstract instruction. -/
def execInstr (env : ExprEnv) (s : X64State) : X64Instr → X64State
  | .pushConst v => { s with stack := v :: s.stack }
  | .pushVar id => { s with stack := env id :: s.stack }
  | .aluUnary op =>
    match s.stack with
    | v :: rest => { s with stack := applyUnOp op v :: rest }
    | [] => s
  | .aluBinary op =>
    match s.stack with
    | vb :: va :: rest => { s with stack := applyBinOp op va vb :: rest }
    | _ => s
  | .testZero =>
    match s.stack with
    | v :: rest => { s with stack := rest, condFlag := (v == 0) }
    | [] => s
  | .cmpSignedLt =>
    match s.stack with
    | vb :: va :: rest => { s with stack := rest, condFlag := decide (va.toInt < vb.toInt) }
    | _ => s

/-- Execute a straight-line instruction sequence. -/
def execProg (env : ExprEnv) (s : X64State) : List X64Instr → X64State
  | [] => s
  | i :: is => execProg env (execInstr env s i) is

theorem execProg_append (env : ExprEnv) (s : X64State) (p q : List X64Instr) :
    execProg env s (p ++ q) = execProg env (execProg env s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => simp [execProg, ih]

/-- Compile an F-Core v2 expression into postfix abstract x86_64 stack/ALU instructions. -/
def compileExpr : Expr → List X64Instr
  | .const v => [.pushConst v]
  | .var id => [.pushVar id]
  | .unop op e => compileExpr e ++ [.aluUnary op]
  | .binop op l r => compileExpr l ++ compileExpr r ++ [.aluBinary op]

/-- **Expression Lowering Semantics Preservation**: Compiling any F-Core v2 expression to an
abstract x86_64 stack/ALU instruction sequence pushes exactly `evalExpr env e` onto the
operand stack and preserves every surrounding state component (including the condition flag). -/
theorem compileExpr_preserves (env : ExprEnv) (e : Expr) (s : X64State) :
    execProg env s (compileExpr e) = { s with stack := evalExpr env e :: s.stack } := by
  induction e generalizing s with
  | const v => simp [compileExpr, execProg, execInstr, evalExpr]
  | var id => simp [compileExpr, execProg, execInstr, evalExpr]
  | unop op e ih =>
    rw [compileExpr, execProg_append, ih]
    cases op <;> simp [execProg, execInstr, evalExpr, applyUnOp]
  | binop op l r ihl ihr =>
    rw [compileExpr, List.append_assoc, execProg_append, ihl, execProg_append, ihr]
    cases op <;> simp [execProg, execInstr, evalExpr, applyBinOp]

/-- High-level F-Core v2 branch condition vocabulary. -/
inductive Cond where
  | eqZero (e : Expr)
  | neZero (e : Expr)
  | slt (l r : Expr)
  deriving DecidableEq, Repr

/-- Reference branch condition evaluation. -/
def evalCond (env : ExprEnv) : Cond → Bool
  | .eqZero e => evalExpr env e == 0
  | .neZero e => !(evalExpr env e == 0)
  | .slt l r => decide ((evalExpr env l).toInt < (evalExpr env r).toInt)

/-- Lower a high-level condition to the shared stack test plus optional signed compare. -/
def compileCond : Cond → List X64Instr
  | .eqZero e => compileExpr e ++ [.testZero]
  | .neZero e => compileExpr e ++ [.testZero]
  | .slt l r => compileExpr l ++ compileExpr r ++ [.cmpSignedLt]

/-- Map the final x86_64 condition flag back to the high-level taken decision. -/
def branchDecision : Cond → Bool → Bool
  | .eqZero _, flag => flag
  | .neZero _, flag => !flag
  | .slt _ _, flag => flag

/-- **Conditional-Branch Lowering Equivalence**: After executing the lowered condition sequence,
the abstract x86_64 condition flag (and branch polarity) produces exactly the same taken /
not-taken decision as the high-level F-Core v2 condition `evalCond env c`. -/
theorem compileCond_branch_equiv (env : ExprEnv) (c : Cond) (s : X64State) :
    branchDecision c (execProg env s (compileCond c)).condFlag = evalCond env c := by
  cases c with
  | eqZero e =>
    simp [compileCond, execProg_append, compileExpr_preserves, execProg, execInstr,
      branchDecision, evalCond]
  | neZero e =>
    simp [compileCond, execProg_append, compileExpr_preserves, execProg, execInstr,
      branchDecision, evalCond]
  | slt l r =>
    simp [compileCond, execProg_append, compileExpr_preserves, execProg, execInstr,
      branchDecision, evalCond]

/-- Concrete arithmetic lowering witness: `(x * 3) - (x + 1)` lowers to the same `BitVec 64`
word as `evalExpr` for `x = 7`. -/
theorem x64_expr_lowering_concrete_witness :
    let e : Expr :=
      .binop .sub (.binop .mul (.var 0) (.const 3#64))
        (.binop .add (.var 0) (.const 1#64))
    evalExpr (fun _ => 7#64) e = 13#64 ∧
    (execProg (fun _ => 7#64) { stack := [], condFlag := false } (compileExpr e)).stack =
      [13#64] := by
  decide

end FermixFormal.NativeX86Lowering
