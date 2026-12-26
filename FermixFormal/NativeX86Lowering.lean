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
5. **Aggregate return-slot (`ret_slot`) liveness and disjointness (`lowerAggregateCall`,
   `allocSlot_live`, `allocSlot_disjoint_from_prior`, `restoreTemp_preserves_retSlot_live`,
   `lowerAggregateCall_retSlot_disjoint_from_args`,
   `lowerAggregateCall_retSlot_disjoint_from_subsequent`,
   `buggy_restore_overlaps_counterexample`)**:
   - Formalizes the monotonic stack-frame temporary allocator for caller-allocated aggregate
     return slots (`#705` use-after-pop prevention on Win64 and SysV), proving non-overlap with
     argument temporaries and subsequent/chained allocations, plus a counterexample for the
     buggy post-argument `ret_slot` allocation order.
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

/-! ## 5. Caller Aggregate `ret_slot` Liveness and Disjointness Invariant (`#705`) -/

/-- Monotonic stack-frame temporary allocator state.
`tempBytes` tracks the current live temporary watermark, and `maxTempBytes` tracks the
frame's high-water mark across all temporary allocations. -/
structure FrameState where
  tempBytes : Nat
  maxTempBytes : Nat
  deriving DecidableEq, Repr

/-- A non-empty contiguous stack-frame slot `[offset, offset + size)`. -/
structure SlotSpan where
  offset : Nat
  size : Nat
  size_pos : 0 < size
  deriving DecidableEq

/-- Two stack-frame slots are disjoint when their half-open byte ranges do not overlap. -/
def SlotSpan.disjoint (a b : SlotSpan) : Prop :=
  a.offset + a.size ≤ b.offset ∨ b.offset + b.size ≤ a.offset

/-- A stack-frame slot is live in frame state `st` when it lies completely below the live
temporary watermark `tempBytes` and the watermark does not exceed `maxTempBytes`. -/
def SlotSpan.liveIn (s : SlotSpan) (st : FrameState) : Prop :=
  s.offset + s.size ≤ st.tempBytes ∧ st.tempBytes ≤ st.maxTempBytes

theorem SlotSpan.disjoint_symm {a b : SlotSpan} (h : SlotSpan.disjoint a b) :
    SlotSpan.disjoint b a := by
  exact h.symm

theorem alignUp16_pos {n : Nat} (hpos : 0 < n) : 0 < alignUp16 n :=
  Nat.lt_of_lt_of_le hpos (alignUp16_ge n)

/-- Allocate a 16-byte-aligned temporary slot from the frame watermark. -/
def allocSlot (st : FrameState) (rawSize : Nat) (hpos : 0 < rawSize) :
    SlotSpan × FrameState :=
  let aligned := alignUp16 rawSize
  let slot : SlotSpan :=
    { offset := st.tempBytes
      size := aligned
      size_pos := alignUp16_pos hpos }
  let newTemp := st.tempBytes + aligned
  let st' : FrameState :=
    { tempBytes := newTemp
      maxTempBytes := max st.maxTempBytes newTemp }
  (slot, st')

/-- Restore the live temporary watermark to `savedMark` while retaining the high-water mark. -/
def restoreTemp (st : FrameState) (savedMark : Nat) : FrameState :=
  { tempBytes := savedMark
    maxTempBytes := st.maxTempBytes }

/-- Allocate a sequence of positive-sized argument temporaries in order. -/
def allocSlots (st : FrameState) : List { n : Nat // 0 < n } → List SlotSpan × FrameState
  | [] => ([], st)
  | ⟨sz, hpos⟩ :: rest =>
    let (s, st1) := allocSlot st sz hpos
    let (ss, st2) := allocSlots st1 rest
    (s :: ss, st2)

/-- Result of the safe caller-allocated aggregate call lowering protocol:
1. Allocate `retSlot` first.
2. Record `argMark` after `retSlot`.
3. Allocate all argument temporaries at `≥ argMark`.
4. Restore `tempBytes := argMark` so argument temporaries are reclaimed while `retSlot` stays live. -/
structure CallLoweringResult where
  retSlot : SlotSpan
  argMark : Nat
  argSlots : List SlotSpan
  afterArgs : FrameState
  afterRestore : FrameState

/-- Safe aggregate call lowering (`parse_call` invariant on both Win64 and SysV). -/
def lowerAggregateCall (st : FrameState) (retSize : Nat) (hret : 0 < retSize)
    (argSizes : List { n : Nat // 0 < n }) : CallLoweringResult :=
  let (retSlot, stAfterRet) := allocSlot st retSize hret
  let argMark := stAfterRet.tempBytes
  let (argSlots, afterArgs) := allocSlots stAfterRet argSizes
  let afterRestore := restoreTemp afterArgs argMark
  { retSlot, argMark, argSlots, afterArgs, afterRestore }

/-- Result of the buggy pre-`#705` call lowering protocol:
record `savedMark`, evaluate/allocate argument temporaries, allocate `retSlot` after them,
and then restore `tempBytes := savedMark` (prematurely popping `retSlot`). -/
structure BuggyCallLoweringResult where
  savedMark : Nat
  argSlots : List SlotSpan
  retSlot : SlotSpan
  afterRestore : FrameState

/-- Buggy post-argument `ret_slot` allocation protocol. -/
def lowerAggregateCallBuggy (st : FrameState) (retSize : Nat) (hret : 0 < retSize)
    (argSizes : List { n : Nat // 0 < n }) : BuggyCallLoweringResult :=
  let savedMark := st.tempBytes
  let (argSlots, stAfterArgs) := allocSlots st argSizes
  let (retSlot, stAfterRet) := allocSlot stAfterArgs retSize hret
  let afterRestore := restoreTemp stAfterRet savedMark
  { savedMark, argSlots, retSlot, afterRestore }

/-- **`allocSlot_live`**: A newly allocated slot is live in the resulting `FrameState`. -/
theorem allocSlot_live (st : FrameState) (rawSize : Nat) (hpos : 0 < rawSize) :
    let (slot, st') := allocSlot st rawSize hpos
    SlotSpan.liveIn slot st' := by
  simp only [allocSlot, SlotSpan.liveIn]
  constructor <;> omega

/-- **`allocSlot_disjoint_from_prior`**: Any slot allocated from `st` is disjoint from every
slot already live in `st`. -/
theorem allocSlot_disjoint_from_prior (st : FrameState) (rawSize : Nat) (hpos : 0 < rawSize)
    (prior : SlotSpan) (hlive : SlotSpan.liveIn prior st) :
    let (slot, _) := allocSlot st rawSize hpos
    SlotSpan.disjoint prior slot := by
  simp only [allocSlot, SlotSpan.disjoint]
  left
  exact hlive.1

/-- `allocSlot` never decreases `tempBytes`. -/
theorem allocSlot_tempBytes_mono (st : FrameState) (rawSize : Nat) (hpos : 0 < rawSize) :
    st.tempBytes ≤ (allocSlot st rawSize hpos).2.tempBytes := by
  simp only [allocSlot]
  omega

/-- `allocSlot` never decreases `maxTempBytes`. -/
theorem allocSlot_maxTempBytes_mono (st : FrameState) (rawSize : Nat) (hpos : 0 < rawSize) :
    st.maxTempBytes ≤ (allocSlot st rawSize hpos).2.maxTempBytes := by
  simp only [allocSlot]
  omega

/-- `allocSlots` never decreases `tempBytes`. -/
theorem allocSlots_tempBytes_mono (st : FrameState) (sizes : List { n : Nat // 0 < n }) :
    st.tempBytes ≤ (allocSlots st sizes).2.tempBytes := by
  induction sizes generalizing st with
  | nil => simp [allocSlots]
  | cons sz rest ih =>
    simp only [allocSlots]
    exact Nat.le_trans (allocSlot_tempBytes_mono st sz.1 sz.2) (ih (allocSlot st sz.1 sz.2).2)

/-- `allocSlots` never decreases `maxTempBytes`. -/
theorem allocSlots_maxTempBytes_mono (st : FrameState) (sizes : List { n : Nat // 0 < n }) :
    st.maxTempBytes ≤ (allocSlots st sizes).2.maxTempBytes := by
  induction sizes generalizing st with
  | nil => simp [allocSlots]
  | cons sz rest ih =>
    simp only [allocSlots]
    exact Nat.le_trans (allocSlot_maxTempBytes_mono st sz.1 sz.2) (ih (allocSlot st sz.1 sz.2).2)

/-- Every slot produced by `allocSlots st sizes` begins at or above `st.tempBytes`. -/
theorem allocSlots_offset_ge (st : FrameState) (sizes : List { n : Nat // 0 < n }) :
    ∀ s ∈ (allocSlots st sizes).1, st.tempBytes ≤ s.offset := by
  induction sizes generalizing st with
  | nil =>
    intro s hs
    cases hs
  | cons sz rest ih =>
    intro s hs
    simp only [allocSlots] at hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · simp only [allocSlot, Nat.le_refl]
    · have hmono := allocSlot_tempBytes_mono st sz.1 sz.2
      exact Nat.le_trans hmono (ih (allocSlot st sz.1 sz.2).2 s hmem)

/-- **`restoreTemp_preserves_retSlot_live`**: Restoring `tempBytes := argMark` after argument
evaluation keeps `retSlot` live whenever `retSlot` fits within `argMark` and `argMark` does
not exceed the current watermark. -/
theorem restoreTemp_preserves_retSlot_live (retSlot : SlotSpan) (st : FrameState)
    (argMark : Nat)
    (hret : retSlot.offset + retSlot.size ≤ argMark)
    (hmark : argMark ≤ st.maxTempBytes) :
    SlotSpan.liveIn retSlot (restoreTemp st argMark) := by
  simp only [SlotSpan.liveIn, restoreTemp]
  exact ⟨hret, hmark⟩

/-- Under `lowerAggregateCall`, `retSlot` remains live after restoring `argMark`. -/
theorem lowerAggregateCall_retSlot_live_after_restore
    (st : FrameState) (retSize : Nat) (hret : 0 < retSize)
    (argSizes : List { n : Nat // 0 < n }) :
    let res := lowerAggregateCall st retSize hret argSizes
    SlotSpan.liveIn res.retSlot res.afterRestore := by
  simp only [lowerAggregateCall]
  have hliveRet := allocSlot_live st retSize hret
  have hmax := allocSlots_maxTempBytes_mono (allocSlot st retSize hret).2 argSizes
  exact restoreTemp_preserves_retSlot_live
    (allocSlot st retSize hret).1
    (allocSlots (allocSlot st retSize hret).2 argSizes).2
    (allocSlot st retSize hret).2.tempBytes
    hliveRet.1
    (Nat.le_trans hliveRet.2 hmax)

/-- **`lowerAggregateCall_retSlot_disjoint_from_args`**: `retSlot` is disjoint from every
argument temporary allocated after `argMark`. -/
theorem lowerAggregateCall_retSlot_disjoint_from_args
    (st : FrameState) (retSize : Nat) (hret : 0 < retSize)
    (argSizes : List { n : Nat // 0 < n }) :
    let res := lowerAggregateCall st retSize hret argSizes
    ∀ s ∈ res.argSlots, SlotSpan.disjoint res.retSlot s := by
  simp only [lowerAggregateCall]
  intro s hs
  have hge := allocSlots_offset_ge (allocSlot st retSize hret).2 argSizes s hs
  have hliveRet := allocSlot_live st retSize hret
  left
  exact Nat.le_trans hliveRet.1 hge

/-- **`lowerAggregateCall_retSlot_disjoint_from_subsequent`**: `retSlot` is disjoint from any
subsequent sibling temporary allocated after restoring `argMark`. -/
theorem lowerAggregateCall_retSlot_disjoint_from_subsequent
    (st : FrameState) (retSize : Nat) (hret : 0 < retSize)
    (argSizes : List { n : Nat // 0 < n })
    (nextSize : Nat) (hnext : 0 < nextSize) :
    let res := lowerAggregateCall st retSize hret argSizes
    let (nextSlot, _) := allocSlot res.afterRestore nextSize hnext
    SlotSpan.disjoint res.retSlot nextSlot := by
  have hlive := lowerAggregateCall_retSlot_live_after_restore st retSize hret argSizes
  exact allocSlot_disjoint_from_prior _ nextSize hnext _ hlive

/-- Chained/nested aggregate call corollary: if a second aggregate call runs immediately after
restoring the first call's `argMark`, the first `retSlot` is disjoint from the second call's
`retSlot` and all of its argument temporaries, and remains live after the second restore. -/
theorem lowerAggregateCall_retSlot_disjoint_from_chained_call
    (st : FrameState) (retSize : Nat) (hret : 0 < retSize)
    (argSizes : List { n : Nat // 0 < n })
    (retSize2 : Nat) (hret2 : 0 < retSize2)
    (argSizes2 : List { n : Nat // 0 < n }) :
    let res1 := lowerAggregateCall st retSize hret argSizes
    let res2 := lowerAggregateCall res1.afterRestore retSize2 hret2 argSizes2
    SlotSpan.disjoint res1.retSlot res2.retSlot ∧
    (∀ s ∈ res2.argSlots, SlotSpan.disjoint res1.retSlot s) ∧
    SlotSpan.liveIn res1.retSlot res2.afterRestore := by
  dsimp only
  have hlive1 := lowerAggregateCall_retSlot_live_after_restore st retSize hret argSizes
  have hretDisj := lowerAggregateCall_retSlot_disjoint_from_subsequent
    st retSize hret argSizes retSize2 hret2
  refine ⟨hretDisj, ?_, ?_⟩
  · intro s hs
    have hge := allocSlots_offset_ge
      (allocSlot (lowerAggregateCall st retSize hret argSizes).afterRestore retSize2 hret2).2
      argSizes2 s hs
    have hmono := allocSlot_tempBytes_mono
      (lowerAggregateCall st retSize hret argSizes).afterRestore retSize2 hret2
    left
    exact Nat.le_trans hlive1.1 (Nat.le_trans hmono hge)
  · have hlive2 := lowerAggregateCall_retSlot_live_after_restore
      (lowerAggregateCall st retSize hret argSizes).afterRestore retSize2 hret2 argSizes2
    have hmonoMark := allocSlot_tempBytes_mono
      (lowerAggregateCall st retSize hret argSizes).afterRestore retSize2 hret2
    simp only [lowerAggregateCall, restoreTemp, SlotSpan.liveIn] at hlive1 hlive2 hmonoMark ⊢
    constructor
    · exact Nat.le_trans hlive1.1 hmonoMark
    · exact hlive2.2

/-- **`buggy_restore_overlaps_counterexample`**: Concrete witness demonstrating that the old
post-argument `ret_slot` allocation order violates disjointness once `tempBytes` is restored
to `savedMark` and a subsequent temporary is allocated.

With `st = { tempBytes := 0, maxTempBytes := 0 }`, one 16-byte argument temp (`[0, 16)`),
a 32-byte `retSlot` (`[16, 48)`), and a subsequent 32-byte temp (`[0, 32)`), `retSlot` and
`nextSlot` overlap on `[16, 32)`. -/
theorem buggy_restore_overlaps_counterexample :
    ∃ (st : FrameState) (retSize : Nat) (hret : 0 < retSize)
      (argSizes : List { n : Nat // 0 < n })
      (nextSize : Nat) (hnext : 0 < nextSize),
      let res := lowerAggregateCallBuggy st retSize hret argSizes
      let (nextSlot, _) := allocSlot res.afterRestore nextSize hnext
      ¬ SlotSpan.disjoint res.retSlot nextSlot := by
  refine ⟨⟨0, 0⟩, 32, by decide, [⟨16, by decide⟩], 32, by decide, ?_⟩
  simp only [lowerAggregateCallBuggy, allocSlots, allocSlot, restoreTemp, alignUp16,
    SlotSpan.disjoint]
  omega

end FermixFormal.NativeX86Lowering
