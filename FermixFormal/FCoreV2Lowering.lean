import FermixFormal.FCoreV2
import FermixFormal.SimdVec

/-!
# `FermixFormal.FCoreV2Lowering` — F-Core v2 Lowering & `@cpu_has` / `SimdVec` Soundness (`fermix#167`)

Pure-kernel Lean 4 formalization of Wave H2 Phase 2.2:

1. **F-Core v2 Explicit `Expr` / `Load` / `Store` → C23 / N1 Machine Lowering Soundness**:
   - Models multi-step lowering of `FCoreV2.Expr`, `FCoreV2.LoadOp`, and `FCoreV2.StoreOp`
     statements into typed target machine instructions (`TargetInstr`).
   - Proves exact step-by-step preservation (`lowerExpr_sound`, `lowerV2Stmt_sound`),
     store-then-load round-trip (`lower_store_load_roundtrip`), and non-aliasing
     `Store` / `Load` preservation (`lower_non_aliasing_store_load_preserves`).
2. **`Simd[T, N]` Pow2-Chunk + Scalar-Tail Multi-Step Lowering Equivalence**:
   - Models explicit sequential multi-step execution of `n / k` full power-of-two vector chunks
     followed by `n % k` scalar tail lanes over `SimdVec w n`.
   - Proves bit-for-bit equivalence against reference lane-wise `BitVec w` semantics
     (`simd_multistep_chunk_tail_equiv`) with zero floating-point associativity axioms.
3. **Guarded `vector_size` (`__SSE2__` / `__AVX__`) vs Scalar Fallback Equivalence**:
   - Models C23 target feature guards (`C23TargetFeatures`) dispatching between 256-bit AVX
     (`k = 8`), 128-bit SSE2 (`k = 4`), and scalar fallback (`k = 1`).
   - Proves target-legal tier selection (`selectVectorTier_legal`) and bit-for-bit identical
     observable `SimdVec w n` output across all target configurations
     (`guarded_vector_size_equiv_scalar`, `guarded_vector_size_target_independent`).
4. **Runtime `@cpu_has(Avx2)` Capability-Discharging Branch Soundness**:
   - Proves that `if @cpu_has(Avx2) { avx2_fast_path } else { scalar_fallback }` preserves
     total capability confinement when the caller lacks `Avx2` (`cap_confined_implies_no_trap`)
     and yields bit-identical semantic equivalence whenever `avx2_fast_path` refines
     `scalar_fallback` (`cpu_has_branch_confinement_and_equiv`, `cpu_has_simd_dispatch_equiv`).
5. **Kernel-Verified Counterexample Witnesses**:
   - `unguarded_avx2_call_violates_confinement_witness`: calling `avx2_fast_path` without
     `@cpu_has(Avx2)` violates capability confinement and traps (`none`) on non-AVX2 CPUs.
   - `unguarded_vector_size_mismatch_witness`: unguarded `vector_size` emission fails target
     legality and dropping tail lanes on non-pow2 `n = 5` diverges from scalar fallback.
-/

namespace FermixFormal.FCoreV2Lowering

open FermixFormal.FCoreV2
open FermixFormal.SimdVec

/-! ## 1. F-Core v2 Explicit `Expr` / `Load` / `Store` → C23 / N1 Lowering -/

/-- Source-level F-Core v2 statement language over explicit `Expr`, `LoadOp`, and `StoreOp`. -/
inductive V2Stmt where
  | nop
  | assign (dst : Nat) (e : Expr)
  | loadBytes (op : LoadOp)
  | storeBytes (op : StoreOp) (payload : List Byte)
  | seq (s1 s2 : V2Stmt)
  deriving DecidableEq, Repr

/-- Source-level F-Core v2 execution state. -/
structure V2State where
  env : ExprEnv
  mem : ByteMem
  lastBytes : List Byte

/-- Update a single scalar variable in `ExprEnv`. -/
def updEnv (env : ExprEnv) (k : Nat) (v : Word) : ExprEnv :=
  fun x => if x = k then v else env x

/-- Big-step operational semantics for `V2Stmt` (returns `none` on illegal BCE elision or
store payload width mismatch). -/
def execV2Stmt (proven : Nat → Bool) (st : V2State) : V2Stmt → Option V2State
  | .nop => some st
  | .assign dst e =>
    some { st with env := updEnv st.env dst (evalExpr st.env e) }
  | .loadBytes op =>
    match execLoad proven st.env st.mem op with
    | some bs => some { st with lastBytes := bs }
    | none => none
  | .storeBytes op payload =>
    match execStore proven st.env st.mem op payload with
    | some m' => some { st with mem := m' }
    | none => none
  | .seq s1 s2 =>
    match execV2Stmt proven st s1 with
    | some st1 => execV2Stmt proven st1 s2
    | none => none

/-- Typed C23 / N1 target machine instructions for lowered `Expr` / `Load` / `Store`. -/
inductive TargetInstr where
  | nop
  | pushConst (v : Word)
  | pushVar (id : Nat)
  | applyUnOp (op : UnOp)
  | applyBinOp (op : BinOp)
  | popReg (dst : Nat)
  | memLoad (base width : Nat) (proofId : Option Nat) (flags : MemFlags)
  | memStore (base width : Nat) (proofId : Option Nat) (flags : MemFlags) (payload : List Byte)
  deriving DecidableEq, Repr

/-- C23 / N1 target machine state carrying registers, byte memory, last loaded bytes, and an
explicit expression-evaluation operand stack. -/
structure TargetState where
  regs : ExprEnv
  mem : ByteMem
  lastBytes : List Byte
  evalStack : List Word

/-- Apply a pure unary operator to a 64-bit word. -/
def evalUnOp : UnOp → Word → Word
  | .neg, v => -v
  | .bitNot, v => ~~~v

/-- Apply a pure binary operator to two 64-bit words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .add, l, r => l + r
  | .sub, l, r => l - r
  | .mul, l, r => l * r
  | .bitAnd, l, r => l &&& r
  | .bitOr, l, r => l ||| r
  | .bitXor, l, r => l ^^^ r

/-- Single-step operational semantics for a lowered C23 / N1 `TargetInstr`. -/
def stepTarget (proven : Nat → Bool) (ts : TargetState) : TargetInstr → Option TargetState
  | .nop => some ts
  | .pushConst v => some { ts with evalStack := v :: ts.evalStack }
  | .pushVar id => some { ts with evalStack := ts.regs id :: ts.evalStack }
  | .applyUnOp op =>
    match ts.evalStack with
    | v :: rest => some { ts with evalStack := evalUnOp op v :: rest }
    | [] => none
  | .applyBinOp op =>
    match ts.evalStack with
    | r :: l :: rest => some { ts with evalStack := evalBinOp op l r :: rest }
    | _ => none
  | .popReg dst =>
    match ts.evalStack with
    | v :: rest => some { ts with regs := updEnv ts.regs dst v, evalStack := rest }
    | [] => none
  | .memLoad base width proofId flags =>
    match ts.evalStack with
    | off :: rest =>
      if memProofLegal proven proofId flags then
        let bs := readBytes ts.mem (base + off.toNat) width
        some { ts with lastBytes := bs, evalStack := rest }
      else
        none
    | [] => none
  | .memStore base width proofId flags payload =>
    match ts.evalStack with
    | off :: rest =>
      if memProofLegal proven proofId flags && payload.length == width then
        let m' := writeBytes ts.mem (base + off.toNat) payload
        some { ts with mem := m', evalStack := rest }
      else
        none
    | [] => none

/-- Sequential execution of a lowered C23 / N1 instruction list. -/
def evalTargetProg (proven : Nat → Bool) (ts : TargetState) : List TargetInstr → Option TargetState
  | [] => some ts
  | i :: rest =>
    match stepTarget proven ts i with
    | some ts1 => evalTargetProg proven ts1 rest
    | none => none

theorem evalTargetProg_append (proven : Nat → Bool) (ts : TargetState)
    (p1 p2 : List TargetInstr) :
    evalTargetProg proven ts (p1 ++ p2) =
      match evalTargetProg proven ts p1 with
      | some ts1 => evalTargetProg proven ts1 p2
      | none => none := by
  induction p1 generalizing ts with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, evalTargetProg]
    cases stepTarget proven ts i with
    | none => rfl
    | some ts1 => exact ih ts1

/-- Multi-step lowering of a pure `FCoreV2.Expr` into typed target instructions. -/
def lowerExpr : Expr → List TargetInstr
  | .const v => [.pushConst v]
  | .var id => [.pushVar id]
  | .unop op e => lowerExpr e ++ [.applyUnOp op]
  | .binop op l r => lowerExpr l ++ lowerExpr r ++ [.applyBinOp op]

/-- Multi-step lowering of an F-Core v2 `V2Stmt` into C23 / N1 target instructions. -/
def lowerV2Stmt : V2Stmt → List TargetInstr
  | .nop => []
  | .assign dst e => lowerExpr e ++ [.popReg dst]
  | .loadBytes op => lowerExpr op.offset ++ [.memLoad op.base op.width op.proofId op.flags]
  | .storeBytes op payload =>
    lowerExpr op.offset ++ [.memStore op.base op.width op.proofId op.flags payload]
  | .seq s1 s2 => lowerV2Stmt s1 ++ lowerV2Stmt s2

/-- Lift a source `V2State` into a `TargetState` with an arbitrary preserved operand stack `stk`. -/
def liftState (st : V2State) (stk : List Word) : TargetState :=
  { regs := st.env, mem := st.mem, lastBytes := st.lastBytes, evalStack := stk }

/-- **Pure Expression Lowering Soundness**: Lowering any `FCoreV2.Expr` evaluates to the exact
64-bit word `evalExpr ts.regs e` on top of `ts.evalStack` without mutating registers, memory, or
`lastBytes`. -/
theorem lowerExpr_sound (proven : Nat → Bool) (ts : TargetState) (e : Expr) :
    evalTargetProg proven ts (lowerExpr e) =
      some { ts with evalStack := evalExpr ts.regs e :: ts.evalStack } := by
  induction e generalizing ts with
  | const v =>
    rfl
  | var id =>
    rfl
  | unop op e ih =>
    simp only [lowerExpr, evalTargetProg_append, ih, evalTargetProg, stepTarget]
    cases op <;> rfl
  | binop op l r ihl ihr =>
    simp only [lowerExpr, evalTargetProg_append, ihl, ihr, evalTargetProg, stepTarget]
    cases op <;> rfl

/-- **F-Core v2 Statement Lowering Soundness**: Executing `lowerV2Stmt s` on `liftState st stk`
produces the exact lifted outcome of `execV2Stmt proven st s` (preserving `none` on illegal proof
elision or width mismatch, and exact `env`, `mem`, `lastBytes`, and restored stack `stk` on
success). -/
theorem lowerV2Stmt_sound (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt) :
    evalTargetProg proven (liftState st stk) (lowerV2Stmt s) =
      (execV2Stmt proven st s).map (fun st' => liftState st' stk) := by
  induction s generalizing st stk with
  | nop =>
    rfl
  | assign dst e =>
    simp only [lowerV2Stmt, evalTargetProg_append, lowerExpr_sound, evalTargetProg, stepTarget,
      execV2Stmt, Option.map, liftState]
  | loadBytes op =>
    simp only [lowerV2Stmt, evalTargetProg_append, lowerExpr_sound, evalTargetProg, stepTarget,
      execV2Stmt, execLoad, loadAddr, liftState]
    cases h : memProofLegal proven op.proofId op.flags <;> rfl
  | storeBytes op payload =>
    simp only [lowerV2Stmt, evalTargetProg_append, lowerExpr_sound, evalTargetProg, stepTarget,
      execV2Stmt, execStore, storeAddr, liftState]
    cases h : (memProofLegal proven op.proofId op.flags && (payload.length == op.width)) <;> rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [lowerV2Stmt, evalTargetProg_append, ih1, execV2Stmt]
    cases h1 : execV2Stmt proven st s1 with
    | none => rfl
    | some st1 => exact ih2 st1 stk

/-- **Lowered Store-Load Round-Trip**: Lowering a legal `storeBytes` followed by a legal
`loadBytes` at the same effective address and width yields `lastBytes = payload`. -/
theorem lower_store_load_roundtrip (proven : Nat → Bool) (st : V2State) (stk : List Word)
    (stOp : StoreOp) (ldOp : LoadOp) (payload : List Byte)
    (hstProof : memProofLegal proven stOp.proofId stOp.flags = true)
    (hlen : payload.length = stOp.width)
    (hldProof : memProofLegal proven ldOp.proofId ldOp.flags = true)
    (haddr : loadAddr st.env ldOp = storeAddr st.env stOp)
    (hwidth : ldOp.width = stOp.width) :
    ∃ ts',
      evalTargetProg proven (liftState st stk)
        (lowerV2Stmt (.seq (.storeBytes stOp payload) (.loadBytes ldOp))) = some ts' ∧
      ts'.lastBytes = payload ∧
      ts'.evalStack = stk := by
  have hdisjZero : ByteIntervalsDisjoint 0 0 (storeAddr st.env stOp) stOp.width := by
    left; exact Nat.zero_le _
  let dummyLd : LoadOp := ⟨0, .const 0#64, 0, none, { checked := true }⟩
  have hdummyAddr : loadAddr st.env dummyLd = 0 := by simp [dummyLd, loadAddr, evalExpr]
  have hdummyDisj : ByteIntervalsDisjoint (loadAddr st.env dummyLd) dummyLd.width
      (storeAddr st.env stOp) stOp.width := by
    rw [hdummyAddr]; exact hdisjZero
  obtain ⟨m', hstEq, hldEq, _⟩ := fcore_v2_load_store_sound proven st.env st.mem stOp ldOp dummyLd
    payload hstProof hlen hldProof haddr hwidth hdummyDisj
  refine ⟨liftState { st with mem := m', lastBytes := payload } stk, ?_, rfl, rfl⟩
  rw [lowerV2Stmt_sound]
  simp [execV2Stmt, hstEq, hldEq]

/-- **Lowered Non-Aliasing `Store` / `Load` Preservation**: Lowering a legal `storeBytes`
followed by a `loadBytes` whose byte interval is disjoint from the stored interval produces the
exact same loaded bytes as executing the lowered `loadBytes` before the store. -/
theorem lower_non_aliasing_store_load_preserves (proven : Nat → Bool) (st : V2State)
    (stk : List Word) (stOp : StoreOp) (ldOther : LoadOp) (payload : List Byte)
    (hstProof : memProofLegal proven stOp.proofId stOp.flags = true)
    (hlen : payload.length = stOp.width)
    (hldOtherProof : memProofLegal proven ldOther.proofId ldOther.flags = true)
    (hdisj : ByteIntervalsDisjoint (loadAddr st.env ldOther) ldOther.width
      (storeAddr st.env stOp) stOp.width) :
    ∃ tsAfter tsBefore,
      evalTargetProg proven (liftState st stk)
        (lowerV2Stmt (.seq (.storeBytes stOp payload) (.loadBytes ldOther))) = some tsAfter ∧
      evalTargetProg proven (liftState st stk)
        (lowerV2Stmt (.loadBytes ldOther)) = some tsBefore ∧
      tsAfter.lastBytes = tsBefore.lastBytes := by
  let sameLd : LoadOp := ⟨stOp.base, stOp.offset, stOp.width, stOp.proofId, stOp.flags⟩
  have hsameAddr : loadAddr st.env sameLd = storeAddr st.env stOp := rfl
  obtain ⟨m', hstEq, _, hotherEq⟩ := fcore_v2_load_store_sound proven st.env st.mem stOp sameLd
    ldOther payload hstProof hlen hstProof hsameAddr rfl hdisj
  have hbefore : execLoad proven st.env st.mem ldOther =
      some (readBytes st.mem (loadAddr st.env ldOther) ldOther.width) := by
    simp [execLoad, hldOtherProof]
  have hafter : execLoad proven st.env m' ldOther =
      some (readBytes st.mem (loadAddr st.env ldOther) ldOther.width) := by
    rw [hotherEq, hbefore]
  refine ⟨liftState { st with mem := m', lastBytes := readBytes st.mem (loadAddr st.env ldOther) ldOther.width } stk,
    liftState { st with lastBytes := readBytes st.mem (loadAddr st.env ldOther) ldOther.width } stk,
    ?_, ?_, rfl⟩
  · rw [lowerV2Stmt_sound]
    simp [execV2Stmt, hstEq, hafter]
  · rw [lowerV2Stmt_sound]
    simp [execV2Stmt, hbefore]

/-! ## 2. `Simd[T, N]` Pow2-Chunk + Scalar-Tail Multi-Step Lowering Equivalence -/

/-- A single lowered SIMD execution step: either one full `k`-lane vector chunk `q` or one
scalar tail lane `t`. -/
inductive SimdStep (n k : Nat) where
  | execChunk (q : Fin (n / k))
  | execTail (t : Fin (n % k))
  deriving DecidableEq, Repr

/-- Apply a single `SimdStep` for binary lane operation `f` into accumulator vector `acc`. -/
def applySimdStep {w n k : Nat} (hk : 0 < k) (f : BitVec w → BitVec w → BitVec w)
    (a b acc : SimdVec w n) : SimdStep n k → SimdVec w n
  | .execChunk q =>
    fun i =>
      match splitLane n k hk i with
      | .chunk q' _ => if q' = q then f (a i) (b i) else acc i
      | .tail _ => acc i
  | .execTail t =>
    fun i =>
      match splitLane n k hk i with
      | .chunk _ _ => acc i
      | .tail t' => if t' = t then f (a i) (b i) else acc i

/-- Execute a sequence of `SimdStep`s left-to-right starting from initial accumulator `acc`. -/
def runSimdSteps {w n k : Nat} (hk : 0 < k) (f : BitVec w → BitVec w → BitVec w)
    (a b acc : SimdVec w n) (steps : List (SimdStep n k)) : SimdVec w n :=
  steps.foldl (applySimdStep hk f a b) acc

/-- Canonical lowered multi-step schedule: all `n / k` full chunks in order, followed by all
`n % k` scalar tail lanes in order. -/
def chunkTailSchedule (n k : Nat) : List (SimdStep n k) :=
  (List.finRange (n / k)).map SimdStep.execChunk ++
  (List.finRange (n % k)).map SimdStep.execTail

private theorem runSimdSteps_chunk_preserves_written {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w → BitVec w) (a b acc : SimdVec w n)
    (steps : List (SimdStep n k)) (i : Fin n) (hacc : acc i = f (a i) (b i)) :
    runSimdSteps hk f a b acc steps i = f (a i) (b i) := by
  induction steps generalizing acc with
  | nil => exact hacc
  | cons st rest ih =>
    apply ih
    cases st with
    | execChunk q =>
      simp only [applySimdStep]
      cases splitLane n k hk i with
      | chunk q' _ =>
        by_cases hq : q' = q <;> simp [hq, hacc]
      | tail _ => exact hacc
    | execTail t =>
      simp only [applySimdStep]
      cases splitLane n k hk i with
      | chunk _ _ => exact hacc
      | tail t' =>
        by_cases ht : t' = t <;> simp [ht, hacc]

private theorem runSimdSteps_writes_if_mem {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w → BitVec w) (a b acc : SimdVec w n)
    (steps : List (SimdStep n k)) (i : Fin n)
    (hmem : (match splitLane n k hk i with
      | .chunk q _ => SimdStep.execChunk q
      | .tail t => SimdStep.execTail t) ∈ steps) :
    runSimdSteps hk f a b acc steps i = f (a i) (b i) := by
  induction steps generalizing acc with
  | nil => cases hmem
  | cons st rest ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · apply runSimdSteps_chunk_preserves_written hk f a b _ rest i
      cases hsp : splitLane n k hk i with
      | chunk q r =>
        simp [applySimdStep, hsp]
      | tail t =>
        simp [applySimdStep, hsp]
    · exact ih (applySimdStep hk f a b acc st) hrest

/-- **Multi-Step Pow2-Chunk + Scalar-Tail Lowering Equivalence**:
Executing the canonical multi-step schedule `chunkTailSchedule n k` (all `n / k` full chunks
followed by all `n % k` scalar tail lanes) starting from ANY initial accumulator `init` produces
a `SimdVec w n` bit-for-bit identical to both reference lane-wise `mapBinary f a b` and the
single-step `chunk_tail_map_equiv` lowering. -/
theorem simd_multistep_chunk_tail_equiv {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w → BitVec w) (a b init : SimdVec w n) :
    runSimdSteps hk f a b init (chunkTailSchedule n k) = mapBinary f a b ∧
    runSimdSteps hk f a b init (chunkTailSchedule n k) =
      reassembleFromChunkTail hk
        (chunkTailMapBinary f (lowerToChunkTail hk a) (lowerToChunkTail hk b)) := by
  have hmain : runSimdSteps hk f a b init (chunkTailSchedule n k) = mapBinary f a b := by
    funext i
    simp only [mapBinary]
    apply runSimdSteps_writes_if_mem hk f a b init (chunkTailSchedule n k) i
    simp only [chunkTailSchedule, List.mem_append, List.mem_map]
    cases splitLane n k hk i with
    | chunk q _ =>
      left
      exact ⟨q, List.mem_finRange q, rfl⟩
    | tail t =>
      right
      exact ⟨t, List.mem_finRange t, rfl⟩
  exact ⟨hmain, hmain.trans (chunk_tail_map_equiv hk f a b).symm⟩

/-- Concrete kernel-checked multi-step lowering witness for non-pow2 `n = 5` (`k = 4`) and
`n = 9` (`k = 8`). -/
theorem simd_multistep_non_pow2_witness :
    let a5 : SimdVec 32 5 := fun i => BitVec.ofNat 32 (3 * i.val + 1)
    let b5 : SimdVec 32 5 := fun i => BitVec.ofNat 32 (5 * i.val + 2)
    let z5 : SimdVec 32 5 := fun _ => 0#32
    let a9 : SimdVec 32 9 := fun i => BitVec.ofNat 32 (7 * i.val + 4)
    let b9 : SimdVec 32 9 := fun i => BitVec.ofNat 32 (2 * i.val + 9)
    let z9 : SimdVec 32 9 := fun _ => 0#32
    toList (runSimdSteps (k := 4) (by decide) (· + ·) a5 b5 z5 (chunkTailSchedule 5 4)) =
      toList (vecAdd a5 b5) ∧
    toList (runSimdSteps (k := 8) (by decide) (· ^^^ ·) a9 b9 z9 (chunkTailSchedule 9 8)) =
      toList (vecXor a9 b9) := by
  decide

/-! ## 3. Guarded `vector_size` (`__SSE2__` / `__AVX__`) vs Scalar Fallback Equivalence -/

/-- Compile-time C23 target ISA feature macros (`__SSE2__`, `__AVX__`). -/
structure C23TargetFeatures where
  hasSse2 : Bool
  hasAvx : Bool
  deriving DecidableEq, Repr

/-- Hardware vector lowering tier selected under C23 `#if defined(__AVX__)` / `#elif defined(__SSE2__)`
/ `#else` scalar fallback. -/
inductive VectorTier where
  | avx256
  | sse128
  | scalar
  deriving DecidableEq, Repr

/-- Chunk lane count `k` associated with each vector tier (e.g. 8×i32 for AVX-256, 4×i32 for
SSE2-128, 1×scalar fallback). -/
def tierChunkWidth : VectorTier → Nat
  | .avx256 => 8
  | .sse128 => 4
  | .scalar => 1

theorem tierChunkWidth_pos (t : VectorTier) : 0 < tierChunkWidth t := by
  cases t <;> decide

/-- Whether emitting a given `VectorTier` (`vector_size` attribute) is legal on `feat`. -/
def tierLegalForTarget (feat : C23TargetFeatures) : VectorTier → Bool
  | .avx256 => feat.hasAvx
  | .sse128 => feat.hasSse2
  | .scalar => true

/-- Guarded C23 preprocessor tier selection (`#if defined(__AVX__) ... #elif defined(__SSE2__) ... #else`). -/
def selectVectorTier (feat : C23TargetFeatures) : VectorTier :=
  if feat.hasAvx then .avx256
  else if feat.hasSse2 then .sse128
  else .scalar

/-- Guarded `selectVectorTier` ALWAYS chooses a tier that is legal for `feat`. -/
theorem selectVectorTier_legal (feat : C23TargetFeatures) :
    tierLegalForTarget feat (selectVectorTier feat) = true := by
  cases feat with
  | mk sse avx =>
    cases avx <;> cases sse <;> rfl

/-- Evaluate a binary `SimdVec w n` operation using a specific `VectorTier`'s chunk+tail path. -/
def evalTierSimdBinary {w n : Nat} (tier : VectorTier) (f : BitVec w → BitVec w → BitVec w)
    (a b : SimdVec w n) : SimdVec w n :=
  let hk := tierChunkWidth_pos tier
  reassembleFromChunkTail hk
    (chunkTailMapBinary f (lowerToChunkTail hk a) (lowerToChunkTail hk b))

/-- Guarded C23 `vector_size` vs scalar fallback evaluation under target features `feat`. -/
def evalGuardedSimdBinary {w n : Nat} (feat : C23TargetFeatures)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) : SimdVec w n :=
  evalTierSimdBinary (selectVectorTier feat) f a b

/-- Pure scalar fallback configuration (`!__SSE2__ && !__AVX__`). -/
def scalarOnlyTarget : C23TargetFeatures :=
  { hasSse2 := false, hasAvx := false }

/-- **Guarded `vector_size` vs Scalar Fallback Equivalence**:
For ANY C23 target feature configuration `feat` (`__SSE2__`, `__AVX__`, both, or neither),
the guarded `vector_size` chunk+tail path produces a `SimdVec w n` bit-for-bit identical to
both reference lane-wise semantics `mapBinary f a b` and the scalar fallback path. -/
theorem guarded_vector_size_equiv_scalar {w n : Nat} (feat : C23TargetFeatures)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    evalGuardedSimdBinary feat f a b = mapBinary f a b ∧
    evalGuardedSimdBinary feat f a b = evalGuardedSimdBinary scalarOnlyTarget f a b := by
  have h1 : evalGuardedSimdBinary feat f a b = mapBinary f a b :=
    chunk_tail_map_equiv (tierChunkWidth_pos (selectVectorTier feat)) f a b
  have h2 : evalGuardedSimdBinary scalarOnlyTarget f a b = mapBinary f a b :=
    chunk_tail_map_equiv (tierChunkWidth_pos (selectVectorTier scalarOnlyTarget)) f a b
  exact ⟨h1, h1.trans h2.symm⟩

/-- **Target-Independence of Guarded SIMD Lowering**: Any two C23 targets `feat1`, `feat2`
(e.g. AVX2 x86_64 vs SSE2-only vs scalar fallback) produce bit-for-bit identical `SimdVec w n`
outputs. -/
theorem guarded_vector_size_target_independent {w n : Nat}
    (feat1 feat2 : C23TargetFeatures)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    evalGuardedSimdBinary feat1 f a b = evalGuardedSimdBinary feat2 f a b := by
  rw [(guarded_vector_size_equiv_scalar feat1 f a b).1,
    (guarded_vector_size_equiv_scalar feat2 f a b).1]

/-- Buggy chunk-only lowering that forgets to process scalar tail lanes (zero-fills tail). -/
def buggyDropTailSimdBinary {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) : SimdVec w n :=
  fun i =>
    match splitLane n k hk i with
    | .chunk _ _ => f (a i) (b i)
    | .tail _ => 0#w

/-- **Counterexample Witness (Unguarded `vector_size` & Dropped-Tail Mismatch)**:
1. Emitting `.avx256` or `.sse128` without `__AVX__`/`__SSE2__` guards on `scalarOnlyTarget`
   fails target legality (`tierLegalForTarget = false`), whereas `selectVectorTier` is legal.
2. Dropping scalar tail lanes on non-pow2 `n = 5` (`k = 4`) produces an observable bit mismatch
   against scalar fallback. -/
theorem unguarded_vector_size_mismatch_witness :
    tierLegalForTarget scalarOnlyTarget .avx256 = false ∧
    tierLegalForTarget scalarOnlyTarget .sse128 = false ∧
    tierLegalForTarget scalarOnlyTarget (selectVectorTier scalarOnlyTarget) = true ∧
    let a : SimdVec 32 5 := fun i => BitVec.ofNat 32 (i.val + 1)
    let b : SimdVec 32 5 := fun i => BitVec.ofNat 32 (i.val + 10)
    toList (buggyDropTailSimdBinary (k := 4) (by decide) (· + ·) a b) ≠
      toList (evalGuardedSimdBinary scalarOnlyTarget (· + ·) a b) := by
  decide

/-! ## 4. Runtime `@cpu_has(Avx2)` Capability-Discharging Branch Soundness -/

/-- Effectful / capability-annotated branch program over state type `α`, modeling
`if @cpu_has(Avx2) { avx2_fast_path } else { scalar_fallback }`. -/
inductive CapBranchProg (α : Type) where
  | pureScalar (fn : α → α)
  | avx2FastPath (fn : α → α)
  | seq (p1 p2 : CapBranchProg α)
  | ifCpuHasAvx2 (thenBr elseBr : CapBranchProg α)

/-- Static capability confinement checker: returns `true` iff `p` executes strictly within
`callerHasAvx2` (discharging `Avx2` exclusively inside the `then` branch of `if @cpu_has(Avx2)`). -/
def capConfined {α : Type} (callerHasAvx2 : Bool) : CapBranchProg α → Bool
  | .pureScalar _ => true
  | .avx2FastPath _ => callerHasAvx2
  | .seq p1 p2 => capConfined callerHasAvx2 p1 && capConfined callerHasAvx2 p2
  | .ifCpuHasAvx2 thenBr elseBr =>
    capConfined true thenBr && capConfined callerHasAvx2 elseBr

/-- Runtime operational semantics on a CPU with hardware AVX2 support `hwHasAvx2 : Bool`:
executing `avx2FastPath` when `hwHasAvx2 = false` traps (`none`, modeling `#UD`). -/
def evalCapBranch {α : Type} (hwHasAvx2 : Bool) : CapBranchProg α → α → Option α
  | .pureScalar fn, x => some (fn x)
  | .avx2FastPath fn, x => if hwHasAvx2 then some (fn x) else none
  | .seq p1 p2, x =>
    match evalCapBranch hwHasAvx2 p1 x with
    | some x1 => evalCapBranch hwHasAvx2 p2 x1
    | none => none
  | .ifCpuHasAvx2 thenBr elseBr, x =>
    if hwHasAvx2 then evalCapBranch true thenBr x else evalCapBranch false elseBr x

/-- Any program is trap-free when executed on AVX2-capable hardware (`hwHasAvx2 = true`). -/
theorem evalCapBranch_true_isSome {α : Type} (p : CapBranchProg α) (x : α) :
    (evalCapBranch true p x).isSome = true := by
  induction p generalizing x with
  | pureScalar _ => rfl
  | avx2FastPath _ => rfl
  | seq p1 p2 ih1 ih2 =>
    simp only [evalCapBranch]
    have h1 := ih1 x
    cases h : evalCapBranch true p1 x with
    | none => simp [h] at h1
    | some x1 => exact ih2 x1
  | ifCpuHasAvx2 thenBr _ iht _ =>
    simp only [evalCapBranch, ↓reduceIte]
    exact iht x

/-- **Total Capability Confinement Soundness**:
If `capConfined callerHasAvx2 p = true` and the runtime hardware satisfies
`callerHasAvx2 = true → hwHasAvx2 = true`, then `p` NEVER traps (`isSome = true`) for any
input `x : α`. In particular, when `callerHasAvx2 = false`, `p` is trap-free on every CPU. -/
theorem cap_confined_implies_no_trap {α : Type} (p : CapBranchProg α)
    (callerHasAvx2 hwHasAvx2 : Bool)
    (hconf : capConfined callerHasAvx2 p = true)
    (hhw : callerHasAvx2 = true → hwHasAvx2 = true) (x : α) :
    (evalCapBranch hwHasAvx2 p x).isSome = true := by
  induction p generalizing callerHasAvx2 hwHasAvx2 x with
  | pureScalar _ => rfl
  | avx2FastPath _ =>
    simp only [capConfined] at hconf
    have htrue : hwHasAvx2 = true := hhw hconf
    simp [evalCapBranch, htrue]
  | seq p1 p2 ih1 ih2 =>
    simp only [capConfined, Bool.and_eq_true] at hconf
    simp only [evalCapBranch]
    have h1 := ih1 callerHasAvx2 hwHasAvx2 hconf.1 hhw x
    cases h : evalCapBranch hwHasAvx2 p1 x with
    | none => simp [h] at h1
    | some x1 => exact ih2 callerHasAvx2 hwHasAvx2 hconf.2 hhw x1
  | ifCpuHasAvx2 thenBr elseBr _ ihe =>
    simp only [capConfined, Bool.and_eq_true] at hconf
    simp only [evalCapBranch]
    cases hwHasAvx2 with
    | true =>
      simp only [↓reduceIte]
      exact evalCapBranch_true_isSome thenBr x
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcallerFalse : callerHasAvx2 = false := by
        cases hc : callerHasAvx2 with
        | false => rfl
        | true =>
          have := hhw hc
          cases this
      subst hcallerFalse
      exact ihe false false hconf.2 (fun h => by cases h) x

/-- **Runtime `@cpu_has(Avx2)` Branch Confinement & Semantic Equivalence**:
For `p := if @cpu_has(Avx2) { avx2FastPath fastFn } else { pureScalar scalarFn }`:
1. `capConfined false p = true` (total capability confinement even when caller lacks `Avx2`).
2. Whenever `fastFn` refines `scalarFn` (`∀ x, fastFn x = scalarFn x`), executing `p` on ANY CPU
   (`hwHasAvx2 = true` or `false`) yields `some (scalarFn x)` (bit-identical equivalence). -/
theorem cpu_has_branch_confinement_and_equiv {α : Type}
    (fastFn scalarFn : α → α)
    (hrefine : ∀ x, fastFn x = scalarFn x) :
    let p : CapBranchProg α := .ifCpuHasAvx2 (.avx2FastPath fastFn) (.pureScalar scalarFn)
    capConfined false p = true ∧
    ∀ (hwHasAvx2 : Bool) (x : α), evalCapBranch hwHasAvx2 p x = some (scalarFn x) := by
  refine ⟨rfl, ?_⟩
  intro hw x
  cases hw with
  | true => simp [evalCapBranch, hrefine x]
  | false => simp [evalCapBranch]

/-- **End-to-End `@cpu_has(Avx2)` + `SimdVec` Dispatch Equivalence**:
Dispatching a binary `SimdVec w n` operation between an AVX2 (`k = 8`) chunk+tail fast path and
a scalar fallback via `if @cpu_has(Avx2)` requires zero caller `Avx2` capability and produces
`some (mapBinary f a b)` bit-for-bit on every CPU. -/
theorem cpu_has_simd_dispatch_equiv {w n : Nat}
    (f : BitVec w → BitVec w → BitVec w) :
    let fastFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (evalTierSimdBinary .avx256 f p.1 p.2, p.2)
    let scalarFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (mapBinary f p.1 p.2, p.2)
    let prog : CapBranchProg (SimdVec w n × SimdVec w n) :=
      .ifCpuHasAvx2 (.avx2FastPath fastFn) (.pureScalar scalarFn)
    capConfined false prog = true ∧
    ∀ (hwHasAvx2 : Bool) (a b : SimdVec w n),
      evalCapBranch hwHasAvx2 prog (a, b) = some (mapBinary f a b, b) := by
  intro fastFn scalarFn prog
  have hrefine : ∀ p : SimdVec w n × SimdVec w n, fastFn p = scalarFn p := by
    intro ⟨a, b⟩
    have heq : evalTierSimdBinary .avx256 f a b = mapBinary f a b :=
      chunk_tail_map_equiv (tierChunkWidth_pos .avx256) f a b
    simp [fastFn, scalarFn, heq]
  have h := cpu_has_branch_confinement_and_equiv fastFn scalarFn hrefine
  exact ⟨h.1, fun hw a b => h.2 hw (a, b)⟩

/-- **Counterexample Witness (Unguarded AVX2 Call Violates Confinement)**:
Calling `avx2FastPath` without an `@cpu_has(Avx2)` guard when `callerHasAvx2 = false` fails
static capability confinement (`capConfined false = false`) and traps (`none`) on non-AVX2
hardware. -/
theorem unguarded_avx2_call_violates_confinement_witness :
    let unguarded : CapBranchProg (BitVec 64) := .avx2FastPath (fun x => x + 1#64)
    let guarded : CapBranchProg (BitVec 64) :=
      .ifCpuHasAvx2 (.avx2FastPath (fun x => x + 1#64)) (.pureScalar (fun x => x + 1#64))
    capConfined false unguarded = false ∧
    evalCapBranch false unguarded 41#64 = none ∧
    capConfined false guarded = true ∧
    evalCapBranch false guarded 41#64 = some 42#64 ∧
    evalCapBranch true guarded 41#64 = some 42#64 := by
  decide

/-! ## 5. Seam 1 Wire-Envelope-Guarded `HirCfg` Lowering Gate (`fermix#433` / `fermix-formal#97`) -/

/-- Compile-time Seam 1 gate: refuses to emit lowered `TargetInstr` unless the `FMX-ENV-V1`
wire envelope validates (`schema=fcore_v2_hir_cfg`, `ir_ver=2`, `hir_cfg_lowered=1`, matching
`payload_len` and FNV-1a 32-bit checksum, no bypass marker) and the four-table `FCoreV2Module`
passes `checkModuleValid`. -/
def compileEnvelopedV2Stmt (envBuf : List Byte) (mod : FCoreV2Module) (s : V2Stmt) :
    Except WireEnvelopeError (ValidatedWireEnvelope × List TargetInstr) :=
  match validateEnvelopedModule envBuf mod with
  | .error e => .error e
  | .ok ve => .ok (ve, lowerV2Stmt s)

/-- Execute Seam 1 envelope-validated `HirCfg` lowering into the C23 / N1 target machine. -/
def lowerEnvelopedV2Stmt (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt) :
    Except WireEnvelopeError (ValidatedWireEnvelope × Option TargetState) :=
  match compileEnvelopedV2Stmt envBuf mod s with
  | .error e => .error e
  | .ok (ve, instrs) => .ok (ve, evalTargetProg proven (liftState st stk) instrs)

/-- **Seam 1 Fail-Closed Gate**: Any envelope error or malformed module reference immediately
halts compilation and execution without emitting target instructions. -/
theorem lowerEnvelopedV2Stmt_fail_closed (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt)
    (e : WireEnvelopeError) (herr : validateEnvelopedModule envBuf mod = .error e) :
    compileEnvelopedV2Stmt envBuf mod s = .error e ∧
    lowerEnvelopedV2Stmt envBuf mod proven st stk s = .error e := by
  simp [compileEnvelopedV2Stmt, lowerEnvelopedV2Stmt, herr]

/-- **Seam 1 Envelope-Guarded Lowering Soundness**: Whenever `lowerEnvelopedV2Stmt` accepts and
lowers an input, the `FMX-ENV-V1` envelope satisfies `WireEnvelopeValid`, the module satisfies
`ModuleValid`, and executing the emitted target program matches `execV2Stmt` verbatim. -/
theorem lowerEnvelopedV2Stmt_sound (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt)
    (ve : ValidatedWireEnvelope) (res : Option TargetState)
    (h : lowerEnvelopedV2Stmt envBuf mod proven st stk s = .ok (ve, res)) :
    validateWireEnvelope envBuf = .ok ve ∧
    WireEnvelopeValid ve ∧
    ModuleValid mod ∧
    res = (execV2Stmt proven st s).map (fun st' => liftState st' stk) := by
  unfold lowerEnvelopedV2Stmt compileEnvelopedV2Stmt at h
  cases hVal : validateEnvelopedModule envBuf mod with
  | error e => simp [hVal] at h
  | ok ve' =>
    simp only [hVal, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hVeEq, hResEq⟩
    subst hVeEq
    have hs := validateEnvelopedModule_sound envBuf mod ve' hVal
    refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
    rw [← hResEq, lowerV2Stmt_sound]

private def decEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    (a b : Except ε α) → Decidable (a = b)
  | .ok x, .ok y =>
    match decEq x y with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .error x, .error y =>
    match decEq x y with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .ok _, .error _ => isFalse (by intro he; cases he)
  | .error _, .ok _ => isFalse (by intro he; cases he)

local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  decEqExcept

section EnvelopeLoweringWitnesses
set_option maxRecDepth 8192

/-- Concrete witness: valid `FMX-ENV-V1` envelope + valid `FCoreV2Module` lowers cleanly,
while version mismatch, truncated buffer, bad checksum, and malformed section ref all fail closed. -/
theorem enveloped_lowering_rejects_bad_envelope_and_refs_witness :
    let okEnv := emitWireEnvelope sampleWireAbiHash sampleWirePayload
    let badVer := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=1 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n"
    let badCsum := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc4\n"
    let okMod : FCoreV2Module :=
      { types := [⟨.struct, 0, 0, { resilient := true }⟩]
      , layouts := [⟨.opaqueVwt fmx1Magic⟩]
      , fnSigs := [⟨1, 0, 0, 1, none, {}, { isPub := true }⟩]
      , params := [⟨0, .inMode, 2⟩]
      , globals := [⟨0, .bytes, 0, 2, { isConst := true, tlsForbidden := true }⟩]
      , dataBlob := [0x46#8, 0x4D#8] }
    let badMod := { okMod with fnSigs := [⟨1, 7, 0, 1, none, {}, { isPub := true }⟩] }
    let stmt : V2Stmt := .assign 0 (.binop .add (.const 20#64) (.const 22#64))
    (compileEnvelopedV2Stmt okEnv okMod stmt).isOk = true ∧
    compileEnvelopedV2Stmt badVer okMod stmt = .error .badSchema ∧
    compileEnvelopedV2Stmt okEnv.dropLast okMod stmt = .error .badEnvelope ∧
    compileEnvelopedV2Stmt badCsum okMod stmt = .error .badChecksum ∧
    compileEnvelopedV2Stmt okEnv badMod stmt = .error .badSectionRef := by
  decide

end EnvelopeLoweringWitnesses

/-! ## 6. Checked / Guarded 64-Bit Integer Div/Rem/Shift Lowering (`fermix#552`) -/

/-- Minimum signed 64-bit two's-complement word (`INT64_MIN = -2^63`). -/
def checkedInt64MinWord : Word := 0x8000000000000000#64

/-- Signed 64-bit two's-complement representation of `-1`. -/
def checkedNegOneWord : Word := 0xFFFFFFFFFFFFFFFF#64

/-- Bitmask `63` (`0x3F`) bounding a 64-bit shift count to `[0, 63]`. -/
def checkedShiftMask63 : Word := 63#64

/-- High-risk 64-bit integer div/rem/shift operators lowered with explicit C23 UB guards,
corresponding 1:1 with `FCoreV2C23Bridge.C23IntUbOp`. -/
inductive CheckedIntOp where
  | sdiv
  | srem
  | udiv
  | urem
  | shl
  | lshr
  | ashr
  deriving DecidableEq, Repr

/-- Exact C23 UB-elimination guard for signed 64-bit `/` and `%`:
`rhs ≠ 0 ∧ ¬(lhs = INT64_MIN ∧ rhs = -1)`. -/
def checkedSignedDivGuard (lhs rhs : Word) : Bool :=
  rhs != 0#64 && !(lhs == checkedInt64MinWord && rhs == checkedNegOneWord)

/-- Exact C23 UB-elimination guard for unsigned 64-bit `/` and `%`: `rhs ≠ 0`. -/
def checkedUnsignedDivGuard (rhs : Word) : Bool :=
  rhs != 0#64

/-- Exact C23 UB-elimination guard for 64-bit shifts: `0 ≤ shift.toInt ∧ shift.toInt < 64`. -/
def checkedShiftAmountGuard64 (shift : Word) : Bool :=
  decide (0 ≤ shift.toInt ∧ shift.toInt < 64)

/-- Mask a 64-bit shift count with `& 63`. -/
def checkedMaskShift64 (shift : Word) : Word :=
  shift &&& checkedShiftMask63

/-- Unified guard for `CheckedIntOp`, mirroring `FCoreV2C23Bridge.c23IntUbOpGuard`. -/
def checkedIntOpGuard : CheckedIntOp → Word → Word → Bool
  | .sdiv, l, r => checkedSignedDivGuard l r
  | .srem, l, r => checkedSignedDivGuard l r
  | .udiv, _, r => checkedUnsignedDivGuard r
  | .urem, _, r => checkedUnsignedDivGuard r
  | .shl, _, r => checkedShiftAmountGuard64 r
  | .lshr, _, r => checkedShiftAmountGuard64 r
  | .ashr, _, r => checkedShiftAmountGuard64 r

/-- Exact `BitVec 64` reference semantics for `CheckedIntOp`, mirroring
`FCoreV2C23Bridge.evalIntUbBv64`. -/
def evalCheckedIntBv64 : CheckedIntOp → Word → Word → Word
  | .sdiv, l, r => l.sdiv r
  | .srem, l, r => l.srem r
  | .udiv, l, r => l.udiv r
  | .urem, l, r => l.umod r
  | .shl, l, r => l <<< r.toNat
  | .lshr, l, r => l >>> r.toNat
  | .ashr, l, r => l.sshiftRight r.toNat

/-- Source-level statement language extending `V2Stmt` with guarded 64-bit div/rem/shift
operations and masked shifts over `V2State`. -/
inductive V2CheckedStmt where
  | base (s : V2Stmt)
  | checkedAssign (dst : Nat) (op : CheckedIntOp) (lhs rhs : Expr)
  | checkedShiftMaskedAssign (dst : Nat) (op : CheckedIntOp) (lhs rhs : Expr)
  | seq (s1 s2 : V2CheckedStmt)
  deriving DecidableEq, Repr

/-- Big-step operational semantics for `V2CheckedStmt` over `V2State`:
traps cleanly (`none`) iff the C23 UB guard fails (or a nested `V2Stmt` traps). -/
def execV2CheckedStmt (proven : Nat → Bool) (st : V2State) : V2CheckedStmt → Option V2State
  | .base s => execV2Stmt proven st s
  | .checkedAssign dst op lhs rhs =>
    let vl := evalExpr st.env lhs
    let vr := evalExpr st.env rhs
    if checkedIntOpGuard op vl vr then
      some { st with env := updEnv st.env dst (evalCheckedIntBv64 op vl vr) }
    else
      none
  | .checkedShiftMaskedAssign dst op lhs rhs =>
    let vl := evalExpr st.env lhs
    let vr := checkedMaskShift64 (evalExpr st.env rhs)
    if checkedIntOpGuard op vl vr then
      some { st with env := updEnv st.env dst (evalCheckedIntBv64 op vl vr) }
    else
      none
  | .seq s1 s2 =>
    match execV2CheckedStmt proven st s1 with
    | some st1 => execV2CheckedStmt proven st1 s2
    | none => none

/-- Lowered target instructions extending `TargetInstr` with guarded 64-bit div/rem/shift and
shift-mask instructions. -/
inductive CheckedTargetInstr where
  | base (i : TargetInstr)
  | maskShift63
  | applyCheckedIntOp (op : CheckedIntOp)
  deriving DecidableEq, Repr

/-- Single-step operational semantics for `CheckedTargetInstr` over `TargetState`. -/
def stepCheckedTarget (proven : Nat → Bool) (ts : TargetState) :
    CheckedTargetInstr → Option TargetState
  | .base i => stepTarget proven ts i
  | .maskShift63 =>
    match ts.evalStack with
    | r :: rest => some { ts with evalStack := checkedMaskShift64 r :: rest }
    | [] => none
  | .applyCheckedIntOp op =>
    match ts.evalStack with
    | r :: l :: rest =>
      if checkedIntOpGuard op l r then
        some { ts with evalStack := evalCheckedIntBv64 op l r :: rest }
      else
        none
    | _ => none

/-- Sequential execution of a lowered checked target instruction list. -/
def evalCheckedTargetProg (proven : Nat → Bool) (ts : TargetState) :
    List CheckedTargetInstr → Option TargetState
  | [] => some ts
  | i :: rest =>
    match stepCheckedTarget proven ts i with
    | some ts1 => evalCheckedTargetProg proven ts1 rest
    | none => none

theorem evalCheckedTargetProg_append (proven : Nat → Bool) (ts : TargetState)
    (p1 p2 : List CheckedTargetInstr) :
    evalCheckedTargetProg proven ts (p1 ++ p2) =
      match evalCheckedTargetProg proven ts p1 with
      | some ts1 => evalCheckedTargetProg proven ts1 p2
      | none => none := by
  induction p1 generalizing ts with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, evalCheckedTargetProg]
    cases stepCheckedTarget proven ts i with
    | none => rfl
    | some ts1 => exact ih ts1

/-- Lift a base `TargetInstr` list into `CheckedTargetInstr`. -/
def liftTargetInstrs (instrs : List TargetInstr) : List CheckedTargetInstr :=
  instrs.map CheckedTargetInstr.base

theorem evalCheckedTargetProg_lift (proven : Nat → Bool) (ts : TargetState)
    (instrs : List TargetInstr) :
    evalCheckedTargetProg proven ts (liftTargetInstrs instrs) =
      evalTargetProg proven ts instrs := by
  induction instrs generalizing ts with
  | nil => rfl
  | cons i rest ih =>
    simp only [liftTargetInstrs, List.map_cons, evalCheckedTargetProg, stepCheckedTarget,
      evalTargetProg]
    cases stepTarget proven ts i with
    | none => rfl
    | some ts1 => exact ih ts1

/-- Multi-step lowering of `V2CheckedStmt` into `CheckedTargetInstr`. -/
def lowerV2CheckedStmt : V2CheckedStmt → List CheckedTargetInstr
  | .base s => liftTargetInstrs (lowerV2Stmt s)
  | .checkedAssign dst op lhs rhs =>
    liftTargetInstrs (lowerExpr lhs) ++
    liftTargetInstrs (lowerExpr rhs) ++
    [.applyCheckedIntOp op, .base (.popReg dst)]
  | .checkedShiftMaskedAssign dst op lhs rhs =>
    liftTargetInstrs (lowerExpr lhs) ++
    liftTargetInstrs (lowerExpr rhs) ++
    [.maskShift63, .applyCheckedIntOp op, .base (.popReg dst)]
  | .seq s1 s2 => lowerV2CheckedStmt s1 ++ lowerV2CheckedStmt s2

/-- **Checked Div/Rem/Shift Statement Lowering Soundness**:
Executing `lowerV2CheckedStmt s` on `liftState st stk` matches `execV2CheckedStmt proven st s`
verbatim, trapping cleanly (`none`) iff the C23 UB guard (or a nested base `V2Stmt`) fails and
otherwise storing the exact `BitVec 64` result while preserving `stk`. -/
theorem lowerV2CheckedStmt_sound (proven : Nat → Bool) (st : V2State) (stk : List Word)
    (s : V2CheckedStmt) :
    evalCheckedTargetProg proven (liftState st stk) (lowerV2CheckedStmt s) =
      (execV2CheckedStmt proven st s).map (fun st' => liftState st' stk) := by
  induction s generalizing st stk with
  | base s =>
    simp only [lowerV2CheckedStmt, evalCheckedTargetProg_lift, execV2CheckedStmt]
    exact lowerV2Stmt_sound proven st stk s
  | checkedAssign dst op lhs rhs =>
    simp only [lowerV2CheckedStmt, evalCheckedTargetProg_append, evalCheckedTargetProg_lift,
      lowerExpr_sound, evalCheckedTargetProg, stepCheckedTarget, stepTarget, execV2CheckedStmt,
      liftState]
    cases h : checkedIntOpGuard op (evalExpr st.env lhs) (evalExpr st.env rhs) <;> rfl
  | checkedShiftMaskedAssign dst op lhs rhs =>
    simp only [lowerV2CheckedStmt, evalCheckedTargetProg_append, evalCheckedTargetProg_lift,
      lowerExpr_sound, evalCheckedTargetProg, stepCheckedTarget, stepTarget, execV2CheckedStmt,
      liftState]
    cases h : checkedIntOpGuard op (evalExpr st.env lhs)
        (checkedMaskShift64 (evalExpr st.env rhs)) <;> rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [lowerV2CheckedStmt, evalCheckedTargetProg_append, ih1, execV2CheckedStmt]
    cases h1 : execV2CheckedStmt proven st s1 with
    | none => rfl
    | some st1 => exact ih2 st1 stk

/-- **Exact Trap-iff-Guard-Fails Characterization**:
Lowering and executing a single `checkedAssign` traps (`= none`) iff `checkedIntOpGuard` fails,
and otherwise succeeds with the exact `evalCheckedIntBv64` result written to register `dst`. -/
theorem lowerCheckedAssign_trap_iff_guard_fails (proven : Nat → Bool) (st : V2State)
    (stk : List Word) (dst : Nat) (op : CheckedIntOp) (lhs rhs : Expr) :
    let vl := evalExpr st.env lhs
    let vr := evalExpr st.env rhs
    (evalCheckedTargetProg proven (liftState st stk)
      (lowerV2CheckedStmt (.checkedAssign dst op lhs rhs)) = none ↔
      checkedIntOpGuard op vl vr = false) ∧
    (checkedIntOpGuard op vl vr = true →
      evalCheckedTargetProg proven (liftState st stk)
        (lowerV2CheckedStmt (.checkedAssign dst op lhs rhs)) =
        some (liftState { st with env := updEnv st.env dst (evalCheckedIntBv64 op vl vr) } stk)) := by
  intro vl vr
  rw [lowerV2CheckedStmt_sound]
  simp only [execV2CheckedStmt]
  cases h : checkedIntOpGuard op vl vr with
  | false => simp [vl, vr]
  | true => simp [vl, vr]

/-- Compile-time Seam 1 envelope-guarded gate for `V2CheckedStmt`. -/
def compileEnvelopedCheckedV2Stmt (envBuf : List Byte) (mod : FCoreV2Module) (s : V2CheckedStmt) :
    Except WireEnvelopeError (ValidatedWireEnvelope × List CheckedTargetInstr) :=
  match validateEnvelopedModule envBuf mod with
  | .error e => .error e
  | .ok ve => .ok (ve, lowerV2CheckedStmt s)

/-- Execute Seam 1 envelope-validated checked div/rem/shift lowering. -/
def lowerEnvelopedCheckedV2Stmt (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2CheckedStmt) :
    Except WireEnvelopeError (ValidatedWireEnvelope × Option TargetState) :=
  match compileEnvelopedCheckedV2Stmt envBuf mod s with
  | .error e => .error e
  | .ok (ve, instrs) => .ok (ve, evalCheckedTargetProg proven (liftState st stk) instrs)

/-- **Seam 1 Fail-Closed Gate for Checked Div/Rem/Shift Lowering**:
Any envelope error or malformed module reference immediately halts compilation and execution. -/
theorem lowerEnvelopedCheckedV2Stmt_fail_closed (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2CheckedStmt)
    (e : WireEnvelopeError) (herr : validateEnvelopedModule envBuf mod = .error e) :
    compileEnvelopedCheckedV2Stmt envBuf mod s = .error e ∧
    lowerEnvelopedCheckedV2Stmt envBuf mod proven st stk s = .error e := by
  simp [compileEnvelopedCheckedV2Stmt, lowerEnvelopedCheckedV2Stmt, herr]

/-- **Seam 1 Envelope-Guarded Checked Lowering Soundness**:
Whenever `lowerEnvelopedCheckedV2Stmt` accepts and lowers a `V2CheckedStmt`, the envelope satisfies
`WireEnvelopeValid`, the module satisfies `ModuleValid`, and target execution matches
`execV2CheckedStmt` verbatim (trapping cleanly iff a C23 UB guard or nested base statement fails). -/
theorem lowerEnvelopedCheckedV2Stmt_sound (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2CheckedStmt)
    (ve : ValidatedWireEnvelope) (res : Option TargetState)
    (h : lowerEnvelopedCheckedV2Stmt envBuf mod proven st stk s = .ok (ve, res)) :
    validateWireEnvelope envBuf = .ok ve ∧
    WireEnvelopeValid ve ∧
    ModuleValid mod ∧
    res = (execV2CheckedStmt proven st s).map (fun st' => liftState st' stk) := by
  unfold lowerEnvelopedCheckedV2Stmt compileEnvelopedCheckedV2Stmt at h
  cases hVal : validateEnvelopedModule envBuf mod with
  | error e => simp [hVal] at h
  | ok ve' =>
    simp only [hVal, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hVeEq, hResEq⟩
    subst hVeEq
    have hs := validateEnvelopedModule_sound envBuf mod ve' hVal
    refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
    rw [← hResEq, lowerV2CheckedStmt_sound]

/-- Kernel-checked witness: valid guarded execution of `sdiv`, `srem`, `udiv`, `urem`, `shl`,
`lshr`, and `ashr` writes the exact `BitVec 64` result and preserves stack `stk`. -/
theorem checked_div_shift_valid_witness :
    let st : V2State := { env := fun _ => 0#64, mem := fun _ => 0#8, lastBytes := [] }
    let proven : Nat → Bool := fun _ => false
    let run := fun op l r =>
      (evalCheckedTargetProg proven (liftState st [99#64])
        (lowerV2CheckedStmt (.checkedAssign 0 op (.const l) (.const r)))).map
        (fun ts => (ts.regs 0, ts.evalStack))
    run .sdiv 42#64 3#64 = some (14#64, [99#64]) ∧
    run .srem 42#64 5#64 = some (2#64, [99#64]) ∧
    run .udiv 42#64 6#64 = some (7#64, [99#64]) ∧
    run .urem 42#64 8#64 = some (2#64, [99#64]) ∧
    run .shl 1#64 4#64 = some (16#64, [99#64]) ∧
    run .lshr checkedInt64MinWord 1#64 = some (0x4000000000000000#64, [99#64]) ∧
    run .ashr checkedInt64MinWord 1#64 = some (0xC000000000000000#64, [99#64]) := by
  decide

/-- Kernel-checked counterexample witness: guarded lowering traps cleanly (`none`) on
division/remainder by zero, `INT64_MIN / -1`, `INT64_MIN % -1`, and shifts `>= 64` or negative,
while masked shifts eliminate out-of-range shift traps. -/
theorem checked_div_shift_trap_witness :
    let st : V2State := { env := fun _ => 0#64, mem := fun _ => 0#8, lastBytes := [] }
    let proven : Nat → Bool := fun _ => false
    let isTrapped := fun op l r =>
      (evalCheckedTargetProg proven (liftState st [])
        (lowerV2CheckedStmt (.checkedAssign 0 op (.const l) (.const r)))).isNone
    let runMasked := fun op l r =>
      (evalCheckedTargetProg proven (liftState st [])
        (lowerV2CheckedStmt (.checkedShiftMaskedAssign 0 op (.const l) (.const r)))).map
        (fun ts => ts.regs 0)
    isTrapped .sdiv 42#64 0#64 = true ∧
    isTrapped .srem 42#64 0#64 = true ∧
    isTrapped .udiv 42#64 0#64 = true ∧
    isTrapped .urem 42#64 0#64 = true ∧
    isTrapped .sdiv checkedInt64MinWord checkedNegOneWord = true ∧
    isTrapped .srem checkedInt64MinWord checkedNegOneWord = true ∧
    isTrapped .shl 1#64 64#64 = true ∧
    isTrapped .lshr 1#64 64#64 = true ∧
    isTrapped .ashr 1#64 65#64 = true ∧
    isTrapped .shl 1#64 checkedNegOneWord = true ∧
    runMasked .shl 1#64 64#64 = some 1#64 ∧
    runMasked .ashr checkedInt64MinWord checkedNegOneWord = some checkedNegOneWord := by
  decide

section CheckedEnvelopeLoweringWitnesses
set_option maxRecDepth 8192

/-- Concrete witness: valid `FMX-ENV-V1` envelope + valid module lowers and executes checked
`sdiv`, while bad schema, bad checksum, and bad section ref fail closed. -/
theorem enveloped_checked_lowering_witness :
    let okEnv := emitWireEnvelope sampleWireAbiHash sampleWirePayload
    let badVer := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=1 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n"
    let badCsum := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc4\n"
    let okMod : FCoreV2Module :=
      { types := [⟨.struct, 0, 0, { resilient := true }⟩]
      , layouts := [⟨.opaqueVwt fmx1Magic⟩]
      , fnSigs := [⟨1, 0, 0, 1, none, {}, { isPub := true }⟩]
      , params := [⟨0, .inMode, 2⟩]
      , globals := [⟨0, .bytes, 0, 2, { isConst := true, tlsForbidden := true }⟩]
      , dataBlob := [0x46#8, 0x4D#8] }
    let badMod := { okMod with fnSigs := [⟨1, 7, 0, 1, none, {}, { isPub := true }⟩] }
    let stmt : V2CheckedStmt := .checkedAssign 0 .sdiv (.const 42#64) (.const 3#64)
    (compileEnvelopedCheckedV2Stmt okEnv okMod stmt).isOk = true ∧
    compileEnvelopedCheckedV2Stmt badVer okMod stmt = .error .badSchema ∧
    compileEnvelopedCheckedV2Stmt badCsum okMod stmt = .error .badChecksum ∧
    compileEnvelopedCheckedV2Stmt okEnv badMod stmt = .error .badSectionRef := by
  decide

end CheckedEnvelopeLoweringWitnesses

end FermixFormal.FCoreV2Lowering
