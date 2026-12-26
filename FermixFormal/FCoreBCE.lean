import FermixFormal.Types
import FermixFormal.Interval
import FermixFormal.EmitLean

/-!
# `FermixFormal.FCoreBCE` — Stage-1 F-Core IR, Overflow-Safe Bulk Slice Bounds, Dominated-Guard BCE & Ghost Erasure

Formalizes four Stage-1 F-Core soundness theorems (`fermix#85` & `fermix#93`):
1. **Bulk Slice Overflow-Safe Bounds-Check Soundness** (`@copy_slice` / `@move_slice` / `@fill_slice`):
   - `bulk_slice_guard_overflow_free`: the single entry check
     `0 ≤ off ∧ 0 ≤ len ∧ off ≤ slen ∧ len ≤ slen - off` is overflow-free in two's-complement
     `BitVec 64` (`-fwrapv`) and guarantees `0 ≤ (off + k).toInt < slen.toInt` for every
     `0 ≤ k < len`.
   - `naive_bulk_slice_wraparound_witness_u64` and `naive_bulk_slice_wraparound_witness_i64`:
     machine-checked counterexamples showing that a naive `off + len ≤ slen` check wraps around
     in `BitVec 64` (both when `off.toNat + len.toNat ≥ 2^64` and in signed `i64` arithmetic).
2. **Dominated Interval-Guard BCE Soundness**:
   - `dominated_guard_bce_index_equiv` and `dominated_guard_bce_loop_equiv`:
     under a dominating guard `0 ≤ base ∧ 0 ≤ n ∧ base ≤ slen ∧ n ≤ slen - base` (or passing the
     equivalent negated early-exit check `early_exit_guard_implies_bce`), every `for i in 0..n`
     access `slice[base + i]` satisfies `0 ≤ (base + i).toInt < slen.toInt`, so eliminating
     `fmx_idx_check` is observationally equivalent to checked indexing.
3. **Unified F-Core IR Backend Consistency**:
   - Models `CoreModule` carrying verified `EmitLean.VarBound` interval facts and `BceProof`
     records consumed by both C23 emission and Lean obligation emission.
   - `fcore_bce_implies_lean_obligation` and `fcore_module_all_bce_consistent`:
     any BCE proof accepted by the F-Core checker implies the corresponding `EmitLean`
     `ProofObligation` holds and guarantees concrete in-bounds indexing.
4. **Ghost / Observe Zero-Byte Proof Erasure Soundness**:
   - Models an operational semantics (`GStmt`, `evalGStmt`) with `ghostLet` / `observe`
     annotations that cannot mutate the runtime store, alongside a zero-ghost-state runtime
     evaluator (`evalRuntime`).
   - `ghost_erasure_zero_byte_sound`, `erase_ghost_is_ghost_free`, and `erase_ghost_idempotent`:
     proves `eraseGhost` removes all ghost/observe nodes and preserves runtime state transitions
     identically (0-byte erasure soundness).
-/

namespace FermixFormal.FCoreBCE

open FermixFormal.Interval

/-! ## 1. Bulk Slice Overflow-Safe Bounds-Check Soundness (`@copy_slice` / `@move_slice` / `@fill_slice`) -/

/-- Overflow-safe single entry check emitted for bulk slice intrinsics
(`@copy_slice`, `@move_slice`, `@fill_slice`):
`0 ≤ off ∧ 0 ≤ len ∧ off ≤ slen ∧ len ≤ slen - off`. -/
def BulkSliceGuard (off len slen : I64) : Prop :=
  0 ≤ off.toInt ∧
  0 ≤ len.toInt ∧
  off.toInt ≤ slen.toInt ∧
  len.toInt ≤ slen.toInt - off.toInt

/-- Helper: every `BitVec 64` signed integer lies in `[I64_MIN, I64_MAX]`. -/
private theorem i64_toInt_bounds (x : I64) : I64_MIN ≤ x.toInt ∧ x.toInt ≤ I64_MAX := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  simp only [I64_MIN, I64_MAX]
  omega

/-- Helper: `BitVec 64` addition does not wrap when the mathematical sum fits in `[I64_MIN, I64_MAX]`. -/
private theorem i64_add_toInt_of_in_range (x y : I64)
    (hlo : I64_MIN ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt ≤ I64_MAX) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hlo hhi <;> omega

/-- Helper: `BitVec 64` subtraction does not wrap when the mathematical difference fits in `[I64_MIN, I64_MAX]`. -/
private theorem i64_sub_toInt_of_in_range (x y : I64)
    (hlo : I64_MIN ≤ x.toInt - y.toInt) (hhi : x.toInt - y.toInt ≤ I64_MAX) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub, Int.bmod_eq_of_le] <;> simp only [I64_MIN, I64_MAX] at hlo hhi <;> omega

/-- Theorem 1 (Bulk Slice Overflow-Safe Bounds-Check Soundness):
Under `BulkSliceGuard off len slen`:
1. `slen - off` does not overflow in `BitVec 64`,
2. `off + len` does not overflow in `BitVec 64` and stays `≤ slen`, and
3. for every `k : I64` with `0 ≤ k.toInt < len.toInt`, `off + k` is overflow-free and
   satisfies `0 ≤ (off + k).toInt < slen.toInt`. -/
theorem bulk_slice_guard_overflow_free (off len slen : I64)
    (hguard : BulkSliceGuard off len slen) :
    (slen - off).toInt = slen.toInt - off.toInt ∧
    (off + len).toInt = off.toInt + len.toInt ∧
    (off + len).toInt ≤ slen.toInt ∧
    ∀ k : I64, 0 ≤ k.toInt → k.toInt < len.toInt →
      (off + k).toInt = off.toInt + k.toInt ∧
      0 ≤ (off + k).toInt ∧
      (off + k).toInt < slen.toInt := by
  rcases hguard with ⟨hoff0, hlen0, hoffSlen, hlenSub⟩
  have ⟨_, hslenMax⟩ := i64_toInt_bounds slen
  have hsub : (slen - off).toInt = slen.toInt - off.toInt := by
    apply i64_sub_toInt_of_in_range <;> simp only [I64_MIN, I64_MAX] at hslenMax ⊢ <;> omega
  have hsum : (off + len).toInt = off.toInt + len.toInt := by
    apply i64_add_toInt_of_in_range <;> simp only [I64_MIN, I64_MAX] at hslenMax ⊢ <;> omega
  refine ⟨hsub, hsum, by omega, ?_⟩
  intro k hk0 hkLen
  have hadd : (off + k).toInt = off.toInt + k.toInt := by
    apply i64_add_toInt_of_in_range <;> simp only [I64_MIN, I64_MAX] at hslenMax ⊢ <;> omega
  exact ⟨hadd, by omega, by omega⟩

/-- Counterexample Witness (Unsigned `BitVec 64` Wraparound):
Naive `off + len ≤ slen` in `BitVec 64` wraps around to `0` when `off = 2^63` and `len = 2^63`
(`off.toNat + len.toNat = 2^64`), falsely passing `(off + len) ≤ slen` for `slen = 10`. -/
theorem naive_bulk_slice_wraparound_witness_u64 :
    let off : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)
    let len : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)
    let slen : BitVec 64 := BitVec.ofNat 64 10
    off.toNat + len.toNat ≥ 2 ^ 64 ∧
    (off + len) ≤ slen ∧
    slen.toNat < off.toNat := by
  decide

/-- Counterexample Witness (Signed `i64` Wraparound under `-fwrapv`):
Naive signed `(off + len).toInt ≤ slen.toInt` wraps negative when `off = 2^62` and `len = 2^62`,
falsely passing `(off + len).toInt ≤ slen.toInt` for `slen = 10` even though `BulkSliceGuard` fails. -/
theorem naive_bulk_slice_wraparound_witness_i64 :
    let off : I64 := BitVec.ofInt 64 (2 ^ 62)
    let len : I64 := BitVec.ofInt 64 (2 ^ 62)
    let slen : I64 := BitVec.ofInt 64 10
    0 ≤ off.toInt ∧ 0 ≤ len.toInt ∧ 0 ≤ slen.toInt ∧
    (off + len).toInt ≤ slen.toInt ∧
    off.toInt + len.toInt > slen.toInt ∧
    ¬ BulkSliceGuard off len slen := by
  simp only [BulkSliceGuard]
  decide

/-! ## 2. Dominated Interval-Guard BCE Soundness -/

/-- Abstract slice carrying a non-negative signed 64-bit length `slen` and element lookup. -/
structure Slice (α : Type) where
  slen : I64
  slen_nonneg : 0 ≤ slen.toInt
  elem : Nat → α

/-- Checked slice indexing (`fmx_idx_check`): returns `some (s.elem idx.toNat)` when
`0 ≤ idx.toInt < s.slen.toInt`, and `none` (deterministic `fermix_trap`) otherwise. -/
def checkedIndex {α : Type} (s : Slice α) (idx : I64) : Option α :=
  if 0 ≤ idx.toInt ∧ idx.toInt < s.slen.toInt then
    some (s.elem idx.toNat)
  else
    none

/-- Unchecked slice indexing after BCE elides `fmx_idx_check`. -/
def uncheckedIndex {α : Type} (s : Slice α) (idx : I64) : α :=
  s.elem idx.toNat

/-- Dominating loop guard for `for i in 0..n` accessing `slice[base + i]`. -/
def DominatedLoopGuard (base n slen : I64) : Prop :=
  BulkSliceGuard base n slen

/-- Negated early-exit guard (e.g. `if base < 0 || n < 0 || base > slen || n > slen - base { return; }`). -/
def EarlyExitRejects (base n slen : I64) : Bool :=
  decide (base.toInt < 0) ||
  decide (n.toInt < 0) ||
  decide (base.toInt > slen.toInt) ||
  decide (n.toInt > slen.toInt - base.toInt)

/-- Passing the negated early-exit check is logically equivalent to `DominatedLoopGuard`. -/
theorem early_exit_false_iff_dominated_guard (base n slen : I64) :
    EarlyExitRejects base n slen = false ↔ DominatedLoopGuard base n slen := by
  unfold EarlyExitRejects DominatedLoopGuard BulkSliceGuard
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Single-access observational equivalence: under `DominatedLoopGuard base n s.slen`,
every iteration `0 ≤ i < n` has `0 ≤ (base + i).toInt < s.slen.toInt` and
`checkedIndex s (base + i) = some (uncheckedIndex s (base + i))`. -/
theorem dominated_guard_bce_index_equiv {α : Type} (s : Slice α) (base n i : I64)
    (hguard : DominatedLoopGuard base n s.slen)
    (hi0 : 0 ≤ i.toInt) (hin : i.toInt < n.toInt) :
    0 ≤ (base + i).toInt ∧
    (base + i).toInt < s.slen.toInt ∧
    checkedIndex s (base + i) = some (uncheckedIndex s (base + i)) := by
  have ⟨_, _, _, hbody⟩ := bulk_slice_guard_overflow_free base n s.slen hguard
  have ⟨_, hge0, hlt⟩ := hbody i hi0 hin
  refine ⟨hge0, hlt, ?_⟩
  unfold checkedIndex uncheckedIndex
  simp only [hge0, hlt, and_self, ↓reduceIte]

/-- Checked `for i in 0..count` loop collecting `checkedIndex s (base + i)`. -/
def evalCheckedLoopAux {α : Type} (s : Slice α) (base : I64) (start : Nat) :
    Nat → Option (List α)
  | 0 => some []
  | rem + 1 =>
      match checkedIndex s (base + BitVec.ofNat 64 start) with
      | none => none
      | some v =>
          match evalCheckedLoopAux s base (start + 1) rem with
          | none => none
          | some vs => some (v :: vs)

/-- Unchecked `for i in 0..count` loop after BCE elides `fmx_idx_check`. -/
def evalUncheckedLoopAux {α : Type} (s : Slice α) (base : I64) (start : Nat) :
    Nat → List α
  | 0 => []
  | rem + 1 =>
      uncheckedIndex s (base + BitVec.ofNat 64 start) ::
        evalUncheckedLoopAux s base (start + 1) rem

/-- Top-level checked `for i in 0..n` slice traversal. -/
def evalCheckedLoop {α : Type} (s : Slice α) (base n : I64) : Option (List α) :=
  evalCheckedLoopAux s base 0 n.toNat

/-- Top-level BCE-elided `for i in 0..n` slice traversal. -/
def evalUncheckedLoop {α : Type} (s : Slice α) (base n : I64) : List α :=
  evalUncheckedLoopAux s base 0 n.toNat

private theorem ofNat_i64_toInt_of_lt (m : Nat) (hm : (m : Int) ≤ I64_MAX) :
    (BitVec.ofNat 64 m).toInt = (m : Int) := by
  have hlt : 2 * m < 2 ^ 64 := by
    simp only [I64_MAX] at hm
    omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hmod : m % 2 ^ 64 = m := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp [hlt]

private theorem dominated_guard_bce_loop_aux {α : Type} (s : Slice α) (base n : I64)
    (hguard : DominatedLoopGuard base n s.slen) :
    ∀ (rem start : Nat), ((start + rem : Nat) : Int) ≤ n.toInt →
      evalCheckedLoopAux s base start rem = some (evalUncheckedLoopAux s base start rem) := by
  intro rem
  induction rem with
  | zero =>
      intro start _
      rfl
  | succ rem ih =>
      intro start hbound
      have ⟨_, hnMax⟩ := i64_toInt_bounds n
      have hstartLeMax : (start : Int) ≤ I64_MAX := by omega
      have hiEq : (BitVec.ofNat 64 start).toInt = (start : Int) :=
        ofNat_i64_toInt_of_lt start hstartLeMax
      have ⟨_, _, hchk⟩ :=
        dominated_guard_bce_index_equiv s base n (BitVec.ofNat 64 start) hguard
          (by omega) (by omega)
      have hrec := ih (start + 1) (by omega)
      simp only [evalCheckedLoopAux, evalUncheckedLoopAux, hchk, hrec]

/-- Theorem 2 (Dominated Interval-Guard BCE Soundness):
Under `DominatedLoopGuard base n s.slen`, eliminating `fmx_idx_check` across the entire
`for i in 0..n` loop accessing `slice[base + i]` is observationally equivalent to checked indexing. -/
theorem dominated_guard_bce_loop_equiv {α : Type} (s : Slice α) (base n : I64)
    (hguard : DominatedLoopGuard base n s.slen) :
    evalCheckedLoop s base n = some (evalUncheckedLoop s base n) := by
  unfold evalCheckedLoop evalUncheckedLoop
  have hn0 : 0 ≤ n.toInt := hguard.2.1
  have hmsb : n.msb = false := by
    rw [BitVec.msb_eq_toInt]
    exact decide_eq_false (by omega)
  have hnatEq : (n.toNat : Int) = n.toInt := by
    rw [BitVec.msb_eq_toNat] at hmsb
    have hlt : 2 * n.toNat < 2 ^ 64 := by
      have : ¬ (2 ^ 63 ≤ n.toNat) := by simpa using hmsb
      omega
    rw [BitVec.toInt_eq_toNat_cond]
    simp [hlt]
  exact dominated_guard_bce_loop_aux s base n hguard n.toNat 0 (by omega)

/-- Corollary: passing the negated early-exit guard implies full loop BCE observational equivalence. -/
theorem early_exit_guard_implies_bce {α : Type} (s : Slice α) (base n : I64)
    (hpass : EarlyExitRejects base n s.slen = false) :
    evalCheckedLoop s base n = some (evalUncheckedLoop s base n) :=
  dominated_guard_bce_loop_equiv s base n ((early_exit_false_iff_dominated_guard base n s.slen).1 hpass)

/-! ## 3. Unified F-Core IR Backend Consistency -/

/-- A bounds-check-elimination proof record attached to an index operation in F-Core IR. -/
structure BceProof where
  id : Nat
  idxVar : VarId
  lenVar : VarId
  idxInterval : Interval.Interval
  lenInterval : Interval.Interval
  deriving DecidableEq, Repr

/-- Unified Stage-1 F-Core module carrying verified interval facts (`EmitLean.VarBound`) and
`BceProof` records consumed by both C23 codegen and Lean proof-obligation emission. -/
structure CoreModule where
  facts : List EmitLean.VarBound
  bceProofs : List BceProof
  deriving DecidableEq, Repr

/-- Decidable F-Core BCE checker shared by C23 codegen (`c23ElidesBoundsCheck`) and Lean emission:
verifies that the index and length intervals are registered in `m.facts`, that the index is
statically non-negative (`0 ≤ idxInterval.lo`), and that `Interval.evalCmp .lt` proves `idx < len`. -/
def fcoreCheckBceProof (m : CoreModule) (p : BceProof) : Bool :=
  decide (⟨p.idxVar, p.idxInterval⟩ ∈ m.facts) &&
  decide (⟨p.lenVar, p.lenInterval⟩ ∈ m.facts) &&
  (match p.idxInterval.lo with | some lo => decide (0 ≤ lo) | none => false) &&
  (Interval.evalCmp .lt p.idxInterval p.lenInterval == .proven)

/-- C23 backend bounds-check elision decision (elides `fmx_idx_check` iff F-Core accepts `p`). -/
def c23ElidesBoundsCheck (m : CoreModule) (p : BceProof) : Bool :=
  fcoreCheckBceProof m p

/-- Lean backend upper-bound safety obligation emitted from the same F-Core `CoreModule` and `BceProof`. -/
def emitBceUpperObligation (m : CoreModule) (p : BceProof) : EmitLean.ProofObligation :=
  { id := p.id
    schemaVersion := EmitLean.OBLIGATION_SCHEMA_VERSION
    hyps := m.facts
    op := .lt
    lhs := p.idxVar
    rhs := p.lenVar }

/-- Theorem 3 (Unified F-Core IR Backend Consistency):
Any `BceProof` accepted by `fcoreCheckBceProof` (and thus elided by C23 codegen) implies:
1. the corresponding `EmitLean` `ProofObligation` holds (`EmitLean.ObligationHolds`), and
2. for every runtime `BitVec 64` valuation consistent with `m.facts`, the index is strictly
   in-bounds (`0 ≤ (ρ p.idxVar).toInt < (ρ p.lenVar).toInt`). -/
theorem fcore_bce_implies_lean_obligation (m : CoreModule) (p : BceProof)
    (hacc : fcoreCheckBceProof m p = true) :
    EmitLean.ObligationHolds (emitBceUpperObligation m p) ∧
    ∀ ρ : VarId → I64, EmitLean.EnvSatisfies m.facts ρ →
      0 ≤ (ρ p.idxVar).toInt ∧ (ρ p.idxVar).toInt < (ρ p.lenVar).toInt := by
  unfold fcoreCheckBceProof at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hacc
  rcases hacc with ⟨⟨⟨hIdxMem, hLenMem⟩, hLoNonneg⟩, hProv⟩
  have hOb : EmitLean.ObligationHolds (emitBceUpperObligation m p) :=
    EmitLean.emit_lean_proven_implies_obligation_holds (ob := emitBceUpperObligation m p)
      hIdxMem hLenMem hProv
  refine ⟨hOb, ?_⟩
  intro ρ henv
  have hIdxCont : p.idxInterval.contains (ρ p.idxVar) := henv ⟨p.idxVar, p.idxInterval⟩ hIdxMem
  have hNonneg : 0 ≤ (ρ p.idxVar).toInt := by
    cases hlo : p.idxInterval.lo with
    | none => simp [hlo] at hLoNonneg
    | some lo =>
        simp [hlo] at hLoNonneg
        have h1 := hIdxCont.1
        simp [hlo] at h1
        omega
  have hLtBool : Interval.CmpOp.lt.evalConcrete (ρ p.idxVar) (ρ p.lenVar) = true :=
    hOb ρ henv
  have hLt : (ρ p.idxVar).toInt < (ρ p.lenVar).toInt := by
    simpa [Interval.CmpOp.evalConcrete] using hLtBool
  exact ⟨hNonneg, hLt⟩

/-- Module-level consistency: if every `BceProof` in `m.bceProofs` passes `fcoreCheckBceProof`,
then every emitted Lean upper-bound obligation in `m` holds and every elided C23 check is safe. -/
theorem fcore_module_all_bce_consistent (m : CoreModule)
    (hall : m.bceProofs.all (fcoreCheckBceProof m) = true) :
    ∀ p ∈ m.bceProofs,
      c23ElidesBoundsCheck m p = true ∧
      EmitLean.ObligationHolds (emitBceUpperObligation m p) ∧
      ∀ ρ : VarId → I64, EmitLean.EnvSatisfies m.facts ρ →
        0 ≤ (ρ p.idxVar).toInt ∧ (ρ p.idxVar).toInt < (ρ p.lenVar).toInt := by
  intro p hp
  have hacc : fcoreCheckBceProof m p = true := (List.all_eq_true.mp hall) p hp
  have ⟨hOb, hSafe⟩ := fcore_bce_implies_lean_obligation m p hacc
  exact ⟨hacc, hOb, hSafe⟩

/-! ## 4. Ghost / Observe Zero-Byte Proof Erasure Soundness -/

/-- Runtime store mapping runtime variables to values. -/
abbrev RStore := VarId → Int

/-- Ghost store mapping ghost proof variables to values (erased to 0 bytes at runtime). -/
abbrev GStore := VarId → Int

/-- Small imperative F-Core statement language with `ghostLet` and `observe` annotations.
By construction, `ghostLet` may read both runtime and ghost stores but only updates the ghost
store, while `observe` inspects state without mutating the runtime store. -/
inductive GStmt where
  | skip
  | assign (x : VarId) (rhs : RStore → Int)
  | ghostLet (gx : VarId) (rhs : RStore → GStore → Int)
  | observe (pred : RStore → GStore → Bool)
  | seq (s1 s2 : GStmt)
  | ite (cond : RStore → Bool) (s1 s2 : GStmt)
  | whileLoop (cond : RStore → Bool) (body : GStmt)

/-- Zero-byte proof erasure pass: replaces every `ghostLet` and `observe` with `skip`. -/
def eraseGhost : GStmt → GStmt
  | .skip => .skip
  | .assign x rhs => .assign x rhs
  | .ghostLet _ _ => .skip
  | .observe _ => .skip
  | .seq s1 s2 => .seq (eraseGhost s1) (eraseGhost s2)
  | .ite cond s1 s2 => .ite cond (eraseGhost s1) (eraseGhost s2)
  | .whileLoop cond body => .whileLoop cond (eraseGhost body)

/-- Predicate asserting a statement contains zero `ghostLet` or `observe` nodes. -/
def ghostFree : GStmt → Bool
  | .skip => true
  | .assign _ _ => true
  | .ghostLet _ _ => false
  | .observe _ => false
  | .seq s1 s2 => ghostFree s1 && ghostFree s2
  | .ite _ s1 s2 => ghostFree s1 && ghostFree s2
  | .whileLoop _ body => ghostFree body

/-- Full operational semantics with both runtime store `σ` and ghost store `γ`. -/
def evalGStmt : Nat → RStore → GStore → GStmt → Option (RStore × GStore)
  | 0, _, _, _ => none
  | _ + 1, σ, γ, .skip => some (σ, γ)
  | _ + 1, σ, γ, .assign x rhs => some (fun y => if y = x then rhs σ else σ y, γ)
  | _ + 1, σ, γ, .ghostLet gx rhs => some (σ, fun y => if y = gx then rhs σ γ else γ y)
  | _ + 1, σ, γ, .observe _ => some (σ, γ)
  | k + 1, σ, γ, .seq s1 s2 =>
      match evalGStmt k σ γ s1 with
      | none => none
      | some (σ1, γ1) => evalGStmt k σ1 γ1 s2
  | k + 1, σ, γ, .ite cond s1 s2 =>
      if cond σ then evalGStmt k σ γ s1 else evalGStmt k σ γ s2
  | k + 1, σ, γ, .whileLoop cond body =>
      if cond σ then
        match evalGStmt k σ γ body with
        | none => none
        | some (σ1, γ1) => evalGStmt k σ1 γ1 (.whileLoop cond body)
      else
        some (σ, γ)

/-- Zero-byte runtime operational semantics with no ghost store at all. -/
def evalRuntime : Nat → RStore → GStmt → Option RStore
  | 0, _, _ => none
  | _ + 1, σ, .skip => some σ
  | _ + 1, σ, .assign x rhs => some (fun y => if y = x then rhs σ else σ y)
  | _ + 1, σ, .ghostLet _ _ => some σ
  | _ + 1, σ, .observe _ => some σ
  | k + 1, σ, .seq s1 s2 =>
      match evalRuntime k σ s1 with
      | none => none
      | some σ1 => evalRuntime k σ1 s2
  | k + 1, σ, .ite cond s1 s2 =>
      if cond σ then evalRuntime k σ s1 else evalRuntime k σ s2
  | k + 1, σ, .whileLoop cond body =>
      if cond σ then
        match evalRuntime k σ body with
        | none => none
        | some σ1 => evalRuntime k σ1 (.whileLoop cond body)
      else
        some σ

/-- `eraseGhost` always produces a ghost-free statement. -/
theorem erase_ghost_is_ghost_free (s : GStmt) : ghostFree (eraseGhost s) = true := by
  induction s with
  | skip => rfl
  | assign _ _ => rfl
  | ghostLet _ _ => rfl
  | observe _ => rfl
  | seq _ _ ih1 ih2 => simp [eraseGhost, ghostFree, ih1, ih2]
  | ite _ _ _ ih1 ih2 => simp [eraseGhost, ghostFree, ih1, ih2]
  | whileLoop _ _ ih => simp [eraseGhost, ghostFree, ih]

/-- `eraseGhost` is idempotent. -/
theorem erase_ghost_idempotent (s : GStmt) : eraseGhost (eraseGhost s) = eraseGhost s := by
  induction s with
  | skip => rfl
  | assign _ _ => rfl
  | ghostLet _ _ => rfl
  | observe _ => rfl
  | seq _ _ ih1 ih2 => simp [eraseGhost, ih1, ih2]
  | ite _ _ _ ih1 ih2 => simp [eraseGhost, ih1, ih2]
  | whileLoop _ _ ih => simp [eraseGhost, ih]

/-- Theorem 4 (Ghost / Observe Zero-Byte Proof Erasure Soundness):
For every fuel bound `k`, statement `s`, runtime store `σ`, and ghost store `γ`,
erasing all `ghostLet` and `observe` annotations and executing on the 0-byte runtime machine
(`evalRuntime`) yields the exact same runtime state transition as full ghost execution (`evalGStmt`). -/
theorem ghost_erasure_zero_byte_sound :
    ∀ (k : Nat) (s : GStmt) (σ : RStore) (γ : GStore),
      (evalGStmt k σ γ s).map Prod.fst = evalRuntime k σ (eraseGhost s) := by
  intro k
  induction k with
  | zero =>
      intro s σ γ
      rfl
  | succ k ih =>
      intro s σ γ
      cases s with
      | skip => rfl
      | assign x rhs => rfl
      | ghostLet gx rhs => rfl
      | observe pred => rfl
      | seq s1 s2 =>
          simp only [evalGStmt, eraseGhost, evalRuntime]
          have h1 := ih s1 σ γ
          cases hres : evalGStmt k σ γ s1 with
          | none =>
              rw [hres] at h1
              simp only [Option.map_none] at h1
              rw [← h1]
              rfl
          | some p =>
              rcases p with ⟨σ1, γ1⟩
              rw [hres] at h1
              simp only [Option.map_some] at h1
              rw [← h1]
              exact ih s2 σ1 γ1
      | ite cond s1 s2 =>
          simp only [evalGStmt, eraseGhost, evalRuntime]
          by_cases hc : cond σ = true
          · simp only [hc, ↓reduceIte]
            exact ih s1 σ γ
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact ih s2 σ γ
      | whileLoop cond body =>
          simp only [evalGStmt, eraseGhost, evalRuntime]
          by_cases hc : cond σ = true
          · simp only [hc, ↓reduceIte]
            have h1 := ih body σ γ
            cases hres : evalGStmt k σ γ body with
            | none =>
                rw [hres] at h1
                simp only [Option.map_none] at h1
                rw [← h1]
                rfl
            | some p =>
                rcases p with ⟨σ1, γ1⟩
                rw [hres] at h1
                simp only [Option.map_some] at h1
                rw [← h1]
                exact ih (.whileLoop cond body) σ1 γ1
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            rfl

/-- Corollary: `eraseGhost` preserves `evalGStmt` runtime transitions independently of the ghost store. -/
theorem erase_ghost_preserves_evalGStmt (k : Nat) (s : GStmt) (σ : RStore) (γ1 γ2 : GStore) :
    (evalGStmt k σ γ1 s).map Prod.fst = (evalGStmt k σ γ2 (eraseGhost s)).map Prod.fst := by
  rw [ghost_erasure_zero_byte_sound k s σ γ1]
  rw [ghost_erasure_zero_byte_sound k (eraseGhost s) σ γ2]
  rw [erase_ghost_idempotent s]

/-! ## 5. Sub-`K` Window Bounds Equivalence (`fermix#643` & `fermix#701`) -/

/-- Exact underflow-free `≤` window equivalence on `Nat`:
when `k ≤ len`, `idx ≤ len - k` holds if and only if `idx + k ≤ len`. -/
theorem subK_le_window_iff {idx len k : Nat} (hk : k ≤ len) :
    idx ≤ len - k ↔ idx + k ≤ len := by
  omega

/-- Exact underflow-free `≤` window equivalence on `UInt64`:
when `k.toNat ≤ len.toNat`, subtraction `len - k` does not wrap around, so
`idx.toNat ≤ (len - k).toNat` holds if and only if `idx.toNat + k.toNat ≤ len.toNat`. -/
theorem subK_le_window_iff_u64 {idx len k : UInt64} (hk : k.toNat ≤ len.toNat) :
    idx.toNat ≤ (len - k).toNat ↔ idx.toNat + k.toNat ≤ len.toNat := by
  have hsub : (len - k).toNat = len.toNat - k.toNat :=
    UInt64.toNat_sub_of_le len k (UInt64.le_iff_toNat_le.mpr hk)
  rw [hsub]
  omega

/-- Exact underflow-free `<` window equivalence (`K + 1` window fact):
`k ≤ len` (NOT `k + 1 ≤ len`) is sufficient for `idx < len - k ↔ idx + (k + 1) ≤ len`,
including the exact boundary `len = k` where both sides are vacuous (`False`). -/
theorem subK_lt_window_iff {idx len k : Nat} (hk : k ≤ len) :
    idx < len - k ↔ idx + (k + 1) ≤ len := by
  omega

/-- Exact `UInt64` version of `subK_lt_window_iff` when `k.toNat ≤ len.toNat`. -/
theorem subK_lt_window_iff_u64 {idx len k : UInt64} (hk : k.toNat ≤ len.toNat) :
    idx.toNat < (len - k).toNat ↔ idx.toNat + (k.toNat + 1) ≤ len.toNat := by
  have hsub : (len - k).toNat = len.toNat - k.toNat :=
    UInt64.toNat_sub_of_le len k (UInt64.le_iff_toNat_le.mpr hk)
  rw [hsub]
  omega

/-- Exact boundary check when `len = k`: both sides of `subK_lt_window_iff` are vacuous. -/
theorem subK_lt_window_boundary_eq (idx len : Nat) :
    ¬ (idx < len - len) ∧ ¬ (idx + (len + 1) ≤ len) := by
  omega

/-- Offset-window elision soundness: under `k ≤ len` and `idx < len - k`,
every offset `idx + d` with `d ≤ k` is strictly in bounds (`idx + d < len`),
so `off`, `off + 1`, ..., `off + k` are all safe to access without bounds checks. -/
theorem subK_window_elides_offset {idx len k d : Nat}
    (hk : k ≤ len) (hidx : idx < len - k) (hd : d ≤ k) :
    idx + d < len := by
  omega

/-- Concrete `UInt64` counterexample justifying the mandatory `len ≥ k` guard:
when `len = 15 < k = 16` and `idx = 100`, wrapping subtraction yields
`len - k = 2^64 - 1`, so `idx ≤ len - k` falsely holds while `idx.toNat + k.toNat ≤ len.toNat` is false. -/
theorem subK_underflow_counterexample_u64 :
    let len : UInt64 := 15
    let k : UInt64 := 16
    let idx : UInt64 := 100
    len.toNat < k.toNat ∧
    idx ≤ len - k ∧
    ¬ (idx.toNat + k.toNat ≤ len.toNat) := by
  decide

end FermixFormal.FCoreBCE
