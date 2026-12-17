/-!
# `FermixFormal.SimdVec` — Radix-Agnostic `Simd[T, N]` & Capability Discharge (`fermix#167`)

Pure-kernel Lean 4 formalization of lane-count-agnostic `Simd[T, N]` vectors, power-of-two chunk
plus scalar-tail lowering, and `@cpu_has(Avx2)` capability discharge, with **zero floating-point
associativity axioms**:

1. **Radix-agnostic lane model (`SimdVec w n := Fin n → BitVec w`)**:
   - Supports any valid lane count `1 ≤ n ≤ 64`, including non-power-of-two binary/ternary widths
     (`n = 3, 5, 9, 12, 27`).
2. **Power-of-two chunk + scalar-tail partition (`pow2_chunk_plus_tail_partition`)**:
   - For any lane width `n` and chunk width `k > 0` (e.g. `k = 2, 4, 8, 16`), proves an exact
     bijection between `Fin n` and `ChunkTailIdx n k` (`n / k` full chunks of width `k` plus
     `n % k` scalar tail lanes).
3. **Exact lane-wise lowering equivalence (`chunk_tail_map_equiv`)**:
   - Proves that lowering unary and binary `BitVec w` operations (`add`, `sub`, `mul`, `xor`,
     `and`, `or`) to `pow2`-chunk + scalar-tail produces the **exact same `SimdVec w n`** as
     reference lane-wise semantics.
4. **Concrete kernel-checked witnesses for non-pow2 widths (`n = 3, 5, 9, 27`)**:
   - Machine-checked witnesses for `k = 4` and `k = 8`.
5. **Capability discharge soundness (`cpu_has_cap_discharge_sound`)**:
   - Proves that `if @cpu_has(Avx2) { thenBr } else { elseBr }` safely discharges `using(Avx2)`
     exclusively on `thenBr`, while leaving `elseBr` requiring zero AVX2 capability.
-/

namespace FermixFormal.SimdVec

/-! ## 1. Radix-Agnostic `SimdVec` Model -/

/-- Homogeneous `n`-lane SIMD vector of exact `w`-bit two's-complement bitvectors. -/
abbrev SimdVec (w n : Nat) := Fin n → BitVec w

/-- Valid constant-generic lane count bound (`1 ≤ n ≤ 64`). -/
def ValidLaneCount (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ 64

/-- Decidable check for valid lane count (`1 ≤ n ≤ 64`). -/
def validLaneCountBool (n : Nat) : Bool :=
  1 ≤ n && n ≤ 64

/-- Allowed power-of-two hardware vector block widths (`B ∈ {1, 2, 4, 8, 16, 32, 64}`). -/
def isPow2BlockWidth (k : Nat) : Bool :=
  k == 1 || k == 2 || k == 4 || k == 8 || k == 16 || k == 32 || k == 64

/-- Reference lane-wise unary operation on `SimdVec w n`. -/
def mapUnary {w n : Nat} (f : BitVec w → BitVec w) (v : SimdVec w n) : SimdVec w n :=
  fun i => f (v i)

/-- Reference lane-wise binary operation on `SimdVec w n`. -/
def mapBinary {w n : Nat} (f : BitVec w → BitVec w → BitVec w)
    (a b : SimdVec w n) : SimdVec w n :=
  fun i => f (a i) (b i)

/-- Reference lane-wise wrapping addition. -/
def vecAdd {w n : Nat} (a b : SimdVec w n) : SimdVec w n :=
  mapBinary (· + ·) a b

/-- Reference lane-wise wrapping subtraction. -/
def vecSub {w n : Nat} (a b : SimdVec w n) : SimdVec w n :=
  mapBinary (· - ·) a b

/-- Reference lane-wise wrapping multiplication. -/
def vecMul {w n : Nat} (a b : SimdVec w n) : SimdVec w n :=
  mapBinary (· * ·) a b

/-- Reference lane-wise bitwise XOR. -/
def vecXor {w n : Nat} (a b : SimdVec w n) : SimdVec w n :=
  mapBinary (· ^^^ ·) a b

/-- Reference lane-wise bitwise AND. -/
def vecAnd {w n : Nat} (a b : SimdVec w n) : SimdVec w n :=
  mapBinary (· &&& ·) a b

/-- Reference lane-wise bitwise OR. -/
def vecOr {w n : Nat} (a b : SimdVec w n) : SimdVec w n :=
  mapBinary (· ||| ·) a b

/-! ## 2. Power-of-Two Chunk + Scalar-Tail Partition -/

/-- Disjoint sum indexing `n / k` full chunks of width `k` plus `n % k` scalar tail lanes. -/
inductive ChunkTailIdx (n k : Nat) where
  | chunk (q : Fin (n / k)) (r : Fin k)
  | tail (t : Fin (n % k))
  deriving DecidableEq, Repr

private theorem mul_div_add_mod_eq (n k : Nat) : (n / k) * k + n % k = n := by
  have h := Nat.div_add_mod n k
  rw [Nat.mul_comm] at h
  exact h

/-- Map a flat lane index `i : Fin n` to either a chunk coordinate `(q, r)` or a tail index `t`. -/
def splitLane (n k : Nat) (hk : 0 < k) (i : Fin n) : ChunkTailIdx n k :=
  if h : i.val < (n / k) * k then
    have hq : i.val / k < n / k := by
      have hdiv : (n / k) * k = k * (n / k) := Nat.mul_comm _ _
      rw [hdiv] at h
      exact (Nat.div_lt_iff_lt_mul hk).2 (by rw [Nat.mul_comm]; exact h)
    .chunk ⟨i.val / k, hq⟩ ⟨i.val % k, Nat.mod_lt i.val hk⟩
  else
    have ht : i.val - (n / k) * k < n % k := by
      have hsum := mul_div_add_mod_eq n k
      omega
    .tail ⟨i.val - (n / k) * k, ht⟩

/-- Map a chunk coordinate `(q, r)` or tail index `t` back to its flat lane index in `Fin n`. -/
def joinLane (n k : Nat) (_hk : 0 < k) : ChunkTailIdx n k → Fin n
  | .chunk q r =>
    have hlt : q.val * k + r.val < n := by
      have hsum := mul_div_add_mod_eq n k
      have hq1 : q.val + 1 ≤ n / k := q.isLt
      have hmul : (q.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq1
      have hdist : (q.val + 1) * k = q.val * k + k := Nat.succ_mul q.val k
      omega
    ⟨q.val * k + r.val, hlt⟩
  | .tail t =>
    have hlt : (n / k) * k + t.val < n := by
      have hsum := mul_div_add_mod_eq n k
      omega
    ⟨(n / k) * k + t.val, hlt⟩

/-- Left inverse: `joinLane (splitLane i) = i`. -/
theorem joinLane_splitLane (n k : Nat) (hk : 0 < k) (i : Fin n) :
    joinLane n k hk (splitLane n k hk i) = i := by
  unfold splitLane
  split
  · next h =>
    apply Fin.ext
    simp only [joinLane]
    have hdm := Nat.div_add_mod i.val k
    rw [Nat.mul_comm] at hdm
    exact hdm
  · next h =>
    apply Fin.ext
    simp only [joinLane]
    omega

/-- Right inverse: `splitLane (joinLane idx) = idx`. -/
theorem splitLane_joinLane (n k : Nat) (hk : 0 < k) (idx : ChunkTailIdx n k) :
    splitLane n k hk (joinLane n k hk idx) = idx := by
  cases idx with
  | chunk q r =>
    have hlt : q.val * k + r.val < (n / k) * k := by
      have hq1 : q.val + 1 ≤ n / k := q.isLt
      have hmul : (q.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq1
      have hdist : (q.val + 1) * k = q.val * k + k := Nat.succ_mul q.val k
      omega
    simp only [splitLane, joinLane, hlt, ↓reduceDIte]
    have hdiv : (q.val * k + r.val) / k = q.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hmod : (q.val * k + r.val) % k = r.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  | tail t =>
    have hge : ¬((n / k) * k + t.val < (n / k) * k) := by omega
    simp only [splitLane, joinLane, hge, ↓reduceDIte]
    congr 1
    apply Fin.ext
    simp

/-- **Power-of-Two Chunk + Scalar-Tail Partition Bijection**:
For any lane count `n` and chunk width `k > 0`, `splitLane` and `joinLane` form a bijection
between `Fin n` and `ChunkTailIdx n k`, with exact lane-count conservation
`(n / k) * k + n % k = n`. -/
theorem pow2_chunk_plus_tail_partition (n k : Nat) (hk : 0 < k) :
    (∀ i : Fin n, joinLane n k hk (splitLane n k hk i) = i) ∧
    (∀ idx : ChunkTailIdx n k, splitLane n k hk (joinLane n k hk idx) = idx) ∧
    (n / k) * k + n % k = n :=
  ⟨joinLane_splitLane n k hk, splitLane_joinLane n k hk, mul_div_add_mod_eq n k⟩

/-! ## 3. Chunk + Tail Lowering & Exact Equivalence -/

/-- Lowered representation of `SimdVec w n` as `n / k` full chunks of width `k`
plus a scalar tail of width `n % k`. -/
structure ChunkTailVec (w n k : Nat) where
  chunks : Fin (n / k) → SimdVec w k
  tail : SimdVec w (n % k)

/-- Lower a flat `SimdVec w n` into `n / k` full chunks + `n % k` scalar tail lanes. -/
def lowerToChunkTail {w n k : Nat} (hk : 0 < k) (v : SimdVec w n) : ChunkTailVec w n k :=
  { chunks := fun q r => v (joinLane n k hk (.chunk q r))
  , tail := fun t => v (joinLane n k hk (.tail t)) }

/-- Reassemble a `ChunkTailVec w n k` back into a flat `SimdVec w n`. -/
def reassembleFromChunkTail {w n k : Nat} (hk : 0 < k) (ct : ChunkTailVec w n k) : SimdVec w n :=
  fun i =>
    match splitLane n k hk i with
    | .chunk q r => ct.chunks q r
    | .tail t => ct.tail t

/-- Apply a unary lane operation to each full chunk and each scalar tail lane. -/
def chunkTailMapUnary {w n k : Nat} (f : BitVec w → BitVec w)
    (ct : ChunkTailVec w n k) : ChunkTailVec w n k :=
  { chunks := fun q => mapUnary f (ct.chunks q)
  , tail := mapUnary f ct.tail }

/-- Apply a binary lane operation to each full chunk and each scalar tail lane. -/
def chunkTailMapBinary {w n k : Nat} (f : BitVec w → BitVec w → BitVec w)
    (a b : ChunkTailVec w n k) : ChunkTailVec w n k :=
  { chunks := fun q => mapBinary f (a.chunks q) (b.chunks q)
  , tail := mapBinary f a.tail b.tail }

/-- Lowering followed by reassembly is the exact identity on `SimdVec w n`. -/
theorem reassemble_lower_id {w n k : Nat} (hk : 0 < k) (v : SimdVec w n) :
    reassembleFromChunkTail hk (lowerToChunkTail hk v) = v := by
  funext i
  simp only [reassembleFromChunkTail, lowerToChunkTail]
  have hinv := joinLane_splitLane n k hk i
  cases h : splitLane n k hk i with
  | chunk q r =>
    rw [h] at hinv
    simp [hinv]
  | tail t =>
    rw [h] at hinv
    simp [hinv]

/-- **Unary Chunk+Tail Lowering Equivalence**: Lowering a unary `BitVec w` operation to
`pow2`-chunks + scalar-tail produces the exact same `SimdVec w n` as reference lane-wise semantics. -/
theorem chunk_tail_map_unary_equiv {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w) (v : SimdVec w n) :
    reassembleFromChunkTail hk (chunkTailMapUnary f (lowerToChunkTail hk v)) = mapUnary f v := by
  funext i
  simp only [reassembleFromChunkTail, chunkTailMapUnary, lowerToChunkTail, mapUnary]
  have hinv := joinLane_splitLane n k hk i
  cases h : splitLane n k hk i with
  | chunk q r =>
    rw [h] at hinv
    simp [hinv]
  | tail t =>
    rw [h] at hinv
    simp [hinv]

/-- **Binary Chunk+Tail Lowering Equivalence**: Lowering any binary `BitVec w` operation
(`add`, `sub`, `mul`, `xor`, `and`, `or`) to `pow2`-chunks + scalar-tail produces the exact same
`SimdVec w n` as reference lane-wise semantics. -/
theorem chunk_tail_map_equiv {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    reassembleFromChunkTail hk
      (chunkTailMapBinary f (lowerToChunkTail hk a) (lowerToChunkTail hk b)) =
    mapBinary f a b := by
  funext i
  simp only [reassembleFromChunkTail, chunkTailMapBinary, lowerToChunkTail, mapBinary]
  have hinv := joinLane_splitLane n k hk i
  cases h : splitLane n k hk i with
  | chunk q r =>
    rw [h] at hinv
    simp [hinv]
  | tail t =>
    rw [h] at hinv
    simp [hinv]

/-- Exact chunk+tail equivalence specialized to all six core integer/bitwise SIMD ops
(`add`, `sub`, `mul`, `xor`, `and`, `or`). -/
theorem chunk_tail_core_ops_equiv {w n k : Nat} (hk : 0 < k) (a b : SimdVec w n) :
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· + ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecAdd a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· - ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecSub a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· * ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecMul a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· ^^^ ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecXor a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· &&& ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecAnd a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· ||| ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecOr a b) :=
  ⟨ chunk_tail_map_equiv hk (· + ·) a b
  , chunk_tail_map_equiv hk (· - ·) a b
  , chunk_tail_map_equiv hk (· * ·) a b
  , chunk_tail_map_equiv hk (· ^^^ ·) a b
  , chunk_tail_map_equiv hk (· &&& ·) a b
  , chunk_tail_map_equiv hk (· ||| ·) a b ⟩

/-! ## 4. Concrete Non-Pow2 Kernel-Checked Witnesses (`n = 3, 5, 9, 27`) -/

/-- Helper to materialize a `SimdVec w n` as a concrete list of length `n` for kernel checking. -/
def toList {w n : Nat} (v : SimdVec w n) : List (BitVec w) :=
  List.ofFn v

/-- Concrete kernel-checked partition witnesses for non-power-of-two ternary/mixed widths
(`n = 3, 5, 9, 27`) under chunk widths `k = 4` and `k = 8`. -/
theorem non_pow2_partition_counts_witness :
    (validLaneCountBool 3 = true ∧ 3 / 4 = 0 ∧ 3 % 4 = 3) ∧
    (validLaneCountBool 5 = true ∧ 5 / 4 = 1 ∧ 5 % 4 = 1) ∧
    (validLaneCountBool 9 = true ∧ 9 / 4 = 2 ∧ 9 % 4 = 1 ∧ 9 / 8 = 1 ∧ 9 % 8 = 1) ∧
    (validLaneCountBool 27 = true ∧ 27 / 4 = 6 ∧ 27 % 4 = 3 ∧ 27 / 8 = 3 ∧ 27 % 8 = 3) := by
  decide

/-- Concrete kernel-checked vector-addition witness for `n = 3` (`k = 4`: 0 chunks + 3 tail). -/
theorem non_pow2_vec3_k4_witness :
    let a : SimdVec 32 3 := fun i => BitVec.ofNat 32 (i.val + 1)
    let b : SimdVec 32 3 := fun i => BitVec.ofNat 32 (10 * (i.val + 1))
    toList (reassembleFromChunkTail (k := 4) (by decide)
      (chunkTailMapBinary (· + ·)
        (lowerToChunkTail (k := 4) (by decide) a)
        (lowerToChunkTail (k := 4) (by decide) b))) =
    toList (vecAdd a b) := by
  decide

/-- Concrete kernel-checked vector-addition witness for `n = 5` (`k = 4`: 1 chunk + 1 tail). -/
theorem non_pow2_vec5_k4_witness :
    let a : SimdVec 32 5 := fun i => BitVec.ofNat 32 (2 * i.val + 1)
    let b : SimdVec 32 5 := fun i => BitVec.ofNat 32 (3 * i.val + 7)
    toList (reassembleFromChunkTail (k := 4) (by decide)
      (chunkTailMapBinary (· + ·)
        (lowerToChunkTail (k := 4) (by decide) a)
        (lowerToChunkTail (k := 4) (by decide) b))) =
    toList (vecAdd a b) := by
  decide

/-- Concrete kernel-checked vector-XOR witness for `n = 9` (`k = 8`: 1 chunk + 1 tail). -/
theorem non_pow2_vec9_k8_witness :
    let a : SimdVec 32 9 := fun i => BitVec.ofNat 32 (i.val * 17 + 3)
    let b : SimdVec 32 9 := fun i => BitVec.ofNat 32 (i.val * 5 + 11)
    toList (reassembleFromChunkTail (k := 8) (by decide)
      (chunkTailMapBinary (· ^^^ ·)
        (lowerToChunkTail (k := 8) (by decide) a)
        (lowerToChunkTail (k := 8) (by decide) b))) =
    toList (vecXor a b) := by
  decide

/-- Concrete kernel-checked vector-addition witness for ternary `n = 27` (`k = 8`: 3 chunks + 3 tail). -/
theorem non_pow2_vec27_k8_witness :
    let a : SimdVec 32 27 := fun i => BitVec.ofNat 32 (i.val + 100)
    let b : SimdVec 32 27 := fun i => BitVec.ofNat 32 (2 * i.val + 5)
    toList (reassembleFromChunkTail (k := 8) (by decide)
      (chunkTailMapBinary (· + ·)
        (lowerToChunkTail (k := 8) (by decide) a)
        (lowerToChunkTail (k := 8) (by decide) b))) =
    toList (vecAdd a b) := by
  decide

/-! ## 5. Capability Discharge Soundness (`using(Avx2)` + `if @cpu_has(Avx2)`) -/

/-- Minimal statement calculus for SIMD capability checking and `@cpu_has(Avx2)` dispatch. -/
inductive SimdStmt where
  | scalarOp
  | avx2Op
  | seq (s1 s2 : SimdStmt)
  | ifCpuHasAvx2 (thenBr elseBr : SimdStmt)
  deriving DecidableEq, Repr

/-- Static capability checker: returns `true` iff `s` requires caller-provided `using(Avx2)`.
`if @cpu_has(Avx2) { thenBr } else { elseBr }` discharges `Avx2` on `thenBr` only;
`elseBr` is NOT granted `Avx2`. -/
def requiresAvx2 : SimdStmt → Bool
  | .scalarOp => false
  | .avx2Op => true
  | .seq s1 s2 => requiresAvx2 s1 || requiresAvx2 s2
  | .ifCpuHasAvx2 _thenBr elseBr => requiresAvx2 elseBr

/-- Runtime safety semantics on hardware with `hwHasAvx2 : Bool`:
returns `true` iff no `avx2Op` is ever executed when `hwHasAvx2 = false`. -/
def execSafe (hwHasAvx2 : Bool) : SimdStmt → Bool
  | .scalarOp => true
  | .avx2Op => hwHasAvx2
  | .seq s1 s2 => execSafe hwHasAvx2 s1 && execSafe hwHasAvx2 s2
  | .ifCpuHasAvx2 thenBr elseBr =>
    if hwHasAvx2 then execSafe true thenBr else execSafe false elseBr

/-- Any statement is always safe to execute when hardware supports AVX2. -/
theorem execSafe_true (s : SimdStmt) : execSafe true s = true := by
  induction s with
  | scalarOp => rfl
  | avx2Op => rfl
  | seq s1 s2 ih1 ih2 => simp [execSafe, ih1, ih2]
  | ifCpuHasAvx2 t _ iht _ => simp [execSafe, iht]

/-- **Capability Discharge Soundness (`using(Avx2)` + `@cpu_has(Avx2)`)**:
1. If a statement satisfies `requiresAvx2 s = false` (or caller holds `hwHasAvx2 = true`),
   then `execSafe hwHasAvx2 s = true` on any hardware.
2. For `if @cpu_has(Avx2) { thenBr } else { elseBr }`, the `thenBr` may freely use AVX2
   instructions while the whole statement requires zero external `using(Avx2)` whenever
   `requiresAvx2 elseBr = false`, and executes safely on both AVX2 and non-AVX2 CPUs. -/
theorem cpu_has_cap_discharge_sound (s : SimdStmt) (hwHasAvx2 : Bool)
    (hcap : requiresAvx2 s = true → hwHasAvx2 = true) :
    execSafe hwHasAvx2 s = true := by
  induction s with
  | scalarOp => rfl
  | avx2Op =>
    simp only [execSafe]
    exact hcap rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [execSafe, Bool.and_eq_true]
    constructor
    · exact ih1 (fun h1 => hcap (by simp [requiresAvx2, h1]))
    · exact ih2 (fun h2 => hcap (by simp [requiresAvx2, h2]))
  | ifCpuHasAvx2 thenBr elseBr _ ihe =>
    simp only [execSafe]
    cases hwHasAvx2 with
    | true =>
      simp [execSafe_true]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihe (fun he => hcap (by simp [requiresAvx2, he]))

/-- **Branch-Specific Discharge Corollary**: `if @cpu_has(Avx2) { thenBr } else { elseBr }`
with an AVX2-free fallback (`requiresAvx2 elseBr = false`) requires zero external `using(Avx2)`
and is safe on every CPU (`hwHasAvx2 = true` or `false`), regardless of AVX2 usage in `thenBr`. -/
theorem if_cpu_has_avx2_discharges_then_branch (thenBr elseBr : SimdStmt)
    (helse : requiresAvx2 elseBr = false) :
    requiresAvx2 (.ifCpuHasAvx2 thenBr elseBr) = false ∧
    ∀ hwHasAvx2 : Bool, execSafe hwHasAvx2 (.ifCpuHasAvx2 thenBr elseBr) = true := by
  refine ⟨by simp [requiresAvx2, helse], ?_⟩
  intro hw
  exact cpu_has_cap_discharge_sound (.ifCpuHasAvx2 thenBr elseBr) hw (by simp [requiresAvx2, helse])

/-- **Negative Witness**: Placing `avx2Op` in the `else` branch of `if @cpu_has(Avx2)` is NOT
discharged (`requiresAvx2 = true`) and traps on non-AVX2 hardware (`execSafe false = false`). -/
theorem else_branch_avx2_not_discharged_witness :
    let bad := SimdStmt.ifCpuHasAvx2 .scalarOp .avx2Op
    requiresAvx2 bad = true ∧ execSafe false bad = false := by
  decide

/-! ## 6. Scalar Broadcast (`splat`) and Integer `reduce_add` over Chunk+Tail Lowering -/

/-- Broadcast a scalar across all `n` lanes (`splat`). -/
def splat {w n : Nat} (x : BitVec w) : SimdVec w n :=
  fun _ => x

/-- Broadcast scalar multiplication: multiply every lane of `v` by scalar `x`. -/
def splatMul {w n : Nat} (x : BitVec w) (v : SimdVec w n) : SimdVec w n :=
  fun i => x * v i

/-- Chunk+tail representation of a broadcast scalar: every chunk and the scalar tail are
all-lane `splat x`. -/
def chunkTailSplat {w n k : Nat} (x : BitVec w) : ChunkTailVec w n k :=
  { chunks := fun _ => splat x, tail := splat x }

theorem lowerToChunkTail_splat {w n k : Nat} (hk : 0 < k) (x : BitVec w) :
    lowerToChunkTail (n := n) hk (splat x) = chunkTailSplat (n := n) x := by
  unfold lowerToChunkTail chunkTailSplat splat
  rfl

theorem reassemble_chunkTailSplat {w n k : Nat} (hk : 0 < k) (x : BitVec w) :
    reassembleFromChunkTail hk (chunkTailSplat (w := w) (n := n) (k := k) x) = splat x := by
  rw [← lowerToChunkTail_splat hk x]
  exact reassemble_lower_id hk (splat x)

/-- **Broadcast Multiply Chunk+Tail Equivalence**: lowering a scalar broadcast multiply to
power-of-two chunks plus scalar tail produces the exact same `SimdVec w n` as logical
lane-wise scalar multiplication by `x`. -/
theorem chunk_tail_splat_mul_equiv {w n k : Nat} (hk : 0 < k) (x : BitVec w)
    (v : SimdVec w n) :
    reassembleFromChunkTail hk
      (chunkTailMapBinary (fun a b => a * b)
        (chunkTailSplat x) (lowerToChunkTail hk v)) = splatMul x v := by
  rw [← lowerToChunkTail_splat hk x]
  rw [chunk_tail_map_equiv hk (fun a b => a * b) (splat x) v]
  rfl

/-- Left-to-right indexed sum of a sequence of `w`-bit words. -/
def sumRange {w : Nat} (f : Nat → BitVec w) : Nat → BitVec w
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Sum of `len` consecutive values starting at `start`. -/
def sumFrom {w : Nat} (f : Nat → BitVec w) (start len : Nat) : BitVec w :=
  sumRange (fun i => f (start + i)) len

theorem sumRange_congr {w : Nat} {f g : Nat → BitVec w} (n : Nat)
    (h : ∀ i < n, f i = g i) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFrom_zero {w : Nat} (f : Nat → BitVec w) (n : Nat) :
    sumFrom f 0 n = sumRange f n := by
  unfold sumFrom
  apply sumRange_congr
  intro i _
  simp [Nat.zero_add]

theorem sumRange_add {w : Nat} (f : Nat → BitVec w) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumFrom f a b := by
  induction b generalizing a with
  | zero => simp [sumRange, sumFrom, BitVec.add_zero]
  | succ b ih =>
    rw [Nat.add_succ, sumRange, ih a, BitVec.add_assoc]
    congr 1

theorem sumFrom_add {w : Nat} (f : Nat → BitVec w) (start b c : Nat) :
    sumFrom f start (b + c) = sumFrom f start b + sumFrom f (start + b) c := by
  unfold sumFrom
  rw [sumRange_add]
  congr 1
  apply sumRange_congr
  intro i _
  rw [Nat.add_assoc]

theorem sumRange_chunks {w : Nat} (f : Nat → BitVec w) (k Q : Nat) :
    sumRange (fun q => sumFrom f (q * k) k) Q = sumFrom f 0 (Q * k) := by
  induction Q with
  | zero => simp [sumRange, sumFrom]
  | succ Q ih =>
    simp only [sumRange]
    rw [ih]
    have h := sumFrom_add f 0 (Q * k) k
    rw [Nat.zero_add] at h
    rw [Nat.succ_mul]
    exact h.symm

/-- Total order sum of all lanes of a `SimdVec` (pure logical `N`-lane `reduce_add`). -/
def reduceAdd {w n : Nat} (v : SimdVec w n) : BitVec w :=
  sumRange (fun i => if h : i < n then v ⟨i, h⟩ else 0) n

/-- Chunk+tail integer `reduce_add`: sum every full chunk lane, accumulate the chunk totals,
then add the scalar-tail lanes. -/
def chunkTailReduceAdd {w n k : Nat} (ct : ChunkTailVec w n k) : BitVec w :=
  sumRange (fun q => if h : q < n / k then reduceAdd (ct.chunks ⟨q, h⟩) else 0) (n / k)
  + reduceAdd ct.tail

private theorem lower_chunk_lane {w n k : Nat} (hk : 0 < k) (v : SimdVec w n)
    (q : Fin (n / k)) (r : Fin k) :
    ((lowerToChunkTail (w := w) hk v).chunks q) r
      = v ⟨q.val * k + r.val, by
          have hq : q.val + 1 ≤ n / k := q.isLt
          have hmul : (q.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq
          have hle : (n / k) * k ≤ n := Nat.div_mul_le_self n k
          have hdist : (q.val + 1) * k = q.val * k + k := Nat.succ_mul q.val k
          omega⟩ := by
  simp [lowerToChunkTail, joinLane]

private theorem lower_tail_lane {w n k : Nat} (hk : 0 < k) (v : SimdVec w n)
    (t : Fin (n % k)) :
    (lowerToChunkTail (w := w) hk v).tail t
      = v ⟨(n / k) * k + t.val, by
          have hsum : (n / k) * k + n % k = n := mul_div_add_mod_eq n k
          omega⟩ := by
  simp [lowerToChunkTail, joinLane]

private theorem sumFrom_lower_chunk {w n k : Nat} (hk : 0 < k) (v : SimdVec w n)
    (q : Fin (n / k)) :
    reduceAdd ((lowerToChunkTail (w := w) hk v).chunks q) =
      sumFrom (fun i => if h : i < n then v ⟨i, h⟩ else 0) (q.val * k) k := by
  unfold reduceAdd sumFrom
  apply sumRange_congr
  intro r hr
  have hr' : r < k := hr
  have hq : q.val + 1 ≤ n / k := q.isLt
  have hmul : (q.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq
  have hle : (n / k) * k ≤ n := Nat.div_mul_le_self n k
  have hdist : (q.val + 1) * k = q.val * k + k := Nat.succ_mul q.val k
  have hlt : q.val * k + r < n := by omega
  have h2 : (fun i => if h : i < n then v ⟨i, h⟩ else 0) (q.val * k + r)
      = v ⟨q.val * k + r, hlt⟩ := by simp [hlt]
  rw [h2]
  simp only [hr', ↓reduceDIte]
  simpa using lower_chunk_lane hk v q ⟨r, hr'⟩

private theorem sumFrom_lower_tail {w n k : Nat} (hk : 0 < k) (v : SimdVec w n) :
    reduceAdd ((lowerToChunkTail (w := w) hk v).tail) =
      sumFrom (fun i => if h : i < n then v ⟨i, h⟩ else 0) ((n / k) * k) (n % k) := by
  unfold reduceAdd sumFrom
  apply sumRange_congr
  intro t ht
  have ht' : t < n % k := ht
  have hsum : (n / k) * k + n % k = n := mul_div_add_mod_eq n k
  have hlt : (n / k) * k + t < n := by omega
  have h2 : (fun i => if h : i < n then v ⟨i, h⟩ else 0) ((n / k) * k + t)
      = v ⟨(n / k) * k + t, hlt⟩ := by simp [hlt]
  rw [h2]
  simp only [ht', ↓reduceDIte]
  simpa using lower_tail_lane hk v ⟨t, ht'⟩

/-- **Integer `reduce_add` Chunk+Tail Equivalence**: for any lane count `n` and chunk width
`k > 0` (including non-power-of-two `n`), lowering to `n / k` power-of-two chunks plus the
`n % k` scalar tail and reducing each chunk then summing preserves the pure logical `N`-lane
integer sum exactly. -/
theorem chunkTailReduceAdd_lower {w n k : Nat} (hk : 0 < k) (v : SimdVec w n) :
    chunkTailReduceAdd (lowerToChunkTail hk v) = reduceAdd v := by
  let f : Nat → BitVec w := fun i => if h : i < n then v ⟨i, h⟩ else 0
  have hchunks :
      sumRange (fun q => if h : q < n / k then
          reduceAdd ((lowerToChunkTail (w := w) hk v).chunks ⟨q, h⟩) else 0) (n / k)
        = sumFrom f 0 ((n / k) * k) := by
    rw [← sumRange_chunks f k (n / k)]
    apply sumRange_congr
    intro q hq
    simp only [hq, ↓reduceDIte]
    exact sumFrom_lower_chunk hk v ⟨q, hq⟩
  have htail : reduceAdd ((lowerToChunkTail (w := w) hk v).tail)
      = sumFrom f ((n / k) * k) (n % k) :=
    sumFrom_lower_tail hk v
  unfold chunkTailReduceAdd
  rw [hchunks, htail]
  have hsplit := sumFrom_add f 0 ((n / k) * k) (n % k)
  rw [Nat.zero_add] at hsplit
  rw [← hsplit]
  have hsum : (n / k) * k + n % k = n := by
    have h := Nat.div_add_mod n k
    rw [Nat.mul_comm] at h
    exact h
  rw [hsum]
  unfold reduceAdd
  exact sumFrom_zero f n

end FermixFormal.SimdVec
