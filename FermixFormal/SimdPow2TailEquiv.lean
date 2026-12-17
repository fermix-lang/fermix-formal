import FermixFormal.SimdVec
import FermixFormal.FCoreV2

/-!
# `FermixFormal.SimdPow2TailEquiv` — Maximal Power-of-Two Chunk + Scalar-Tail Equivalence
and Complete `E6002` ABI Boundary Rejection

This module extends `FermixFormal.SimdVec` in two directions:

1. **Maximal power-of-two chunk selection for every valid width `1 ≤ N ≤ 64`**
   (`maxPow2BlockWidth`, `maxPow2BlockWidth_legal`, `maxPow2BlockWidth_pos_and_le`,
   `maxPow2BlockWidth_greatest`):
   - Picks the largest hardware vector block width in `{1, 2, 4, 8, 16, 32, 64}` that does
     not exceed `N`, including non-power-of-two widths `3, 5, 7, 13, 31`.
   - Proves the resulting `n / k` full chunk count and `n % k` scalar-tail lane count conserve
     all lanes exactly, and that the lowered chunk+scalar-tail program is bit-identical to the
     element-wise scalar loop for unary and binary operations over all six core SIMD ops.
2. **Completeness of `E6002` rejection at ABI boundaries** (`e6002_fn_abi_iff_violation`,
   `e6002_resilient_field_iff_violation`, `e6002_rejects_all_byval_simd_violations`,
   `e6002_ok_implies_no_violation`):
   - `checkFnSimdAbi` returns `.err e6002Code` **iff** a by-value `Simd[T, N]` parameter or
     return crosses an `@export("C")` / `extern "C"` boundary, and returns `.ok` only when no
     such violation exists.
   - `checkResilientFieldSimdAbi` returns `.err e6002Code` **iff** a `resilient struct`
     embeds `Simd[T, N]` by value.
-/

namespace FermixFormal.SimdPow2TailEquiv

open FermixFormal.SimdVec
open FermixFormal.FCoreV2 (TypeEntry ParamEntry FnSigEntry TyFlags ParamMode AbiFlags
  AbiCheckResult checkFnSimdAbi checkResilientFieldSimdAbi e6002Code isSimdType
  hasByValSimdParam sliceParams isByValParamMode)

/-! ## 1. Maximal Power-of-Two Vector Block Width -/

/-- Largest legal power-of-two hardware block width in `{1,2,4,8,16,32,64}` not exceeding `n`. -/
def maxPow2BlockWidth (n : Nat) : Nat :=
  if n ≥ 64 then 64 else if n ≥ 32 then 32 else if n ≥ 16 then 16 else
  if n ≥ 8 then 8 else if n ≥ 4 then 4 else if n ≥ 2 then 2 else 1

/-- The selected maximum block width is always a legal power-of-two hardware width. -/
theorem maxPow2BlockWidth_legal (n : Nat) :
    isPow2BlockWidth (maxPow2BlockWidth n) = true := by
  unfold maxPow2BlockWidth
  repeat' split
  all_goals simp [isPow2BlockWidth]

/-- For every valid lane count `1 ≤ n ≤ 64`, the maximal power-of-two block width is strictly
positive and never exceeds `n`. -/
theorem maxPow2BlockWidth_pos_and_le (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    0 < maxPow2BlockWidth n ∧ maxPow2BlockWidth n ≤ n := by
  unfold maxPow2BlockWidth
  repeat' split
  all_goals omega

/-- Maximality: every legal power-of-two block width `k ≤ n` is at most
`maxPow2BlockWidth n`. -/
theorem maxPow2BlockWidth_greatest (n k : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (hk : isPow2BlockWidth k = true) (hkn : k ≤ n) :
    k ≤ maxPow2BlockWidth n := by
  unfold maxPow2BlockWidth
  repeat' split
  all_goals (simp [isPow2BlockWidth] at hk; omega)

/-- Exact lane conservation for the maximal chunk + scalar-tail split. -/
theorem max_pow2_split_conserves_lanes (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    (n / maxPow2BlockWidth n) * maxPow2BlockWidth n +
      n % maxPow2BlockWidth n = n := by
  have hk : 0 < maxPow2BlockWidth n := (maxPow2BlockWidth_pos_and_le n h1 h2).1
  exact (pow2_chunk_plus_tail_partition n (maxPow2BlockWidth n) hk).2.2

/-! ## 2. Element-Wise Scalar Loop Reference Semantics -/

/-- Reference element-wise scalar loop for a unary operation. -/
def scalarLoopUnary {w n : Nat} (f : BitVec w → BitVec w) (v : SimdVec w n) : SimdVec w n :=
  fun i => f (v i)

/-- Reference element-wise scalar loop for a binary operation. -/
def scalarLoopBinary {w n : Nat} (f : BitVec w → BitVec w → BitVec w)
    (a b : SimdVec w n) : SimdVec w n :=
  fun i => f (a i) (b i)

theorem scalarLoopUnary_eq_mapUnary {w n : Nat} (f : BitVec w → BitVec w)
    (v : SimdVec w n) : scalarLoopUnary f v = mapUnary f v := rfl

theorem scalarLoopBinary_eq_mapBinary {w n : Nat}
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    scalarLoopBinary f a b = mapBinary f a b := rfl

/-- Explicit list-based scalar reduction loop matching an element-wise scalar `for` loop. -/
def scalarListLoopUnary {w : Nat} (f : BitVec w → BitVec w) :
    List (BitVec w) → List (BitVec w)
  | [] => []
  | x :: xs => f x :: scalarListLoopUnary f xs

/-- Explicit list-based scalar loop for a binary operation. -/
def scalarListLoopBinary {w : Nat} (f : BitVec w → BitVec w → BitVec w) :
    List (BitVec w) → List (BitVec w) → List (BitVec w)
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => f x y :: scalarListLoopBinary f xs ys

theorem scalarListLoopUnary_eq_map {w : Nat} (f : BitVec w → BitVec w)
    (xs : List (BitVec w)) :
    scalarListLoopUnary f xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scalarListLoopUnary, ih]

theorem scalarListLoopBinary_eq_zipWith {w : Nat} (f : BitVec w → BitVec w → BitVec w)
    (xs ys : List (BitVec w)) :
    scalarListLoopBinary f xs ys = List.zipWith f xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [scalarListLoopBinary, ih]

/-! ## 3. Maximal-Chunk + Scalar-Tail Equivalence -/

/-- **Unary Maximal Power-of-Two Chunk + Scalar-Tail Lowering Equivalence**:
For every valid lane count `1 ≤ n ≤ 64` (including non-power-of-two widths `3, 5, 7, 13, 31`),
lowering a unary operation into `n / k` chunks of maximal power-of-two width `k = maxPow2BlockWidth n`
plus `n % k` scalar tail lanes, then reassembling, equals the element-wise scalar loop. -/
theorem max_pow2_chunk_tail_unary_equiv {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (f : BitVec w → BitVec w) (v : SimdVec w n) :
    reassembleFromChunkTail (maxPow2BlockWidth_pos_and_le n h1 h2).1
      (chunkTailMapUnary f (lowerToChunkTail (k := maxPow2BlockWidth n)
        (maxPow2BlockWidth_pos_and_le n h1 h2).1 v)) =
      scalarLoopUnary f v := by
  have hk : 0 < maxPow2BlockWidth n := (maxPow2BlockWidth_pos_and_le n h1 h2).1
  exact (chunk_tail_map_unary_equiv hk f v).trans rfl

/-- **Binary Maximal Power-of-Two Chunk + Scalar-Tail Lowering Equivalence**:
For every valid lane count `1 ≤ n ≤ 64`, lowering any binary operation into the maximal
power-of-two chunk width plus scalar tail equals the element-wise scalar loop. -/
theorem max_pow2_chunk_tail_binary_equiv {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    reassembleFromChunkTail (maxPow2BlockWidth_pos_and_le n h1 h2).1
      (chunkTailMapBinary f
        (lowerToChunkTail (k := maxPow2BlockWidth n)
          (maxPow2BlockWidth_pos_and_le n h1 h2).1 a)
        (lowerToChunkTail (k := maxPow2BlockWidth n)
          (maxPow2BlockWidth_pos_and_le n h1 h2).1 b)) =
      scalarLoopBinary f a b := by
  have hk : 0 < maxPow2BlockWidth n := (maxPow2BlockWidth_pos_and_le n h1 h2).1
  exact (chunk_tail_map_equiv hk f a b).trans rfl

/-- Combined equivalence for all six core integer/bitwise SIMD operations at the maximal
power-of-two chunk width. -/
theorem max_pow2_chunk_tail_core_ops_equiv {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (a b : SimdVec w n) :
    let hk := (maxPow2BlockWidth_pos_and_le n h1 h2).1
    let k := maxPow2BlockWidth n
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· + ·) (lowerToChunkTail (k := k) hk a) (lowerToChunkTail (k := k) hk b)) =
        scalarLoopBinary (· + ·) a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· - ·) (lowerToChunkTail (k := k) hk a) (lowerToChunkTail (k := k) hk b)) =
        scalarLoopBinary (· - ·) a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· * ·) (lowerToChunkTail (k := k) hk a) (lowerToChunkTail (k := k) hk b)) =
        scalarLoopBinary (· * ·) a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· ^^^ ·) (lowerToChunkTail (k := k) hk a) (lowerToChunkTail (k := k) hk b)) =
        scalarLoopBinary (· ^^^ ·) a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· &&& ·) (lowerToChunkTail (k := k) hk a) (lowerToChunkTail (k := k) hk b)) =
        scalarLoopBinary (· &&& ·) a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· ||| ·) (lowerToChunkTail (k := k) hk a) (lowerToChunkTail (k := k) hk b)) =
        scalarLoopBinary (· ||| ·) a b) := by
  dsimp only
  exact ⟨ max_pow2_chunk_tail_binary_equiv h1 h2 (· + ·) a b
        , max_pow2_chunk_tail_binary_equiv h1 h2 (· - ·) a b
        , max_pow2_chunk_tail_binary_equiv h1 h2 (· * ·) a b
        , max_pow2_chunk_tail_binary_equiv h1 h2 (· ^^^ ·) a b
        , max_pow2_chunk_tail_binary_equiv h1 h2 (· &&& ·) a b
        , max_pow2_chunk_tail_binary_equiv h1 h2 (· ||| ·) a b ⟩

/-! ## 4. Concrete Non-Power-of-Two Width Witnesses (`3, 5, 7, 13, 31`) -/

/-- Concrete kernel-checked maximal chunk selection and exact lane counts for the five
required non-power-of-two widths `3, 5, 7, 13, 31`. -/
theorem non_pow2_max_chunk_count_witness :
    (validLaneCountBool 3 = true ∧ maxPow2BlockWidth 3 = 2 ∧ 3 / 2 = 1 ∧ 3 % 2 = 1) ∧
    (validLaneCountBool 5 = true ∧ maxPow2BlockWidth 5 = 4 ∧ 5 / 4 = 1 ∧ 5 % 4 = 1) ∧
    (validLaneCountBool 7 = true ∧ maxPow2BlockWidth 7 = 4 ∧ 7 / 4 = 1 ∧ 7 % 4 = 3) ∧
    (validLaneCountBool 13 = true ∧ maxPow2BlockWidth 13 = 8 ∧ 13 / 8 = 1 ∧ 13 % 8 = 5) ∧
    (validLaneCountBool 31 = true ∧ maxPow2BlockWidth 31 = 16 ∧ 31 / 16 = 1 ∧ 31 % 16 = 15) := by
  decide

/-- Concrete kernel-checked equivalence witness for non-power-of-two width `n = 7` with
maximal block width `k = 4` (one 4-lane chunk plus a 3-lane scalar tail). -/
theorem max_pow2_vec7_witness :
    reassembleFromChunkTail (by decide : 0 < maxPow2BlockWidth 7)
      (chunkTailMapBinary (· + ·)
        (lowerToChunkTail (k := maxPow2BlockWidth 7) (by decide)
          (fun i : Fin 7 => BitVec.ofNat 32 (3 * i.val + 1)))
        (lowerToChunkTail (k := maxPow2BlockWidth 7) (by decide)
          (fun i : Fin 7 => BitVec.ofNat 32 (5 * i.val + 7)))) =
    scalarLoopBinary (· + ·)
      (fun i : Fin 7 => BitVec.ofNat 32 (3 * i.val + 1))
      (fun i : Fin 7 => BitVec.ofNat 32 (5 * i.val + 7)) :=
  max_pow2_chunk_tail_binary_equiv (w := 32) (n := 7) (by decide) (by decide)
    (· + ·) _ _

/-- Concrete kernel-checked equivalence witness for required width `n = 31` with maximal block
width `k = 16` (one 16-lane chunk plus a 15-lane scalar tail). -/
theorem max_pow2_vec31_witness :
    reassembleFromChunkTail (by decide : 0 < maxPow2BlockWidth 31)
      (chunkTailMapBinary (· ^^^ ·)
        (lowerToChunkTail (k := maxPow2BlockWidth 31) (by decide)
          (fun i : Fin 31 => BitVec.ofNat 32 (i.val * 3 + 1)))
        (lowerToChunkTail (k := maxPow2BlockWidth 31) (by decide)
          (fun i : Fin 31 => BitVec.ofNat 32 (i.val * 7 + 5)))) =
    scalarLoopBinary (· ^^^ ·)
      (fun i : Fin 31 => BitVec.ofNat 32 (i.val * 3 + 1))
      (fun i : Fin 31 => BitVec.ofNat 32 (i.val * 7 + 5)) :=
  max_pow2_chunk_tail_binary_equiv (w := 32) (n := 31) (by decide) (by decide)
    (· ^^^ ·) _ _

/-! ## 4b. Scalar Broadcast (`splat`) and Integer `reduce_add` at Maximal Chunk Width -/

/-- Reassembling a broadcast scalar lowered into maximal power-of-two chunks plus scalar tail
equals the pure logical `splat` for every valid lane count `1 ≤ N ≤ 64`. -/
theorem max_pow2_chunk_tail_splat_equiv {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (x : BitVec w) :
    reassembleFromChunkTail (maxPow2BlockWidth_pos_and_le n h1 h2).1
      (lowerToChunkTail (k := maxPow2BlockWidth n)
        (maxPow2BlockWidth_pos_and_le n h1 h2).1 (splat (n := n) x)) =
      splat (n := n) x :=
  reassemble_lower_id _ (splat (n := n) x)

/-- **Maximal Power-of-Two Broadcast Multiply Equivalence**: lowering scalar broadcast
multiplication by `x` into maximal power-of-two chunks plus scalar tail equals pure logical
`N`-lane scalar multiplication for all valid `1 ≤ N ≤ 64` (including non-power-of-two `N`). -/
theorem max_pow2_chunk_tail_splat_mul_equiv {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (x : BitVec w) (v : SimdVec w n) :
    reassembleFromChunkTail (maxPow2BlockWidth_pos_and_le n h1 h2).1
      (chunkTailMapBinary (fun a b => a * b)
        (chunkTailSplat x)
        (lowerToChunkTail (k := maxPow2BlockWidth n)
          (maxPow2BlockWidth_pos_and_le n h1 h2).1 v)) =
      splatMul x v :=
  chunk_tail_splat_mul_equiv (maxPow2BlockWidth_pos_and_le n h1 h2).1 x v

/-- **Maximal Power-of-Two Integer `reduce_add` Equivalence**: chunk-wise integer reduction at
the maximal power-of-two block width plus scalar-tail reduction equals the pure logical
`N`-lane integer sum for all valid `1 ≤ N ≤ 64` (including non-power-of-two `N`). -/
theorem max_pow2_chunk_tail_reduce_add_equiv {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (v : SimdVec w n) :
    chunkTailReduceAdd
      (lowerToChunkTail (k := maxPow2BlockWidth n)
        (maxPow2BlockWidth_pos_and_le n h1 h2).1 v) = reduceAdd v :=
  chunkTailReduceAdd_lower (maxPow2BlockWidth_pos_and_le n h1 h2).1 v

/-- Combined broadcast-multiply and integer `reduce_add` equivalence at the maximal
power-of-two chunk width. -/
theorem max_pow2_broadcast_reduce_pipeline_equiv {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (x : BitVec w) (v : SimdVec w n) :
    let hk := (maxPow2BlockWidth_pos_and_le n h1 h2).1
    let k := maxPow2BlockWidth n
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (fun a b => a * b)
        (chunkTailSplat x) (lowerToChunkTail (k := k) hk v)) = splatMul x v) ∧
    (chunkTailReduceAdd (lowerToChunkTail (k := k) hk v) = reduceAdd v) :=
  ⟨ max_pow2_chunk_tail_splat_mul_equiv h1 h2 x v
  , max_pow2_chunk_tail_reduce_add_equiv h1 h2 v ⟩

/-- Concrete kernel-checked `reduce_add` witness for non-power-of-two width `n = 7`
(`k = 4`: one 4-lane chunk plus a 3-lane scalar tail; total `1+2+...+7 = 28`). -/
theorem max_pow2_reduce_add_vec7_witness :
    chunkTailReduceAdd
      (lowerToChunkTail (k := maxPow2BlockWidth 7) (by decide)
        (fun i : Fin 7 => BitVec.ofNat 32 (i.val + 1))) =
      BitVec.ofNat 32 28 := by
  decide

/-- Concrete kernel-checked `reduce_add` witness for required width `n = 31`
(`k = 16`: one 16-lane chunk plus a 15-lane scalar tail; total `1+2+...+31 = 496`). -/
theorem max_pow2_reduce_add_vec31_witness :
    chunkTailReduceAdd
      (lowerToChunkTail (k := maxPow2BlockWidth 31) (by decide)
        (fun i : Fin 31 => BitVec.ofNat 32 (i.val + 1))) =
      BitVec.ofNat 32 496 := by
  decide

/-! ## 5. Complete `E6002` ABI Boundary Rejection -/

/-- High-level ABI violation predicate for `@export("C")` / `extern "C"` signatures. -/
def FnSimdAbiViolation (types : List TypeEntry) (params : List ParamEntry)
    (sig : FnSigEntry) : Prop :=
  (sig.abiFlags.exportC = true ∨ sig.abiFlags.externC = true) ∧
  (isSimdType types sig.retTypeId = true ∨
    hasByValSimdParam types (sliceParams params sig.paramStart sig.paramCount) = true)

/-- High-level ABI violation predicate for `resilient struct` fields. -/
def ResilientFieldSimdViolation (types : List TypeEntry) (parentFlags : TyFlags)
    (fieldTypeId : Nat) : Prop :=
  parentFlags.resilient = true ∧ isSimdType types fieldTypeId = true

/-- By-value parameter modes are exactly `let` and `sink` (not `in`/`inout`/`comptime`). -/
def ValidByValMode (m : ParamMode) : Prop := m = .letMode ∨ m = .sinkMode

theorem byval_mode_iff (m : ParamMode) :
    isByValParamMode m = true ↔ ValidByValMode m := by
  cases m <;> simp [isByValParamMode, ValidByValMode]

/-- **`E6002` Completeness for Function ABI Boundaries**:
`checkFnSimdAbi` reports `.err e6002Code` if and only if a by-value `Simd[T, N]` parameter or
return crosses an `@export("C")` / `extern "C"` boundary. -/
theorem e6002_fn_abi_iff_violation (types : List TypeEntry) (params : List ParamEntry)
    (sig : FnSigEntry) :
    checkFnSimdAbi types params sig = .err e6002Code ↔
      FnSimdAbiViolation types params sig := by
  unfold checkFnSimdAbi FnSimdAbiViolation
  by_cases hc : (sig.abiFlags.exportC || sig.abiFlags.externC) = true
  · have hc' : sig.abiFlags.exportC = true ∨ sig.abiFlags.externC = true := by
      simpa [Bool.or_eq_true] using hc
    simp only [hc, ↓reduceIte]
    by_cases hv : (isSimdType types sig.retTypeId ||
        hasByValSimdParam types (sliceParams params sig.paramStart sig.paramCount)) = true
    · have hv' : isSimdType types sig.retTypeId = true ∨
          hasByValSimdParam types (sliceParams params sig.paramStart sig.paramCount) = true := by
        simpa [Bool.or_eq_true] using hv
      simp [hv, hc', hv']
    · have hv' : ¬ (isSimdType types sig.retTypeId = true ∨
          hasByValSimdParam types (sliceParams params sig.paramStart sig.paramCount) = true) := by
        intro h
        apply hv
        simpa [Bool.or_eq_true] using h
      simp [hv, hc', hv']
  · have hc' : ¬ (sig.abiFlags.exportC = true ∨ sig.abiFlags.externC = true) := by
      intro h
      apply hc
      simpa [Bool.or_eq_true] using h
    simp [hc, hc']

/-- **`E6002` Completeness for `resilient struct` Fields**:
`checkResilientFieldSimdAbi` reports `.err e6002Code` iff a resilient struct embeds a
`Simd[T, N]` field by value. -/
theorem e6002_resilient_field_iff_violation (types : List TypeEntry) (parentFlags : TyFlags)
    (fieldTypeId : Nat) :
    checkResilientFieldSimdAbi types parentFlags fieldTypeId = .err e6002Code ↔
      ResilientFieldSimdViolation types parentFlags fieldTypeId := by
  unfold checkResilientFieldSimdAbi ResilientFieldSimdViolation
  by_cases hres : parentFlags.resilient = true <;>
    by_cases hsimd : isSimdType types fieldTypeId = true <;>
    simp [hres, hsimd]

/-- **Violation-to-Rejection Completeness**: Every by-value SIMD ABI violation at either the
function-signature or resilient-field boundary is rejected with `E6002`. -/
theorem e6002_rejects_all_byval_simd_violations
    (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry)
    (h : FnSimdAbiViolation types params sig) :
    checkFnSimdAbi types params sig = .err e6002Code :=
  (e6002_fn_abi_iff_violation types params sig).2 h

/-- **Acceptance Soundness**: An `.ok` result from `checkFnSimdAbi` certifies the absence of
any by-value SIMD ABI boundary violation. -/
theorem e6002_ok_implies_no_violation
    (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry)
    (hok : checkFnSimdAbi types params sig = .ok) :
    ¬ FnSimdAbiViolation types params sig := by
  intro hv
  have herr := (e6002_fn_abi_iff_violation types params sig).2 hv
  rw [hok] at herr
  cases herr

/-- Only `.ok` or `.err e6002Code` can be produced by the function-ABI checker. -/
theorem e6002_fn_abi_result_exhaustive
    (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry) :
    checkFnSimdAbi types params sig = .ok ∨
      checkFnSimdAbi types params sig = .err e6002Code := by
  by_cases hv : FnSimdAbiViolation types params sig
  · right
    exact e6002_rejects_all_byval_simd_violations types params sig hv
  · left
    unfold checkFnSimdAbi
    by_cases hc : (sig.abiFlags.exportC || sig.abiFlags.externC) = true
    · have hc' : sig.abiFlags.exportC = true ∨ sig.abiFlags.externC = true := by
        simpa [Bool.or_eq_true] using hc
      simp only [hc, ↓reduceIte]
      by_cases hp : (isSimdType types sig.retTypeId ||
          hasByValSimdParam types (sliceParams params sig.paramStart sig.paramCount)) = true
      · exfalso
        exact hv ⟨hc', by simpa [Bool.or_eq_true] using hp⟩
      · simp [hp]
    · simp [hc]

/-- Concrete completeness witness: exporting or returning `Simd[i32, 4]` by value, or embedding
it in a resilient struct, is always rejected with `E6002`, while `in`-mode borrowing is allowed. -/
theorem e6002_complete_boundary_witness :
    let types : List TypeEntry :=
      [ ⟨.prim, 0, 0, { frozen := true }⟩
      , ⟨.vector, 0, 4, { frozen := true }⟩ ]
    let byValParams : List ParamEntry := [⟨1, .letMode, 10⟩]
    let bySinkParams : List ParamEntry := [⟨1, .sinkMode, 10⟩]
    let byRefParams : List ParamEntry := [⟨1, .inMode, 10⟩]
    let exportSig : FnSigEntry :=
      ⟨1, 0, 0, 1, none, {}, { exportC := true, isPub := true }⟩
    let retSimdSig : FnSigEntry :=
      ⟨1, 1, 0, 0, none, {}, { externC := true }⟩
    checkFnSimdAbi types byValParams exportSig = .err e6002Code ∧
    checkFnSimdAbi types bySinkParams exportSig = .err e6002Code ∧
    checkFnSimdAbi types [] retSimdSig = .err e6002Code ∧
    checkFnSimdAbi types byRefParams exportSig = .ok ∧
    checkResilientFieldSimdAbi types { resilient := true } 1 = .err e6002Code ∧
    checkResilientFieldSimdAbi types { frozen := true } 1 = .ok := by
  decide

end FermixFormal.SimdPow2TailEquiv
