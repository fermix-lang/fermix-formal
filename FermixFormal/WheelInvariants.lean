/-!
# `FermixFormal.WheelInvariants` — Constant-Time `cswap` and Static-Pool Interval-Tree Invariants

Pure-kernel Lean 4 formalization of two core systems-wheel invariants:

1. **X25519 constant-time `cswap` (`bitMask`, `cswap`)**:
   - `bitMask w false = 0#w` and `bitMask w true = BitVec.allOnes w`.
   - Branch-free algebraic equivalence: `cswap w false a b = (a, b)` (identity) and
     `cswap w true a b = (b, a)` (swap).
   - Involution: applying `cswap` twice with the same secret bit restores `(a, b)` exactly.
2. **Static node-pool interval tree (`PoolNode`, `NodePool`, `MaxEndValid`, `query`)**:
   - `MaxEndValid pool fuel idx` states that every node in the reachable static pool subtree
     stores `maxEnd = max iv.hi (max left.maxEnd right.maxEnd)`.
   - `subtree_max_end_upper_bound` proves that the stored `maxEnd` is an upper bound on the
     `hi` endpoint of every interval in the subtree.
   - `query_sound` and `query_complete` prove that pruning a subtree when
     `node.maxEnd ≤ q.lo` is both sound (every returned interval overlaps the query) and
     complete (every overlapping interval in the subtree is returned).
-/

namespace FermixFormal.WheelInvariants

/-! ## 1. X25519 Constant-Time Branch-Free `cswap` -/

/-- All-zero or all-ones bit mask selected by a single secret bit. -/
def bitMask (w : Nat) (bit : Bool) : BitVec w :=
  if bit then BitVec.allOnes w else 0#w

/-- Branch-free conditional swap of two `w`-bit words. -/
def cswap (w : Nat) (bit : Bool) (a b : BitVec w) : BitVec w × BitVec w :=
  let mask := bitMask w bit
  let t := mask &&& (a ^^^ b)
  (a ^^^ t, b ^^^ t)

private theorem xor_cancel_left (w : Nat) (x y : BitVec w) :
    x ^^^ (x ^^^ y) = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem xor_cancel_right (w : Nat) (x y : BitVec w) :
    y ^^^ (x ^^^ y) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor]
  rw [Nat.xor_comm x.toNat y.toNat, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- A secret bit `0` produces the all-zero mask. -/
theorem bitMask_false (w : Nat) : bitMask w false = 0#w := rfl

/-- A secret bit `1` produces the all-ones mask. -/
theorem bitMask_true (w : Nat) : bitMask w true = BitVec.allOnes w := rfl

/-- **Branch-Free `cswap` Identity**: For `bit = 0`, the mask is all zero, so both operands
are unchanged. -/
theorem cswap_zero_identity (w : Nat) (a b : BitVec w) :
    cswap w false a b = (a, b) := by
  simp [cswap, bitMask, BitVec.zero_and, BitVec.xor_zero]

/-- **Branch-Free `cswap` Swap**: For `bit = 1`, the mask is all ones, so the operands are
swapped exactly. -/
theorem cswap_one_swap (w : Nat) (a b : BitVec w) :
    cswap w true a b = (b, a) := by
  simp [cswap, bitMask, BitVec.allOnes_and, xor_cancel_left, xor_cancel_right]

/-- **`cswap` Involution**: Applying the branch-free conditional swap twice with the same
secret bit restores the original pair for every bit value. -/
theorem cswap_involution (w : Nat) (bit : Bool) (a b : BitVec w) :
    let r := cswap w bit a b
    cswap w bit r.1 r.2 = (a, b) := by
  cases bit with
  | false =>
    simp [cswap, bitMask, BitVec.zero_and, BitVec.xor_zero]
  | true =>
    simp [cswap, bitMask, BitVec.allOnes_and, xor_cancel_left, xor_cancel_right]

/-- Concrete field-word witness: `cswap 64 true` swaps `0xAA` and `0x55`, and swapping twice
restores the original pair. -/
theorem cswap_concrete_witness :
    cswap 64 true 0xAAAAAAAAAAAAAAAA#64 0x5555555555555555#64 =
      (0x5555555555555555#64, 0xAAAAAAAAAAAAAAAA#64) ∧
    (let r := cswap 64 true 0xAAAAAAAAAAAAAAAA#64 0x5555555555555555#64
     cswap 64 true r.1 r.2) = (0xAAAAAAAAAAAAAAAA#64, 0x5555555555555555#64) := by
  decide

/-! ## 2. Static Node-Pool Interval Tree -/

/-- Half-open natural-number interval `[lo, hi)`. -/
structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Two half-open intervals overlap. -/
def Interval.overlaps (a b : Interval) : Prop :=
  a.lo < b.hi ∧ b.lo < a.hi

/-- Decidable overlap test used by the pooled query. -/
def Interval.overlapsBool (a b : Interval) : Bool :=
  decide (a.lo < b.hi) && decide (b.lo < a.hi)

theorem Interval.overlapsBool_eq_true_iff (a b : Interval) :
    a.overlapsBool b = true ↔ a.overlaps b := by
  unfold overlapsBool overlaps
  simp [Bool.and_eq_true]

/-- One node in a static node pool: interval payload, child indices, stored `maxEnd`. -/
structure PoolNode where
  iv : Interval
  left : Option Nat
  right : Option Nat
  maxEnd : Nat
  deriving DecidableEq, Repr

/-- A static node pool is a flat immutable array of nodes addressed by natural indices. -/
abbrev NodePool := List PoolNode

/-- Stored `maxEnd` of a child index (`0` when absent/out of bounds). -/
def NodePool.childMax (pool : NodePool) : Option Nat → Nat
  | none => 0
  | some idx =>
    match pool[idx]? with
    | some node => node.maxEnd
    | none => 0

/-- Stored `maxEnd` of the subtree root at `idx` (`0` when absent). -/
def NodePool.rootMax (pool : NodePool) (idx : Nat) : Nat :=
  match pool[idx]? with
  | some node => node.maxEnd
  | none => 0

/-- An interval payload is reachable from pool index `idx` within `fuel` child steps. -/
inductive Reachable (pool : NodePool) : Nat → Nat → PoolNode → Prop where
  | here {fuel idx node} (h : pool[idx]? = some node) :
      Reachable pool (fuel + 1) idx node
  | left {fuel idx node child} (l : Nat)
      (h : pool[idx]? = some node) (hl : node.left = some l)
      (hrec : Reachable pool fuel l child) :
      Reachable pool (fuel + 1) idx child
  | right {fuel idx node child} (r : Nat)
      (h : pool[idx]? = some node) (hr : node.right = some r)
      (hrec : Reachable pool fuel r child) :
      Reachable pool (fuel + 1) idx child

/-- **`max_end` Subtree Invariant**: Each reachable node in the static pool stores the exact
maximum of its own `iv.hi` and the stored `maxEnd` values of its two children. -/
def MaxEndValid (pool : NodePool) : Nat → Nat → Prop
  | 0, _ => True
  | fuel + 1, idx =>
    match pool[idx]? with
    | none => True
    | some node =>
      node.maxEnd =
        max node.iv.hi (max (pool.childMax node.left) (pool.childMax node.right)) ∧
      (match node.left with
        | none => True
        | some l => MaxEndValid pool fuel l) ∧
      (match node.right with
        | none => True
        | some r => MaxEndValid pool fuel r)

/-- **`max_end` Subtree Upper Bound**: If the static pool satisfies `MaxEndValid`, every
interval reachable from the subtree root has `hi ≤ root.maxEnd`. -/
theorem subtree_max_end_upper_bound (pool : NodePool) :
    ∀ (fuel idx : Nat) (node : PoolNode),
      MaxEndValid pool fuel idx →
      Reachable pool fuel idx node →
      node.iv.hi ≤ pool.rootMax idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx node _ hreach
    cases hreach
  | succ f ih =>
    intro idx node hvalid hreach
    cases hreach with
    | here h =>
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      dsimp only at hvalid
      unfold NodePool.rootMax
      rw [h]
      dsimp only
      rw [hvalid.1]
      exact Nat.le_max_left _ _
    | left l h hl hrec =>
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      simp only [hl] at hvalid
      have hchildValid : MaxEndValid pool f l := hvalid.2.1
      have hrecBound : node.iv.hi ≤ pool.rootMax l := ih l node hchildValid hrec
      have hcm : pool.childMax (some l) = pool.rootMax l := by
        simp [NodePool.childMax, NodePool.rootMax]
      have hrecBound' : node.iv.hi ≤ pool.childMax (some l) := by
        rw [← hcm] at hrecBound
        exact hrecBound
      unfold NodePool.rootMax
      rw [h]
      dsimp only
      rw [hvalid.1]
      exact Nat.le_trans hrecBound'
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    | right r h hr hrec =>
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      simp only [hr] at hvalid
      have hchildValid : MaxEndValid pool f r := hvalid.2.2
      have hrecBound : node.iv.hi ≤ pool.rootMax r := ih r node hchildValid hrec
      have hcm : pool.childMax (some r) = pool.rootMax r := by
        simp [NodePool.childMax, NodePool.rootMax]
      have hrecBound' : node.iv.hi ≤ pool.childMax (some r) := by
        rw [← hcm] at hrecBound
        exact hrecBound
      unfold NodePool.rootMax
      rw [h]
      dsimp only
      rw [hvalid.1]
      exact Nat.le_trans hrecBound'
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Every reachable node's own `maxEnd` bounds its own interval end. -/
theorem reachable_interval_hi_le_maxEnd (pool : NodePool) :
    ∀ (fuel idx : Nat) (node : PoolNode),
      MaxEndValid pool fuel idx →
      Reachable pool fuel idx node →
      node.iv.hi ≤ node.maxEnd := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx node _ hreach
    cases hreach
  | succ f ih =>
    intro idx node hvalid hreach
    cases hreach with
    | here h =>
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      rw [hvalid.1]
      exact Nat.le_max_left _ _
    | left l h hl hrec =>
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      simp only [hl] at hvalid
      exact ih l node hvalid.2.1 hrec
    | right r h hr hrec =>
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      simp only [hr] at hvalid
      exact ih r node hvalid.2.2 hrec

/-- **Pruning Soundness**: When a node stores `maxEnd ≤ q.lo`, no interval in its reachable
subtree can overlap the query interval `q`. -/
theorem pruned_subtree_no_overlap (pool : NodePool) (fuel idx : Nat) (node : PoolNode)
    (q : Interval) (hvalid : MaxEndValid pool fuel idx)
    (hreach : Reachable pool fuel idx node) (hprune : node.maxEnd ≤ q.lo) :
    ¬ node.iv.overlaps q := by
  intro hov
  have hhi : node.iv.hi ≤ node.maxEnd :=
    reachable_interval_hi_le_maxEnd pool fuel idx node hvalid hreach
  unfold Interval.overlaps at hov
  omega

/-- Query the static node pool for all intervals overlapping `q`, pruning subtrees whose stored
`maxEnd ≤ q.lo`. -/
def query (pool : NodePool) : Nat → Nat → Interval → List Interval
  | 0, _, _ => []
  | fuel + 1, idx, q =>
    match pool[idx]? with
    | none => []
    | some node =>
      if node.maxEnd ≤ q.lo then []
      else
        (if node.iv.overlapsBool q then [node.iv] else []) ++
        (match node.left with
          | none => []
          | some l => query pool fuel l q) ++
        (match node.right with
          | none => []
          | some r => query pool fuel r q)

/-- **Query Soundness**: Every interval returned by the pruned static-pool query overlaps the
query interval `q`. -/
theorem query_sound (pool : NodePool) :
    ∀ (fuel idx : Nat) (q iv : Interval),
      iv ∈ query pool fuel idx q → iv.overlaps q := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx q iv h
    simp [query] at h
  | succ f ih =>
    intro idx q iv h
    unfold query at h
    split at h
    · simp at h
    · rename_i node hnode
      split at h
      · simp at h
      · simp only [List.mem_append] at h
        rcases h with (hiv | hleft) | hright
        · by_cases hb : node.iv.overlapsBool q = true
          · simp only [hb, ↓reduceIte, List.mem_singleton] at hiv
            subst hiv
            exact (Interval.overlapsBool_eq_true_iff _ _).1 hb
          · simp [hb] at hiv
        · split at hleft
          · simp at hleft
          · rename_i l hl
            exact ih l q iv hleft
        · split at hright
          · simp at hright
          · rename_i r hr
            exact ih r q iv hright

/-- **Query Completeness**: Under `MaxEndValid`, every interval reachable in the static pool
subtree that overlaps `q` is returned by the pruned query. -/
theorem query_complete (pool : NodePool) :
    ∀ (fuel idx : Nat), MaxEndValid pool fuel idx →
      ∀ (node : PoolNode) (q : Interval),
        Reachable pool fuel idx node →
        node.iv.overlaps q →
        node.iv ∈ query pool fuel idx q := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx _ node q hreach
    cases hreach
  | succ f ih =>
    intro idx hvalid node q hreach hov
    have hRootBound : node.iv.hi ≤ pool.rootMax idx :=
      subtree_max_end_upper_bound pool (f + 1) idx node hvalid hreach
    cases hreach with
    | here h =>
      unfold NodePool.rootMax at hRootBound
      rw [h] at hRootBound
      dsimp only at hRootBound
      have hnot : ¬ node.maxEnd ≤ q.lo := by
        unfold Interval.overlaps at hov
        omega
      have hb : node.iv.overlapsBool q = true :=
        (Interval.overlapsBool_eq_true_iff _ _).2 hov
      unfold query
      rw [h]
      simp [hnot, hb]
    | left l h hl hrec =>
      unfold NodePool.rootMax at hRootBound
      rw [h] at hRootBound
      dsimp only at hRootBound
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      simp only [hl] at hvalid
      unfold query
      rw [h]
      dsimp only
      split
      · exfalso
        unfold Interval.overlaps at hov
        omega
      · simp only [hl, List.mem_append]
        left
        right
        exact ih l hvalid.2.1 node q hrec hov
    | right r h hr hrec =>
      unfold NodePool.rootMax at hRootBound
      rw [h] at hRootBound
      dsimp only at hRootBound
      unfold MaxEndValid at hvalid
      rw [h] at hvalid
      simp only [hr] at hvalid
      unfold query
      rw [h]
      dsimp only
      split
      · exfalso
        unfold Interval.overlaps at hov
        omega
      · simp only [hr, List.mem_append]
        right
        exact ih r hvalid.2.2 node q hrec hov

/-- Combined soundness and completeness of the pruned static-pool interval query. -/
theorem query_sound_and_complete (pool : NodePool) (fuel idx : Nat)
    (hvalid : MaxEndValid pool fuel idx) (q : Interval) :
    (∀ iv ∈ query pool fuel idx q, iv.overlaps q) ∧
    (∀ node : PoolNode, Reachable pool fuel idx node →
      node.iv.overlaps q → node.iv ∈ query pool fuel idx q) :=
  ⟨ query_sound pool fuel idx q, fun node hreach hov =>
      query_complete pool fuel idx hvalid node q hreach hov ⟩

/-- Concrete static-pool witness: root `[10, 20)` with children `[2, 6)` and `[15, 25)`
maintains `maxEnd = 25`, prunes a query starting after `25`, and finds all overlapping nodes. -/
theorem interval_pool_concrete_witness :
    let pool : NodePool :=
      [ ⟨⟨10, 20⟩, some 1, some 2, 25⟩
      , ⟨⟨2, 6⟩, none, none, 6⟩
      , ⟨⟨15, 25⟩, none, none, 25⟩ ]
    MaxEndValid pool 2 0 ∧
    query pool 2 0 ⟨26, 30⟩ = [] ∧
    query pool 2 0 ⟨4, 18⟩ = [⟨10, 20⟩, ⟨2, 6⟩, ⟨15, 25⟩] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [MaxEndValid, NodePool.childMax]
  · simp [query]
  · simp [query, Interval.overlapsBool]

end FermixFormal.WheelInvariants
