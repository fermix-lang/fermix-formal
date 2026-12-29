/-!
# `FermixFormal.DagArena` — Append-Only DAG Arena Acyclicity & Hash-Consing Invariants

Pure-kernel Lean 4 formalization of the append-only, hash-consed DAG arena used for
IR / AST / type-graph nodes:

1. **Strict Topological Ordering & Acyclicity (`TopoOrdered`, `Acyclic`)**:
   - Every handle `h` indexes `arena.nodes[h]?`.
   - `TopoOrdered`: every child handle stored at node `h` satisfies `c < h`.
   - Along any non-empty reachability path `Reaches p c`, `c < p` holds strictly
     (`reaches_lt_of_topoOrdered`).
   - Therefore `TopoOrdered` implies `Acyclic` (`acyclic_of_topoOrdered`), ruling out
     self-loops (`no_self_loop_of_topoOrdered`), 2-cycles (`no_two_cycle_of_topoOrdered`),
     and mutual reachability (`reaches_asymm_of_topoOrdered`).
   - Every edge target in a topologically ordered arena is a valid allocated handle
     (`edge_target_valid`).
2. **Canonical Handle Uniqueness & Hash-Consing (`Canonical`, `find?`, `intern`)**:
   - `Canonical`: distinct handles always store distinct `DagNode` values.
   - `find?` is sound (`find?_sound`), complete (`find?_complete`), and returns the unique
     existing handle in any canonical arena (`find?_unique_of_canonical`).
   - `intern` reuses the existing handle on a hit without growing the arena
     (`intern_hit_unchanged`), appends at `arena.nodes.length` on a miss, always returns a
     valid handle storing the requested node (`intern_get_self`, `intern_valid_handle`),
     and preserves all previously allocated handle bindings (`intern_preserves_get?`).
   - `intern` is idempotent (`intern_idempotent`), enforces canonical handle uniqueness for
     structurally equal nodes (`intern_canonical_unique`), and preserves `TopoOrdered`,
     `Canonical`, `WellFormed`, and `Acyclic`.
-/

namespace FermixFormal.DagArena

/-- Opaque arena node index. -/
abbrev Handle := Nat

/-- Immutable node stored in the append-only DAG arena. -/
structure DagNode where
  tag : Nat
  payload : Nat
  children : List Handle
  deriving DecidableEq, Repr

/-- Append-only flat arena storing allocated DAG nodes by dense `Handle` index. -/
structure DagArena where
  nodes : List DagNode
  deriving DecidableEq, Repr

/-- The empty DAG arena. -/
def DagArena.empty : DagArena := ⟨[]⟩

/-- Number of allocated nodes in the arena. -/
def DagArena.size (a : DagArena) : Nat := a.nodes.length

/-- Look up the node stored at handle `h`, if allocated. -/
def DagArena.get? (a : DagArena) (h : Handle) : Option DagNode := a.nodes[h]?

/-- Predicate asserting that `h` refers to an allocated slot in `a`. -/
def DagArena.validHandle (a : DagArena) (h : Handle) : Prop := h < a.nodes.length

/-- Direct parent-to-child edge in the arena. -/
def DagArena.HasEdge (a : DagArena) (parent child : Handle) : Prop :=
  ∃ node, a.get? parent = some node ∧ child ∈ node.children

/-- Non-empty transitive reachability along parent-to-child edges. -/
inductive DagArena.Reaches (a : DagArena) : Handle → Handle → Prop
  | step {p c : Handle} : a.HasEdge p c → a.Reaches p c
  | trans {p m c : Handle} : a.HasEdge p m → a.Reaches m c → a.Reaches p c

/-- Strict topological ordering invariant: every child handle strictly precedes its parent. -/
def DagArena.TopoOrdered (a : DagArena) : Prop :=
  ∀ h node, a.get? h = some node → ∀ c ∈ node.children, c < h

/-- Acyclicity: no handle can transitively reach itself. -/
def DagArena.Acyclic (a : DagArena) : Prop :=
  ∀ h, ¬ a.Reaches h h

/-- Hash-consing canonical uniqueness: equal nodes never occupy distinct handles. -/
def DagArena.Canonical (a : DagArena) : Prop :=
  ∀ h1 h2 node, a.get? h1 = some node → a.get? h2 = some node → h1 = h2

/-- Combined well-formedness invariant for a hash-consed DAG arena. -/
def DagArena.WellFormed (a : DagArena) : Prop :=
  a.TopoOrdered ∧ a.Canonical

/-! ## 1. Topological Ordering & Acyclicity -/

/-- The empty arena is trivially topologically ordered. -/
theorem empty_topoOrdered : DagArena.empty.TopoOrdered := by
  intro h node hget
  simp [DagArena.empty, DagArena.get?] at hget

/-- The empty arena is trivially canonical. -/
theorem empty_canonical : DagArena.empty.Canonical := by
  intro h1 _ _ hget
  simp [DagArena.empty, DagArena.get?] at hget

/-- The empty arena is well-formed. -/
theorem empty_wellFormed : DagArena.empty.WellFormed :=
  ⟨empty_topoOrdered, empty_canonical⟩

/-- Every direct edge strictly decreases handle index in a topologically ordered arena. -/
theorem edge_lt_of_topoOrdered {a : DagArena} (htopo : a.TopoOrdered)
    {p c : Handle} (he : a.HasEdge p c) : c < p := by
  rcases he with ⟨node, hget, hmem⟩
  exact htopo p node hget c hmem

/-- Every non-empty reachability path strictly decreases handle index. -/
theorem reaches_lt_of_topoOrdered {a : DagArena} (htopo : a.TopoOrdered)
    {p c : Handle} (hr : a.Reaches p c) : c < p := by
  induction hr with
  | step he =>
    exact edge_lt_of_topoOrdered htopo he
  | trans he _ ih =>
    have h1 := edge_lt_of_topoOrdered htopo he
    exact Nat.lt_trans ih h1

/-- **DAG Acyclicity**: Every topologically ordered arena is strictly acyclic. -/
theorem acyclic_of_topoOrdered {a : DagArena} (htopo : a.TopoOrdered) : a.Acyclic := by
  intro h hcyc
  have hlt := reaches_lt_of_topoOrdered htopo hcyc
  exact Nat.lt_irrefl h hlt

/-- No node can have a self-edge in a topologically ordered arena. -/
theorem no_self_loop_of_topoOrdered {a : DagArena} (htopo : a.TopoOrdered)
    (h : Handle) : ¬ a.HasEdge h h := by
  intro he
  exact Nat.lt_irrefl h (edge_lt_of_topoOrdered htopo he)

/-- No pair of nodes can form a 2-cycle in a topologically ordered arena. -/
theorem no_two_cycle_of_topoOrdered {a : DagArena} (htopo : a.TopoOrdered)
    (u v : Handle) : ¬ (a.HasEdge u v ∧ a.HasEdge v u) := by
  intro ⟨huv, hvu⟩
  have h1 := edge_lt_of_topoOrdered htopo huv
  have h2 := edge_lt_of_topoOrdered htopo hvu
  exact Nat.lt_irrefl u (Nat.lt_trans h2 h1)

/-- Reachability is asymmetric in a topologically ordered arena. -/
theorem reaches_asymm_of_topoOrdered {a : DagArena} (htopo : a.TopoOrdered)
    {u v : Handle} (huv : a.Reaches u v) : ¬ a.Reaches v u := by
  intro hvu
  have h1 := reaches_lt_of_topoOrdered htopo huv
  have h2 := reaches_lt_of_topoOrdered htopo hvu
  exact Nat.lt_irrefl u (Nat.lt_trans h2 h1)

private theorem get?_some_lt {ns : List DagNode} {h : Handle} {node : DagNode}
    (hget : ns[h]? = some node) : h < ns.length := by
  cases Nat.lt_or_ge h ns.length with
  | inl hlt => exact hlt
  | inr hge =>
    rw [List.getElem?_eq_none hge] at hget
    cases hget

private theorem get?_append_singleton_cases {ns : List DagNode} {node n : DagNode} {h : Handle}
    (hget : (ns ++ [node])[h]? = some n) :
    (h < ns.length ∧ ns[h]? = some n) ∨ (h = ns.length ∧ n = node) := by
  have hlt_all : h < ns.length + 1 := by
    have := get?_some_lt hget
    simpa [List.length_append, List.length_singleton] using this
  cases Nat.lt_or_ge h ns.length with
  | inl hlt =>
    left
    rw [List.getElem?_append_left hlt] at hget
    exact ⟨hlt, hget⟩
  | inr hge =>
    have heq : h = ns.length := Nat.le_antisymm (Nat.le_of_lt_succ hlt_all) hge
    subst heq
    right
    simp at hget
    exact ⟨rfl, hget.symm⟩

/-- Every outgoing edge from a valid parent targets a valid allocated handle. -/
theorem edge_target_valid {a : DagArena} (htopo : a.TopoOrdered)
    {p c : Handle} (he : a.HasEdge p c) : a.validHandle c := by
  rcases he with ⟨node, hget, hmem⟩
  exact Nat.lt_trans (htopo p node hget c hmem) (get?_some_lt hget)

/-! ## 2. Hash-Consing Lookup & `intern` -/

/-- Recursive linear scan modeling canonical hash-cons table lookup. -/
def findHandleAux : List DagNode → DagNode → Nat → Option Handle
  | [], _, _ => none
  | n :: ns, target, idx =>
    if n = target then some idx else findHandleAux ns target (idx + 1)

/-- Look up the canonical handle of `target` in `a`, if already interned. -/
def DagArena.find? (a : DagArena) (target : DagNode) : Option Handle :=
  findHandleAux a.nodes target 0

/-- Intern (hash-cons) `node` into `a`, returning the existing handle on hit or
appending at `a.nodes.length` on miss. -/
def DagArena.intern (a : DagArena) (node : DagNode) : DagArena × Handle :=
  match a.find? node with
  | some h => (a, h)
  | none => (⟨a.nodes ++ [node]⟩, a.nodes.length)

private theorem findHandleAux_some_spec :
    ∀ (ns : List DagNode) (target : DagNode) (idx h : Nat),
      findHandleAux ns target idx = some h →
      idx ≤ h ∧ ns[h - idx]? = some target
  | [], _, _, _, hres => by simp [findHandleAux] at hres
  | n :: ns, target, idx, h, hres => by
    unfold findHandleAux at hres
    split at hres
    · next heq =>
      simp only [Option.some.injEq] at hres
      subst hres
      simp [heq]
    · next _ =>
      have ⟨hle, hget⟩ := findHandleAux_some_spec ns target (idx + 1) h hres
      refine ⟨Nat.le_of_succ_le hle, ?_⟩
      have hsub : h - idx = (h - (idx + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget

private theorem findHandleAux_none_spec :
    ∀ (ns : List DagNode) (target : DagNode) (idx : Nat),
      findHandleAux ns target idx = none →
      ∀ (k : Nat), ns[k]? ≠ some target
  | [], _, _, _, k => by simp
  | n :: ns, target, idx, hres, k => by
    unfold findHandleAux at hres
    split at hres
    · simp at hres
    · next hne =>
      cases k with
      | zero =>
        simp [hne]
      | succ k' =>
        simpa using findHandleAux_none_spec ns target (idx + 1) hres k'

/-- Soundness of hash-cons lookup: a returned handle stores `target`. -/
theorem find?_sound {a : DagArena} {target : DagNode} {h : Handle}
    (hf : a.find? target = some h) : a.get? h = some target := by
  have ⟨_, hget⟩ := findHandleAux_some_spec a.nodes target 0 h hf
  simpa [DagArena.get?] using hget

/-- Completeness of hash-cons lookup: `none` implies `target` is absent at every handle. -/
theorem find?_complete {a : DagArena} {target : DagNode}
    (hf : a.find? target = none) (h : Handle) : a.get? h ≠ some target :=
  findHandleAux_none_spec a.nodes target 0 hf h

/-- In a canonical arena, `find?` always returns the unique handle storing `target`. -/
theorem find?_unique_of_canonical {a : DagArena} (hcan : a.Canonical)
    {target : DagNode} {h : Handle} (hget : a.get? h = some target) :
    a.find? target = some h := by
  cases hf : a.find? target with
  | none =>
    exact absurd hget (find?_complete hf h)
  | some h' =>
    have hget' := find?_sound hf
    have heq : h' = h := hcan h' h target hget' hget
    simp [heq]

/-- Hash-cons hit does not allocate or modify the arena. -/
theorem intern_hit_unchanged {a : DagArena} {node : DagNode} {h : Handle}
    (hf : a.find? node = some h) : a.intern node = (a, h) := by
  simp [DagArena.intern, hf]

/-- The handle returned by `intern` always resolves to the interned node. -/
theorem intern_get_self (a : DagArena) (node : DagNode) :
    (a.intern node).1.get? (a.intern node).2 = some node := by
  unfold DagArena.intern
  cases hf : a.find? node with
  | some h =>
    simpa using find?_sound hf
  | none =>
    simp [DagArena.get?]

/-- The handle returned by `intern` is always a valid allocated index. -/
theorem intern_valid_handle (a : DagArena) (node : DagNode) :
    (a.intern node).1.validHandle (a.intern node).2 := by
  unfold DagArena.intern
  cases hf : a.find? node with
  | some h =>
    exact get?_some_lt (find?_sound hf)
  | none =>
    simp [DagArena.validHandle]

/-- Arena size is monotonically non-decreasing under `intern`. -/
theorem intern_size_mono (a : DagArena) (node : DagNode) :
    a.size ≤ (a.intern node).1.size := by
  unfold DagArena.intern DagArena.size
  cases a.find? node with
  | some _ =>
    exact Nat.le_refl _
  | none =>
    simp

/-- Append-only handle stability: `intern` never alters or removes existing bindings. -/
theorem intern_preserves_get? {a : DagArena} {node old : DagNode} {h : Handle}
    (hget : a.get? h = some old) :
    (a.intern node).1.get? h = some old := by
  unfold DagArena.intern
  cases a.find? node with
  | some _ =>
    exact hget
  | none =>
    simpa [DagArena.get?, List.getElem?_append_left (get?_some_lt hget)] using hget

/-- **`intern` Preserves Canonical Uniqueness**. -/
theorem intern_preserves_canonical {a : DagArena} (hcan : a.Canonical) (node : DagNode) :
    (a.intern node).1.Canonical := by
  unfold DagArena.intern
  cases hf : a.find? node with
  | some _ =>
    exact hcan
  | none =>
    intro h1 h2 n hget1 hget2
    simp only [DagArena.get?] at hget1 hget2
    rcases get?_append_singleton_cases hget1 with ⟨_, h1old⟩ | ⟨h1eq, hn1⟩
    · rcases get?_append_singleton_cases hget2 with ⟨_, h2old⟩ | ⟨_, hn2⟩
      · exact hcan h1 h2 n h1old h2old
      · subst hn2
        exact absurd h1old (find?_complete hf h1)
    · rcases get?_append_singleton_cases hget2 with ⟨_, h2old⟩ | ⟨h2eq, _⟩
      · subst hn1
        exact absurd h2old (find?_complete hf h2)
      · exact h1eq.trans h2eq.symm

/-- **Hash-Cons Idempotency**: Re-interning an already interned node in a canonical arena
returns the same handle without growing the arena. -/
theorem intern_idempotent {a : DagArena} (hcan : a.Canonical) (node : DagNode) :
    let res := a.intern node
    res.1.intern node = res := by
  dsimp only
  have hcan' := intern_preserves_canonical hcan node
  have hget := intern_get_self a node
  have hf' := find?_unique_of_canonical hcan' hget
  exact intern_hit_unchanged hf'

/-- **Canonical Handle Uniqueness Under Sequential Interning**:
Interning equal nodes sequentially yields identical handles and leaves the arena unchanged. -/
theorem intern_canonical_unique {a : DagArena} (hcan : a.Canonical)
    {n1 n2 : DagNode} (heq : n1 = n2) :
    let r1 := a.intern n1
    let r2 := r1.1.intern n2
    r2.2 = r1.2 ∧ r2.1 = r1.1 := by
  subst heq
  have hidem := intern_idempotent hcan n1
  simp only at hidem ⊢
  rw [hidem]
  exact ⟨rfl, rfl⟩

/-- **`intern` Preserves Strict Topological Ordering** when all child handles are already
allocated in the arena. -/
theorem intern_preserves_topoOrdered {a : DagArena} (htopo : a.TopoOrdered)
    {node : DagNode} (hchildren : ∀ c ∈ node.children, a.validHandle c) :
    (a.intern node).1.TopoOrdered := by
  unfold DagArena.intern
  cases a.find? node with
  | some _ =>
    exact htopo
  | none =>
    intro h n hget c hc
    simp only [DagArena.get?] at hget
    rcases get?_append_singleton_cases hget with ⟨_, hold⟩ | ⟨heq, hn⟩
    · exact htopo h n hold c hc
    · subst heq
      subst hn
      exact hchildren c hc

/-- **`intern` Preserves Full Arena Well-Formedness** (`TopoOrdered ∧ Canonical`). -/
theorem intern_preserves_wellFormed {a : DagArena} (hwf : a.WellFormed)
    {node : DagNode} (hchildren : ∀ c ∈ node.children, a.validHandle c) :
    (a.intern node).1.WellFormed :=
  ⟨intern_preserves_topoOrdered hwf.1 hchildren, intern_preserves_canonical hwf.2 node⟩

/-- **`intern` Preserves Acyclicity** when all child handles are already allocated. -/
theorem intern_preserves_acyclic {a : DagArena} (htopo : a.TopoOrdered)
    {node : DagNode} (hchildren : ∀ c ∈ node.children, a.validHandle c) :
    (a.intern node).1.Acyclic :=
  acyclic_of_topoOrdered (intern_preserves_topoOrdered htopo hchildren)

/-- Concrete end-to-end witness: interning leaves `A` and `B`, re-interning `A` (hit at `0`),
and interning parent `P(0, 1)` produces handle `2` in a 3-node arena. -/
theorem dagArena_concrete_witness :
    let nodeA : DagNode := ⟨1, 10, []⟩
    let nodeB : DagNode := ⟨1, 20, []⟩
    let nodeP : DagNode := ⟨2, 0, [0, 1]⟩
    let r1 := DagArena.empty.intern nodeA
    let r2 := r1.1.intern nodeB
    let r3 := r2.1.intern nodeA
    let r4 := r3.1.intern nodeP
    r1.2 = 0 ∧ r2.2 = 1 ∧ r3.2 = 0 ∧ r3.1.size = 2 ∧ r4.2 = 2 ∧ r4.1.size = 3 := by
  decide

/-! ## 3. ADR-10 Flat 4-`i64` Arena Monotone Append Acyclicity (Batch-2 `P1-5`) -/

/-- ADR-10 flat 4-`i64` arena node encoding (`tag`, `payload`, `child0`, `child1`
with `-1` representing an absent child). -/
structure Flat4I64Node where
  tag : Int
  payload : Int
  child0 : Int
  child1 : Int
  deriving Repr, DecidableEq

/-- Decode a `Flat4I64Node` into a `DagNode` keeping non-negative child handles. -/
def Flat4I64Node.toDagNode (n : Flat4I64Node) : DagNode :=
  let c0 := if n.child0 ≥ 0 then [n.child0.toNat] else []
  let c1 := if n.child1 ≥ 0 then [n.child1.toNat] else []
  { tag := n.tag.toNat, payload := n.payload.toNat, children := c0 ++ c1 }

/-- Monotone append step: accepts a new node only if every child index is strictly `< a.nodes.length`. -/
def monotoneAppendStep (a : DagArena) (node : DagNode) : Option DagArena :=
  if node.children.all (fun c => decide (c < a.nodes.length)) then
    some ⟨a.nodes ++ [node]⟩
  else
    none

/-- Build an arena sequentially via checked monotone append steps. -/
def execMonotoneAppends (a : DagArena) : List DagNode → Option DagArena
  | [] => some a
  | n :: rest =>
      match monotoneAppendStep a n with
      | some a' => execMonotoneAppends a' rest
      | none => none

private theorem monotoneAppendStep_preserves_topoOrdered
    {a a' : DagArena} {node : DagNode}
    (htopo : a.TopoOrdered) (hstep : monotoneAppendStep a node = some a') :
    a'.TopoOrdered := by
  unfold monotoneAppendStep at hstep
  split at hstep
  · next hall =>
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hchildren : ∀ c ∈ node.children, c < a.nodes.length := by
      intro c hc
      have h := List.all_eq_true.mp hall c hc
      exact of_decide_eq_true h
    intro h n hget c hc
    simp only [DagArena.get?] at hget
    rcases get?_append_singleton_cases hget with ⟨_, hold⟩ | ⟨heq, hn⟩
    · exact htopo h n hold c hc
    · subst heq; subst hn
      exact hchildren c hc
  · cases hstep

private theorem execMonotoneAppends_preserves_topoOrdered :
    ∀ (nodes : List DagNode) {a a' : DagArena},
      a.TopoOrdered → execMonotoneAppends a nodes = some a' → a'.TopoOrdered
  | [], _, _, htopo, hex => by
      simp only [execMonotoneAppends, Option.some.injEq] at hex
      subst hex; exact htopo
  | n :: rest, a, a', htopo, hex => by
      unfold execMonotoneAppends at hex
      cases hstep : monotoneAppendStep a n with
      | none => simp [hstep] at hex
      | some a1 =>
        simp only [hstep] at hex
        exact execMonotoneAppends_preserves_topoOrdered rest
          (monotoneAppendStep_preserves_topoOrdered htopo hstep) hex

/-- **Batch-2 `P1-5`**: Any ADR-10 arena constructed from `DagArena.empty` by valid monotone
append steps is strictly topologically ordered, strictly acyclic, and every child handle is
strictly `< a'.nodes.length`. -/
theorem stmt_adr10_flat_arena_dag_acyclic_and_bounds_sound
    (nodes : List DagNode) (a' : DagArena) :
    execMonotoneAppends DagArena.empty nodes = some a' →
    a'.TopoOrdered ∧
    a'.Acyclic ∧
    (∀ h node c, a'.get? h = some node → c ∈ node.children → c < a'.nodes.length) := by
  intro hex
  have htopo : a'.TopoOrdered := execMonotoneAppends_preserves_topoOrdered nodes empty_topoOrdered hex
  refine ⟨htopo, acyclic_of_topoOrdered htopo, ?_⟩
  intro h node c hget hc
  exact Nat.lt_trans (htopo h node hget c hc) (get?_some_lt hget)

/-- **Batch-2 `P1-5` positive witness**: concrete multi-node DAG built from ADR-10 flat
4-`i64` nodes via valid monotone appends. -/
theorem stmt_adr10_flat_arena_dag_acyclic_and_bounds_pos_witness :
    let raw : List Flat4I64Node := [
      ⟨1, 10, -1, -1⟩,
      ⟨1, 20, -1, -1⟩,
      ⟨2, 0, 0, 1⟩,
      ⟨3, 0, 2, 0⟩
    ]
    ∃ a' : DagArena,
      execMonotoneAppends DagArena.empty (raw.map Flat4I64Node.toDagNode) = some a' ∧
      a'.nodes.length = 4 ∧
      a'.TopoOrdered ∧
      a'.Acyclic := by
  let raw : List Flat4I64Node := [
    ⟨1, 10, -1, -1⟩,
    ⟨1, 20, -1, -1⟩,
    ⟨2, 0, 0, 1⟩,
    ⟨3, 0, 2, 0⟩
  ]
  let a' : DagArena := ⟨raw.map Flat4I64Node.toDagNode⟩
  have hex : execMonotoneAppends DagArena.empty (raw.map Flat4I64Node.toDagNode) = some a' := by
    decide
  have hsound := stmt_adr10_flat_arena_dag_acyclic_and_bounds_sound _ a' hex
  exact ⟨a', hex, by decide, hsound.1, hsound.2.1⟩

/-- **Batch-2 `P1-5` negative witness**: self-loop and forward-edge nodes are rejected by
`monotoneAppendStep`, and bypassing it violates `TopoOrdered` and `Acyclic`. -/
theorem stmt_adr10_flat_arena_dag_acyclic_and_bounds_neg_witness :
    let selfLoopNode : DagNode := { tag := 1, payload := 0, children := [0] }
    let fwdEdgeNode : DagNode := { tag := 1, payload := 0, children := [1] }
    let badSelfLoopArena : DagArena := ⟨[selfLoopNode]⟩
    let badFwdArena : DagArena := ⟨[fwdEdgeNode]⟩
    monotoneAppendStep DagArena.empty selfLoopNode = none ∧
    monotoneAppendStep DagArena.empty fwdEdgeNode = none ∧
    ¬ badSelfLoopArena.TopoOrdered ∧
    ¬ badSelfLoopArena.Acyclic ∧
    ¬ badFwdArena.TopoOrdered := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro htopo
    have hlt := htopo 0 { tag := 1, payload := 0, children := [0] } rfl 0 (by decide)
    exact Nat.lt_irrefl 0 hlt
  · intro hacyc
    have hself : (DagArena.mk [{ tag := 1, payload := 0, children := [0] }]).HasEdge 0 0 :=
      ⟨{ tag := 1, payload := 0, children := [0] }, rfl, by decide⟩
    exact hacyc 0 (DagArena.Reaches.step hself)
  · intro htopo
    have hlt := htopo 0 { tag := 1, payload := 0, children := [1] } rfl 1 (by decide)
    exact absurd hlt (by decide)

end FermixFormal.DagArena
