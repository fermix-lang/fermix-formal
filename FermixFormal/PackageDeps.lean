import FermixFormal.Types

/-!
# `FermixFormal.PackageDeps` — Package Dependency Graph & Supply-Chain Capability Confinement

Proves:
1. Dependency DAG Acyclicity (`dep_graph_acyclic`):
   When every package dependency edge strictly decreases topological rank, no package
   can transitively depend on itself (eliminating circular dependency graphs).
2. Transitive Supply-Chain Capability Confinement (`supply_chain_cap_confinement`):
   If every package respects its declared capability budget (`usedCaps ⊆ grantedCaps`)
   and only grants subsets of its budget to direct dependencies (`dep.grantedCaps ⊆ pkg.grantedCaps`),
   then no transitively reachable dependency can exercise any capability outside the root
   package's granted capability set.
3. Zero-Capability Pure-Library Isolation (`zero_cap_dep_cannot_exfiltrate`):
   A third-party library granted `[]` (such as a pure parser/codec wheel) and its entire
   transitive dependency tree can never exercise any privileged capability (`raw(FFI)`,
   `raw(Mem)`, `IO`, etc.), mathematically preventing ambient-authority supply-chain exfiltration.
4. Reproducible Lockfile SHA Pinning (`transitive_deps_sha_pinned`):
   Every transitively reachable dependency in a verified lockfile graph carries a valid
   40-char (SHA-1) or 64-char (SHA-256) pinned commit hash.
5. Negative Witness (`ambient_dep_poisoning_witness`):
   Without package-level capability attenuation, a poisoned transitive dependency can
   exercise `Cap.ffi` despite the top-level package declaring `[]`.
-/

namespace FermixFormal.PackageDeps

open FermixFormal.Types

/-- A locked package node in a Fermix dependency graph. -/
structure PkgNode where
  id : Nat
  shaLen : Nat
  rank : Nat
  grantedCaps : List Cap
  usedCaps : List Cap
  deps : List Nat
  deriving Repr, DecidableEq

/-- Valid content-addressed commit SHA length (40-char SHA-1 or 64-char SHA-256). -/
def validShaLen (n : Nat) : Prop :=
  n = 40 ∨ n = 64

/-- Partial map from package IDs to locked package nodes. -/
abbrev DepGraph := Nat → Option PkgNode

/-- Direct dependency edge `p → q` in `g`. -/
def DirectDep (g : DepGraph) (p q : Nat) : Prop :=
  ∃ np nq, g p = some np ∧ g q = some nq ∧ q ∈ np.deps

/-- Non-empty transitive dependency reachability `p →⁺ q`. -/
inductive DepReach (g : DepGraph) : Nat → Nat → Prop
  | step {p q : Nat} : DirectDep g p q → DepReach g p q
  | trans {p q r : Nat} : DirectDep g p q → DepReach g q r → DepReach g p r

/-- Reflexive-transitive dependency reachability `p →* q`. -/
inductive DepReachRefl (g : DepGraph) : Nat → Nat → Prop
  | refl (p : Nat) : DepReachRefl g p p
  | step {p q r : Nat} : DirectDep g p q → DepReachRefl g q r → DepReachRefl g p r

/-- A verified Fermix package dependency graph enforces:
    (1) strict topological rank descent (DAG),
    (2) 40-char SHA-1 or 64-char SHA-256 lock pinning on every node,
    (3) every package only exercises capabilities within its granted budget, and
    (4) every direct dependency's granted budget is a subset of its parent's budget. -/
structure WellFormedDepGraph (g : DepGraph) : Prop where
  sha_pinned : ∀ p np, g p = some np → validShaLen np.shaLen
  rank_descends :
    ∀ p q np nq, g p = some np → g q = some nq → q ∈ np.deps → nq.rank < np.rank
  used_within_granted :
    ∀ p np c, g p = some np → c ∈ np.usedCaps → c ∈ np.grantedCaps
  dep_caps_attenuated :
    ∀ p q np nq c, g p = some np → g q = some nq → q ∈ np.deps →
      c ∈ nq.grantedCaps → c ∈ np.grantedCaps

/-- Helper: every non-empty reachability path strictly decreases topological rank. -/
theorem dep_reach_rank_lt
    {g : DepGraph} (hwf : WellFormedDepGraph g)
    {p q : Nat} (hreach : DepReach g p q) :
    ∀ np nq, g p = some np → g q = some nq → nq.rank < np.rank := by
  induction hreach with
  | step hdir =>
      intro np nq hgp hgq
      rcases hdir with ⟨np', nq', hgp', hgq', hmem⟩
      rw [hgp] at hgp'
      rw [hgq] at hgq'
      cases hgp'
      cases hgq'
      exact hwf.rank_descends _ _ np nq hgp hgq hmem
  | trans hdir _ ih =>
      intro np nr hgp hgr
      rcases hdir with ⟨np', nq', hgp', hgq', hmem⟩
      rw [hgp] at hgp'
      cases hgp'
      have h1 : nq'.rank < np.rank := hwf.rank_descends _ _ np nq' hgp hgq' hmem
      have h2 : nr.rank < nq'.rank := ih nq' nr hgq' hgr
      omega

/-- Theorem 1: A well-formed Fermix dependency graph is strictly acyclic (DAG). -/
theorem dep_graph_acyclic
    {g : DepGraph} (hwf : WellFormedDepGraph g)
    {p : Nat} {np : PkgNode} (hgp : g p = some np) :
    ¬ DepReach g p p := by
  intro hcyc
  have hlt : np.rank < np.rank := dep_reach_rank_lt hwf hcyc np np hgp hgp
  omega

/-- Helper: granted capability budgets are monotonically attenuated along any transitive path. -/
theorem dep_reach_granted_subset
    {g : DepGraph} (hwf : WellFormedDepGraph g)
    {p q : Nat} (hreach : DepReachRefl g p q) :
    ∀ np nq c, g p = some np → g q = some nq → c ∈ nq.grantedCaps → c ∈ np.grantedCaps := by
  induction hreach with
  | refl _ =>
      intro np nq c hgp hgq hc
      rw [hgp] at hgq
      cases hgq
      exact hc
  | step hdir _ ih =>
      intro np nr c hgp hgr hc
      rcases hdir with ⟨np', nq', hgp', hgq', hmem⟩
      rw [hgp] at hgp'
      cases hgp'
      have hmid : c ∈ nq'.grantedCaps := ih nq' nr c hgq' hgr hc
      exact hwf.dep_caps_attenuated _ _ np nq' c hgp hgq' hmem hmid

/-- Theorem 2 (Supply-Chain Capability Confinement):
    No package in the transitive dependency closure of `p` can exercise any capability
    outside `p.grantedCaps`. -/
theorem supply_chain_cap_confinement
    {g : DepGraph} (hwf : WellFormedDepGraph g)
    {p q : Nat} {np nq : PkgNode} {c : Cap}
    (hgp : g p = some np)
    (hgq : g q = some nq)
    (hreach : DepReachRefl g p q)
    (hused : c ∈ nq.usedCaps) :
    c ∈ np.grantedCaps := by
  have hgrant : c ∈ nq.grantedCaps := hwf.used_within_granted q nq c hgq hused
  exact dep_reach_granted_subset hwf hreach np nq c hgp hgq hgrant

/-- Theorem 3 (Zero-Capability Pure-Library Isolation):
    A package granted `[]` (e.g., a pure parser/codec wheel) and its entire transitive
    dependency tree can never exercise any privileged capability. -/
theorem zero_cap_dep_cannot_exfiltrate
    {g : DepGraph} (hwf : WellFormedDepGraph g)
    {p q : Nat} {np nq : PkgNode} {c : Cap}
    (hgp : g p = some np)
    (hgq : g q = some nq)
    (hzero : np.grantedCaps = [])
    (hreach : DepReachRefl g p q)
    (hused : c ∈ nq.usedCaps) :
    False := by
  have hmem : c ∈ np.grantedCaps :=
    supply_chain_cap_confinement hwf hgp hgq hreach hused
  rw [hzero] at hmem
  cases hmem

/-- Theorem 4 (Reproducible Lockfile Pinning):
    Every transitively reachable dependency in a well-formed graph carries a valid
    40-char SHA-1 or 64-char SHA-256 pinned commit hash. -/
theorem transitive_deps_sha_pinned
    {g : DepGraph} (hwf : WellFormedDepGraph g)
    {p q : Nat} {nq : PkgNode}
    (_hreach : DepReachRefl g p q)
    (hgq : g q = some nq) :
    validShaLen nq.shaLen :=
  hwf.sha_pinned q nq hgq

/-- Negative Witness (Ambient-Authority Supply-Chain Poisoning):
    Without package-level capability attenuation, a poisoned transitive dependency
    can exercise `Cap.ffi` even when the root package declares `grantedCaps = []`. -/
theorem ambient_dep_poisoning_witness :
    ∃ (root dep : PkgNode),
      root.grantedCaps = [] ∧
      dep.id ∈ root.deps ∧
      Cap.ffi ∈ dep.usedCaps ∧
      Cap.ffi ∉ root.grantedCaps := by
  refine ⟨
    { id := 0, shaLen := 40, rank := 1, grantedCaps := [], usedCaps := [], deps := [1] },
    { id := 1, shaLen := 40, rank := 0, grantedCaps := [Cap.ffi], usedCaps := [Cap.ffi], deps := [] },
    rfl, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

end FermixFormal.PackageDeps
