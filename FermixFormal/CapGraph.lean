import FermixFormal.CapAttenuation

/-!
# `FermixFormal.CapGraph` — `Quiver.Monotone` / `Quiver.StrictMono` & Capability Attenuation DAGs

Zero-Mathlib, zero-axiom Tier-A Lean 4 formalization of the `Quiver.Monotone` and
`Quiver.StrictMono` theorem family upstreamed in `leanprover-community/mathlib4#44885`
(`Mathlib/Combinatorics/Quiver/Monotone.lean`), instantiated onto the monotonic capability
attenuation lattice `FermixFormal.CapAttenuation.Cap` to upgrade linear attenuation chains
(`attenuateChain_le_parent`) to arbitrary directed graphs, diamonds, shared-blackbox
topologies, and OS domain derivation DAGs.

## Contents

1. **Lightweight zero-Mathlib `Quiver` & `Path` API**:
   - `Quiver`, `Hom` notation `a ⟶ b` (scoped to `FermixFormal.CapGraph`)
   - `Path` (`nil`, `cons`), `Path.length`, `Path.comp`, `Path.length_comp`,
     `Path.eq_of_length_zero`, `Path.eq_nil_of_length_zero`
   - `Reachable a b := Nonempty (Path a b)`
2. **`Quiver.Monotone` / `Quiver.StrictMono` theorem family (`mathlib4#44885`)**:
   - `Quiver.Monotone`, `Quiver.StrictMono`
   - `StrictMono.monotone`
   - `Monotone.le_of_path`
   - `StrictMono.lt_of_path`
   - `StrictMono.path_eq_nil`
   - `Monotone.le_of_reachable`
   - `StrictMono.antisymm_reachable`
3. **Instantiation on `FermixFormal.CapAttenuation.Cap`**:
   - Strict capability order `Cap.lt a b := Cap.le a b ∧ a ≠ b` and dual orientation
     (`capDualLe`, `capDualLt`)
   - `cap_le_of_path`, `cap_le_of_reachable`
   - `cap_le_of_attenuate_edge`, `cap_le_of_attenuate_reachable`
   - `strict_attenuation_path_eq_nil`, `strict_attenuation_antisymm`
   - Lexicographic `(domain_epoch, toDual cap)` order (`epochCapLe`, `epochCapLt`):
     `epoch_spawn_path_eq_nil`, `epoch_spawn_antisymm`, `epoch_spawn_cap_le_of_reachable`
4. **Concrete machine-checked witnesses**:
   - Diamond shared-parser blackbox strict-attenuation DAG (`diamond_parser_dag_witness`)
   - Ring 0 → Bridge → Ring 3-B epoch & strict-attenuation DAG (`ring_hierarchy_dag_witness`)
-/

namespace FermixFormal.CapGraph

open FermixFormal.CapAttenuation

/-! ## 1. Lightweight Zero-Mathlib `Quiver` and `Path` -/

/-- Minimal directed multigraph (quiver) without Mathlib dependencies. -/
class Quiver.{u, v} (V : Type u) where
  /-- Morphisms / directed edges from `a` to `b`. -/
  Hom : V → V → Type v

/-- Scoped arrow notation for quiver morphisms. -/
scoped infixr:10 " ⟶ " => Quiver.Hom

/-- Directed paths in a quiver, built by snoc (`cons`) matching Mathlib's `Quiver.Path`. -/
inductive Path.{u, v} {V : Type u} [Quiver.{u, v} V] : V → V → Type (max u v) where
  | nil {a : V} : Path a a
  | cons {a b c : V} (p : Path a b) (e : b ⟶ c) : Path a c

namespace Path

variable {V : Type u} [Quiver V]

/-- Number of edges in a path. -/
def length : ∀ {a b : V}, Path a b → Nat
  | _, _, .nil => 0
  | _, _, .cons p _ => p.length + 1

/-- Concatenation of two paths. -/
def comp : ∀ {a b c : V}, Path a b → Path b c → Path a c
  | _, _, _, p, .nil => p
  | _, _, _, p, .cons q e => .cons (p.comp q) e

/-- Length is additive under path concatenation. -/
theorem length_comp {a b c : V} (p : Path a b) (q : Path b c) :
    (p.comp q).length = p.length + q.length := by
  induction q with
  | nil =>
    simp [comp, length]
  | cons q e ih =>
    simp [comp, length, ih, Nat.add_assoc]

/-- A path of length zero has equal endpoints. -/
theorem eq_of_length_zero {a b : V} (p : Path a b) (h : p.length = 0) : a = b := by
  cases p with
  | nil => rfl
  | cons _ _ => simp [length] at h

/-- Any self-loop of length zero is definitionally `.nil`. -/
theorem eq_nil_of_length_zero {a : V} (p : Path a a) (h : p.length = 0) : p = .nil := by
  cases p with
  | nil => rfl
  | cons _ _ => simp [length] at h

end Path

/-- Reachability in a quiver: existence of a directed path from `a` to `b`. -/
def Reachable {V : Type u} [Quiver V] (a b : V) : Prop :=
  Nonempty (Path a b)

theorem Reachable.refl {V : Type u} [Quiver V] (a : V) : Reachable a a :=
  ⟨.nil⟩

theorem Reachable.trans {V : Type u} [Quiver V] {a b c : V}
    (hab : Reachable a b) (hbc : Reachable b c) : Reachable a c := by
  rcases hab with ⟨p⟩
  rcases hbc with ⟨q⟩
  exact ⟨p.comp q⟩

/-! ## 2. `Quiver.Monotone` / `Quiver.StrictMono` Theorem Family (`mathlib4#44885`) -/

section Monotone

variable {V : Type u} [Quiver.{u, v} V] {α : Type w}

/-- A map `f : V → α` is monotone along a quiver w.r.t. relation `le` if every edge preserves `le`. -/
def Monotone (le : α → α → Prop) (f : V → α) : Prop :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → le (f a) (f b)

/-- A map `f : V → α` is strictly monotone along a quiver w.r.t. `lt` if every edge preserves `lt`. -/
def StrictMono (lt : α → α → Prop) (f : V → α) : Prop :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → lt (f a) (f b)

/-- `StrictMono` implies `Monotone` whenever `lt x y → le x y`. -/
theorem StrictMono.monotone {le lt : α → α → Prop} {f : V → α}
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (hf : StrictMono lt f) : Monotone le f :=
  fun _ _ e => h_le_of_lt (hf e)

/-- Along any path `a ⟶* b`, a monotone map satisfies `le (f a) (f b)`. -/
theorem Monotone.le_of_path {le : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hf : Monotone le f) {a b : V} (p : Path a b) :
    le (f a) (f b) := by
  induction p with
  | nil => exact h_refl (f _)
  | cons _ e ih => exact h_trans ih (hf e)

/-- Along any non-empty path (`p.length > 0`), a strictly monotone map satisfies `lt (f a) (f b)`. -/
theorem StrictMono.lt_of_path {le lt : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (h_lt_of_le_of_lt : ∀ {x y z : α}, le x y → lt y z → lt x z)
    (hf : StrictMono lt f) {a b : V} (p : Path a b) (hp : 0 < p.length) :
    lt (f a) (f b) := by
  cases p with
  | nil =>
    simp [Path.length] at hp
  | cons q e =>
    have hq : le (f a) (f _) :=
      Monotone.le_of_path h_refl h_trans (StrictMono.monotone h_le_of_lt hf) q
    exact h_lt_of_le_of_lt hq (hf e)

/-- A quiver admitting a strictly monotone map into an irreflexive preorder has no non-trivial cycles:
every loop `p : Path a a` equals `.nil`. -/
theorem StrictMono.path_eq_nil {le lt : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (h_lt_of_le_of_lt : ∀ {x y z : α}, le x y → lt y z → lt x z)
    (h_irrefl : ∀ x : α, ¬ lt x x)
    (hf : StrictMono lt f) {a : V} (p : Path a a) :
    p = .nil := by
  cases p with
  | nil => rfl
  | cons q e =>
    have hpos : 0 < (Path.cons q e).length := by simp [Path.length]
    have hlt : lt (f a) (f a) :=
      StrictMono.lt_of_path h_refl h_trans h_le_of_lt h_lt_of_le_of_lt hf (.cons q e) hpos
    exact False.elim (h_irrefl (f a) hlt)

/-- If `b` is reachable from `a`, a monotone map satisfies `le (f a) (f b)`. -/
theorem Monotone.le_of_reachable {le : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hf : Monotone le f) {a b : V} (h : Reachable a b) :
    le (f a) (f b) := by
  rcases h with ⟨p⟩
  exact Monotone.le_of_path h_refl h_trans hf p

/-- If a quiver admits a strictly monotone map into an irreflexive preorder, then `Reachable`
is antisymmetric (establishing a partial order / strict DAG). -/
theorem StrictMono.antisymm_reachable {le lt : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (h_lt_of_le_of_lt : ∀ {x y z : α}, le x y → lt y z → lt x z)
    (h_irrefl : ∀ x : α, ¬ lt x x)
    (hf : StrictMono lt f) {a b : V}
    (hab : Reachable a b) (hba : Reachable b a) :
    a = b := by
  rcases hab with ⟨p⟩
  rcases hba with ⟨q⟩
  have hnil : p.comp q = .nil :=
    StrictMono.path_eq_nil h_refl h_trans h_le_of_lt h_lt_of_le_of_lt h_irrefl hf (p.comp q)
  have hlen0 : p.length + q.length = 0 := by
    rw [← Path.length_comp, hnil]
    simp [Path.length]
  exact Path.eq_of_length_zero p (Nat.eq_zero_of_add_eq_zero_right hlen0)

end Monotone

/-! ## 3. Instantiation on `FermixFormal.CapAttenuation.Cap` -/

/-- Strict capability partial order: `a < b` iff `a ≤ b` and `a ≠ b`. -/
def capLt (a b : Cap) : Prop :=
  Cap.le a b ∧ a ≠ b

theorem capLt_irrefl (a : Cap) : ¬ capLt a a :=
  fun h => h.2 rfl

theorem capLe_of_capLt {a b : Cap} (h : capLt a b) : Cap.le a b :=
  h.1

theorem capLt_of_le_of_lt {a b c : Cap} (hab : Cap.le a b) (hbc : capLt b c) : capLt a c := by
  refine ⟨Cap.le_trans hab hbc.1, ?_⟩
  intro hac
  subst hac
  exact hbc.2 (Cap.le_antisymm hbc.1 hab)

theorem capLt_of_lt_of_le {a b c : Cap} (hab : capLt a b) (hbc : Cap.le b c) : capLt a c := by
  refine ⟨Cap.le_trans hab.1 hbc, ?_⟩
  intro hac
  subst hac
  exact hab.2 (Cap.le_antisymm hab.1 hbc)

theorem capLt_trans {a b c : Cap} (hab : capLt a b) (hbc : capLt b c) : capLt a c :=
  capLt_of_lt_of_le hab hbc.1

/-- Dual orientation on `Cap` for attenuation: `x ≼ y` means `y ≤ x` (monotonic drop). -/
def capDualLe (x y : Cap) : Prop := Cap.le y x

/-- Strict dual orientation on `Cap` for strict attenuation: `x ≺ y` means `y < x`. -/
def capDualLt (x y : Cap) : Prop := capLt y x

theorem capDualLe_refl (x : Cap) : capDualLe x x := Cap.le_refl x

theorem capDualLe_trans {x y z : Cap} (hxy : capDualLe x y) (hyz : capDualLe y z) :
    capDualLe x z := Cap.le_trans hyz hxy

theorem capDualLe_of_capDualLt {x y : Cap} (h : capDualLt x y) : capDualLe x y :=
  capLe_of_capLt h

theorem capDualLt_of_le_of_lt {x y z : Cap} (hxy : capDualLe x y) (hyz : capDualLt y z) :
    capDualLt x z := capLt_of_lt_of_le hyz hxy

theorem capDualLt_irrefl (x : Cap) : ¬ capDualLt x x := capLt_irrefl x

/-- **Graph Monotonicity (Path Form)**: in any capability delegation quiver where every edge
attenuates capabilities (`Cap.le (cap b) (cap a)`), every path `a ⟶* b` satisfies
`Cap.le (cap b) (cap a)`. Upgrades linear `attenuateChain_le_parent` to arbitrary graphs. -/
theorem cap_le_of_path {V : Type u} [Quiver V] (cap : V → Cap)
    (h_mono : ∀ {a b : V}, (a ⟶ b) → Cap.le (cap b) (cap a))
    {a b : V} (p : Path a b) :
    Cap.le (cap b) (cap a) :=
  Monotone.le_of_path capDualLe_refl capDualLe_trans (fun _ _ e => h_mono e) p

/-- **Graph Monotonicity (Reachability Form)**: if `b` is reachable from `a` in a capability
delegation quiver, then `Cap.le (cap b) (cap a)`. -/
theorem cap_le_of_reachable {V : Type u} [Quiver V] (cap : V → Cap)
    (h_mono : ∀ {a b : V}, (a ⟶ b) → Cap.le (cap b) (cap a))
    {a b : V} (h : Reachable a b) :
    Cap.le (cap b) (cap a) :=
  Monotone.le_of_reachable capDualLe_refl capDualLe_trans (fun _ _ e => h_mono e) h

/-- Specialization for edges labeled with `(TrustEvidence, Cap)` request pairs:
if `Cap.le (cap b) (attenuate (cap a) (ev e) (req e))` holds on every edge `e : a ⟶ b`,
then `attenuate_le_parent` discharges monotonicity automatically. -/
theorem cap_le_of_attenuate_edge {V : Type u} [Quiver V] (cap : V → Cap)
    (ev : ∀ {a b : V}, (a ⟶ b) → TrustEvidence)
    (req : ∀ {a b : V}, (a ⟶ b) → Cap)
    (h_step : ∀ {a b : V} (e : a ⟶ b), Cap.le (cap b) (attenuate (cap a) (ev e) (req e)))
    {a b : V} (e : a ⟶ b) :
    Cap.le (cap b) (cap a) :=
  Cap.le_trans (h_step e) (attenuate_le_parent (cap a) (ev e) (req e))

/-- Reachability monotonicity for `attenuate`-bounded delegation graphs. -/
theorem cap_le_of_attenuate_reachable {V : Type u} [Quiver V] (cap : V → Cap)
    (ev : ∀ {a b : V}, (a ⟶ b) → TrustEvidence)
    (req : ∀ {a b : V}, (a ⟶ b) → Cap)
    (h_step : ∀ {a b : V} (e : a ⟶ b), Cap.le (cap b) (attenuate (cap a) (ev e) (req e)))
    {a b : V} (h : Reachable a b) :
    Cap.le (cap b) (cap a) :=
  cap_le_of_reachable cap (cap_le_of_attenuate_edge cap ev req h_step) h

/-- **No Privilege-Escalation Cycles**: on any strict-attenuation subgraph where every edge
satisfies `capLt (cap b) (cap a)`, every loop `p : Path a a` equals `.nil`. -/
theorem strict_attenuation_path_eq_nil {V : Type u} [Quiver V] (cap : V → Cap)
    (h_strict : ∀ {a b : V}, (a ⟶ b) → capLt (cap b) (cap a))
    {a : V} (p : Path a a) :
    p = .nil :=
  StrictMono.path_eq_nil capDualLe_refl capDualLe_trans capDualLe_of_capDualLt
    capDualLt_of_le_of_lt capDualLt_irrefl (fun _ _ e => h_strict e) p

/-- **Strict Attenuation Antisymmetry**: on any strict-attenuation subgraph, `Reachable` is
antisymmetric, establishing a partial order / strict DAG. -/
theorem strict_attenuation_antisymm {V : Type u} [Quiver V] (cap : V → Cap)
    (h_strict : ∀ {a b : V}, (a ⟶ b) → capLt (cap b) (cap a))
    {a b : V} (hab : Reachable a b) (hba : Reachable b a) :
    a = b :=
  StrictMono.antisymm_reachable capDualLe_refl capDualLe_trans capDualLe_of_capDualLt
    capDualLt_of_le_of_lt capDualLt_irrefl (fun _ _ e => h_strict e) hab hba

/-! ### 3.1 Lexicographic `(domain_epoch, toDual cap)` Order for OS Domain Derivation Graphs -/

/-- Lexicographic preorder on `Nat × Cap`: epoch increases (`<`), capabilities attenuate (`Cap.le`). -/
def epochCapLe (x y : Nat × Cap) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ Cap.le y.2 x.2)

/-- Strict lexicographic order on `Nat × Cap`: either epoch strictly increases or epoch is equal
and capability strictly attenuates. -/
def epochCapLt (x y : Nat × Cap) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ capLt y.2 x.2)

theorem epochCapLe_refl (x : Nat × Cap) : epochCapLe x x :=
  Or.inr ⟨rfl, Cap.le_refl x.2⟩

theorem epochCapLe_trans {x y z : Nat × Cap}
    (hxy : epochCapLe x y) (hyz : epochCapLe y z) : epochCapLe x z := by
  rcases hxy with hlt1 | ⟨heq1, hcap1⟩
  · rcases hyz with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases hyz with hlt2 | ⟨heq2, hcap2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, Cap.le_trans hcap2 hcap1⟩

theorem epochCapLe_of_epochCapLt {x y : Nat × Cap} (h : epochCapLt x y) : epochCapLe x y := by
  rcases h with hlt | ⟨heq, hcap⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, capLe_of_capLt hcap⟩

theorem epochCapLt_of_le_of_lt {x y z : Nat × Cap}
    (hxy : epochCapLe x y) (hyz : epochCapLt y z) : epochCapLt x z := by
  rcases hxy with hlt1 | ⟨heq1, hcap1⟩
  · rcases hyz with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases hyz with hlt2 | ⟨heq2, hcap2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, capLt_of_lt_of_le hcap2 hcap1⟩

theorem epochCapLt_irrefl (x : Nat × Cap) : ¬ epochCapLt x x := by
  intro h
  rcases h with hlt | ⟨_, hcap⟩
  · exact Nat.lt_irrefl x.1 hlt
  · exact capLt_irrefl x.2 hcap

/-- **OS Domain Derivation Acyclicity**: if every `load`/`spawn` edge strictly increases
`domain_epoch` while attenuating capabilities (`epoch a < epoch b ∧ Cap.le (cap b) (cap a)`),
every loop `p : Path a a` equals `.nil`. -/
theorem epoch_spawn_path_eq_nil {V : Type u} [Quiver V]
    (epoch : V → Nat) (cap : V → Cap)
    (h_edge : ∀ {a b : V}, (a ⟶ b) → epoch a < epoch b ∧ Cap.le (cap b) (cap a))
    {a : V} (p : Path a a) :
    p = .nil :=
  StrictMono.path_eq_nil (f := fun v => (epoch v, cap v))
    epochCapLe_refl epochCapLe_trans epochCapLe_of_epochCapLt
    epochCapLt_of_le_of_lt epochCapLt_irrefl
    (fun _ _ e => Or.inl (h_edge e).1) p

/-- **OS Domain Derivation Strict DAG Partial Order**: if every `load`/`spawn` edge strictly
increases `domain_epoch` (with `Cap.le (cap b) (cap a)`), then `Reachable` is antisymmetric. -/
theorem epoch_spawn_antisymm {V : Type u} [Quiver V]
    (epoch : V → Nat) (cap : V → Cap)
    (h_edge : ∀ {a b : V}, (a ⟶ b) → epoch a < epoch b ∧ Cap.le (cap b) (cap a))
    {a b : V} (hab : Reachable a b) (hba : Reachable b a) :
    a = b :=
  StrictMono.antisymm_reachable (f := fun v => (epoch v, cap v))
    epochCapLe_refl epochCapLe_trans epochCapLe_of_epochCapLt
    epochCapLt_of_le_of_lt epochCapLt_irrefl
    (fun _ _ e => Or.inl (h_edge e).1) hab hba

/-- **OS Domain Derivation Capability Bound**: along any reachable pair in an epoch-spawn DAG,
capabilities remain monotonically attenuated (`Cap.le (cap b) (cap a)`). -/
theorem epoch_spawn_cap_le_of_reachable {V : Type u} [Quiver V]
    (epoch : V → Nat) (cap : V → Cap)
    (h_edge : ∀ {a b : V}, (a ⟶ b) → epoch a < epoch b ∧ Cap.le (cap b) (cap a))
    {a b : V} (h : Reachable a b) :
    Cap.le (cap b) (cap a) :=
  cap_le_of_reachable cap (fun e => (h_edge e).2) h

/-! ## 4. Concrete Machine-Checked Witnesses -/

/-- 4-node diamond shared-parser blackbox topology:
`root` delegates to both `driverA` (IO) and `driverB` (NET), which both delegate to the
unprivileged `sharedParser` blackbox (`COMPUTE | IPC_BOUNDED`). -/
inductive DiamondNode where
  | root
  | driverA
  | driverB
  | sharedParser
  deriving DecidableEq, Repr

/-- Directed edges of the diamond shared-parser blackbox DAG. -/
inductive DiamondEdge : DiamondNode → DiamondNode → Type where
  | rootToA : DiamondEdge .root .driverA
  | rootToB : DiamondEdge .root .driverB
  | aToParser : DiamondEdge .driverA .sharedParser
  | bToParser : DiamondEdge .driverB .sharedParser

instance : Quiver DiamondNode where
  Hom := DiamondEdge

/-- Capability assignment on the diamond shared-parser DAG. -/
def diamondCap : DiamondNode → Cap
  | .root => ⟨Perm.IO ||| Perm.NET ||| Perm.COMPUTE ||| Perm.IPC_BOUNDED, .global⟩
  | .driverA => ⟨Perm.IO ||| Perm.COMPUTE ||| Perm.IPC_BOUNDED, .global⟩
  | .driverB => ⟨Perm.NET ||| Perm.COMPUTE ||| Perm.IPC_BOUNDED, .global⟩
  | .sharedParser => ⟨Perm.COMPUTE ||| Perm.IPC_BOUNDED, .global⟩

theorem diamond_edge_strict : ∀ {a b : DiamondNode}, (a ⟶ b) →
    capLt (diamondCap b) (diamondCap a)
  | _, _, .rootToA => by
    constructor
    · exact ⟨by unfold Perm.le diamondCap; decide, Scope.le_refl _⟩
    · decide
  | _, _, .rootToB => by
    constructor
    · exact ⟨by unfold Perm.le diamondCap; decide, Scope.le_refl _⟩
    · decide
  | _, _, .aToParser => by
    constructor
    · exact ⟨by unfold Perm.le diamondCap; decide, Scope.le_refl _⟩
    · decide
  | _, _, .bToParser => by
    constructor
    · exact ⟨by unfold Perm.le diamondCap; decide, Scope.le_refl _⟩
    · decide

/-- Concrete witness: the diamond shared-parser DAG has zero cycles, antisymmetric reachability,
and monotonically attenuated capabilities along both branches. -/
theorem diamond_parser_dag_witness :
    (∀ (v : DiamondNode) (p : Path v v), p = .nil) ∧
    (∀ {a b : DiamondNode}, Reachable a b → Reachable b a → a = b) ∧
    Cap.le (diamondCap .sharedParser) (diamondCap .root) := by
  refine ⟨fun v p => strict_attenuation_path_eq_nil diamondCap diamond_edge_strict p,
    fun hab hba => strict_attenuation_antisymm diamondCap diamond_edge_strict hab hba, ?_⟩
  exact cap_le_of_reachable diamondCap (fun e => (diamond_edge_strict e).1)
    ⟨Path.cons (Path.cons .nil DiamondEdge.rootToA) DiamondEdge.aToParser⟩

/-- 3-node privilege hierarchy: `ring0 → bridge → ring3B`. -/
inductive RingNode where
  | ring0
  | bridge
  | ring3B
  deriving DecidableEq, Repr

/-- Directed edges of the Ring 0 → Bridge → Ring 3-B hierarchy. -/
inductive RingEdge : RingNode → RingNode → Type where
  | ring0ToBridge : RingEdge .ring0 .bridge
  | bridgeToRing3B : RingEdge .bridge .ring3B

instance : Quiver RingNode where
  Hom := RingEdge

/-- Strictly increasing domain spawn epochs across the Ring hierarchy. -/
def ringEpoch : RingNode → Nat
  | .ring0 => 0
  | .bridge => 1
  | .ring3B => 2

/-- Strictly attenuating capabilities across the Ring hierarchy. -/
def ringCap : RingNode → Cap
  | .ring0 => ⟨Perm.RING0_EXEC ||| Perm.BRIDGE_CTL ||| Perm.COMPUTE ||| Perm.IPC_BOUNDED, .global⟩
  | .bridge => ⟨Perm.BRIDGE_CTL ||| Perm.COMPUTE ||| Perm.IPC_BOUNDED, .global⟩
  | .ring3B => ⟨Perm.COMPUTE ||| Perm.IPC_BOUNDED, .global⟩

theorem ring_edge_valid : ∀ {a b : RingNode}, (a ⟶ b) →
    ringEpoch a < ringEpoch b ∧ Cap.le (ringCap b) (ringCap a)
  | _, _, .ring0ToBridge =>
    ⟨by decide, ⟨by unfold Perm.le ringCap; decide, Scope.le_refl _⟩⟩
  | _, _, .bridgeToRing3B =>
    ⟨by decide, ⟨by unfold Perm.le ringCap; decide, Scope.le_refl _⟩⟩

/-- Concrete witness: the Ring 0 → Bridge → Ring 3-B OS derivation graph is a strict DAG with
zero cycles, antisymmetric reachability, and attenuated capabilities at Ring 3-B. -/
theorem ring_hierarchy_dag_witness :
    (∀ (v : RingNode) (p : Path v v), p = .nil) ∧
    (∀ {a b : RingNode}, Reachable a b → Reachable b a → a = b) ∧
    Cap.le (ringCap .ring3B) (ringCap .ring0) := by
  refine ⟨fun v p => epoch_spawn_path_eq_nil ringEpoch ringCap ring_edge_valid p,
    fun hab hba => epoch_spawn_antisymm ringEpoch ringCap ring_edge_valid hab hba, ?_⟩
  exact epoch_spawn_cap_le_of_reachable ringEpoch ringCap ring_edge_valid
    ⟨Path.cons (Path.cons .nil RingEdge.ring0ToBridge) RingEdge.bridgeToRing3B⟩

end FermixFormal.CapGraph
