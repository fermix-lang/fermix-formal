import FermixFormal.Types

/-!
# `FermixFormal.Generics` — Definition-Site Generic Bound Soundness (ADR-02)

Formalizes Fermix's ADR-02 definition-site generic checking:
- Generic functions declare explicit `where T: Interface` bounds.
- Method calls on a type parameter `T` are checked at the **definition site** strictly against
  the methods declared in `Interface` (parameterized over `Self`).
- Proves (`definition_site_generic_soundness`): if a generic expression type-checks at its
  definition site under `bounds`, then for **every** concrete type substitution `σ` whose
  target types conform to every bound in `bounds`, monomorphization produces a well-typed
  concrete expression with zero missing-method or signature-mismatch errors.
-/

namespace FermixFormal.Generics

abbrev TypeParamId := Nat
abbrev InterfaceId := Nat
abbrev MethodId := Nat
abbrev ConcreteTyId := Nat

/-- Types appearing in an `interface` method signature (`selfTy` denotes `Self`). -/
inductive IfaceTy where
  | selfTy
  | concrete (c : ConcreteTyId)
  | unit
  | i64
  | bool
  deriving DecidableEq, Repr, BEq

/-- Core types in a generic function body (concrete types, primitives, or type parameters). -/
inductive GenTy where
  | concrete (c : ConcreteTyId)
  | param (p : TypeParamId)
  | unit
  | i64
  | bool
  deriving DecidableEq, Repr, BEq

/-- Instantiate `Self` in an interface signature with a generic type parameter `p`. -/
def IfaceTy.instParam (p : TypeParamId) : IfaceTy → GenTy
  | .selfTy => .param p
  | .concrete c => .concrete c
  | .unit => .unit
  | .i64 => .i64
  | .bool => .bool

/-- Instantiate `Self` in an interface signature with a concrete type `c`. -/
def IfaceTy.instConcrete (c : ConcreteTyId) : IfaceTy → GenTy
  | .selfTy => .concrete c
  | .concrete c' => .concrete c'
  | .unit => .unit
  | .i64 => .i64
  | .bool => .bool

/-- Monomorphization substitution mapping every type parameter `p` to a concrete type `σ p`. -/
def GenTy.subst (σ : TypeParamId → ConcreteTyId) : GenTy → GenTy
  | .param p => .concrete (σ p)
  | .concrete c => .concrete c
  | .unit => .unit
  | .i64 => .i64
  | .bool => .bool

theorem IfaceTy.instParam_subst (t : IfaceTy) (p : TypeParamId) (σ : TypeParamId → ConcreteTyId) :
    (t.instParam p).subst σ = t.instConcrete (σ p) := by
  cases t <;> rfl

/-- Abstract method signature declared on an `interface`. -/
structure MethodSig where
  id : MethodId
  paramTy : IfaceTy
  retTy : IfaceTy
  deriving DecidableEq, Repr, BEq

/-- Monomorphized concrete method signature on a concrete type `c`. -/
structure ConcreteMethodSig where
  id : MethodId
  paramTy : GenTy
  retTy : GenTy
  deriving DecidableEq, Repr, BEq

def MethodSig.instConcrete (c : ConcreteTyId) (ms : MethodSig) : ConcreteMethodSig :=
  ⟨ms.id, ms.paramTy.instConcrete c, ms.retTy.instConcrete c⟩

/-- Global table mapping each `InterfaceId` to its required method signatures. -/
abbrev InterfaceTable := InterfaceId → List MethodSig

/-- A `where T: Interface` bound on a generic declaration. -/
structure GenericBound where
  param : TypeParamId
  iface : InterfaceId
  deriving DecidableEq, Repr, BEq

/-- Registry of concrete `impl` methods available for monomorphized types. -/
structure ImplRegistry where
  hasMethod : ConcreteTyId → ConcreteMethodSig → Prop

/-- Concrete type `c` conforms to `iface` iff it implements every required method signature. -/
def Conforms (ifaces : InterfaceTable) (impls : ImplRegistry)
    (c : ConcreteTyId) (iface : InterfaceId) : Prop :=
  ∀ ms ∈ ifaces iface, impls.hasMethod c (ms.instConcrete c)

/-- Core generic expression syntax with interface-bounded method dispatch. -/
inductive GenExpr where
  | litI64 (n : Int)
  | litBool (b : Bool)
  | var (x : VarId)
  | callMethod (recv : GenExpr) (iface : InterfaceId) (ms : MethodSig) (arg : GenExpr)
  | seq (e1 e2 : GenExpr)
  deriving Repr

/-- Definition-site typing judgment (ADR-02): method calls on `.param p` require
`⟨p, iface⟩ ∈ bounds` and `ms ∈ ifaces iface`. -/
inductive CheckGenExpr (ifaces : InterfaceTable) (bounds : List GenericBound)
    (Γ : VarId → GenTy) : GenExpr → GenTy → Prop where
  | litI64 (n : Int) : CheckGenExpr ifaces bounds Γ (.litI64 n) .i64
  | litBool (b : Bool) : CheckGenExpr ifaces bounds Γ (.litBool b) .bool
  | var (x : VarId) : CheckGenExpr ifaces bounds Γ (.var x) (Γ x)
  | callMethod {recv arg : GenExpr} {p : TypeParamId} {iface : InterfaceId} {ms : MethodSig} :
      CheckGenExpr ifaces bounds Γ recv (.param p) →
      ⟨p, iface⟩ ∈ bounds →
      ms ∈ ifaces iface →
      CheckGenExpr ifaces bounds Γ arg (ms.paramTy.instParam p) →
      CheckGenExpr ifaces bounds Γ (.callMethod recv iface ms arg) (ms.retTy.instParam p)
  | seq {e1 e2 : GenExpr} {t1 t2 : GenTy} :
      CheckGenExpr ifaces bounds Γ e1 t1 →
      CheckGenExpr ifaces bounds Γ e2 t2 →
      CheckGenExpr ifaces bounds Γ (.seq e1 e2) t2

/-- Monomorphized concrete typing judgment: every method call resolves directly in `impls`. -/
inductive CheckMonoExpr (impls : ImplRegistry) (Γ : VarId → GenTy) : GenExpr → GenTy → Prop where
  | litI64 (n : Int) : CheckMonoExpr impls Γ (.litI64 n) .i64
  | litBool (b : Bool) : CheckMonoExpr impls Γ (.litBool b) .bool
  | var (x : VarId) : CheckMonoExpr impls Γ (.var x) (Γ x)
  | callMethod {recv arg : GenExpr} {c : ConcreteTyId} {iface : InterfaceId} {ms : MethodSig} :
      CheckMonoExpr impls Γ recv (.concrete c) →
      impls.hasMethod c (ms.instConcrete c) →
      CheckMonoExpr impls Γ arg (ms.paramTy.instConcrete c) →
      CheckMonoExpr impls Γ (.callMethod recv iface ms arg) (ms.retTy.instConcrete c)
  | seq {e1 e2 : GenExpr} {t1 t2 : GenTy} :
      CheckMonoExpr impls Γ e1 t1 →
      CheckMonoExpr impls Γ e2 t2 →
      CheckMonoExpr impls Γ (.seq e1 e2) t2

/-- Main Theorem (ADR-02 Definition-Site Generic Bound Soundness):
If `e` passes definition-site generic checking under `bounds`, then for any instantiation `σ`
satisfying every bound in `bounds`, `e` is well-typed in the monomorphized concrete semantics
with type `ty.subst σ`. -/
theorem definition_site_generic_soundness
    {ifaces : InterfaceTable} {impls : ImplRegistry} {bounds : List GenericBound}
    {Γ : VarId → GenTy} {e : GenExpr} {ty : GenTy}
    (hchk : CheckGenExpr ifaces bounds Γ e ty)
    {σ : TypeParamId → ConcreteTyId}
    (hconf : ∀ b ∈ bounds, Conforms ifaces impls (σ b.param) b.iface) :
    CheckMonoExpr impls (fun x => (Γ x).subst σ) e (ty.subst σ) := by
  induction hchk with
  | litI64 n => exact CheckMonoExpr.litI64 n
  | litBool b => exact CheckMonoExpr.litBool b
  | var x => exact CheckMonoExpr.var x
  | callMethod _ hbound hms _ ihRecv ihArg =>
      have himpl := hconf _ hbound _ hms
      rw [IfaceTy.instParam_subst] at ihArg ⊢
      exact CheckMonoExpr.callMethod ihRecv himpl ihArg
  | seq _ _ ih1 ih2 =>
      exact CheckMonoExpr.seq ih1 ih2

end FermixFormal.Generics
