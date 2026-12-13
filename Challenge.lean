/-!
# Advertised statements (`Challenge.lean`)

The standalone statement surface of `fermix-formal` for Comparator (Challenge-Solution separation).
This is the **only** file in the repository allowed to contain `sorry`.
`Solution.lean` (via `FermixFormal.Basic`) proves every theorem declared here with zero `sorry`
and zero custom axioms under the exact same fully qualified names.
-/

namespace FermixFormal

abbrev VarId := Nat
abbrev FieldId := Nat
abbrev FnId := Nat
abbrev ThreadId := Nat
abbrev Loc := Nat

inductive ParamMode where
  | letMode
  | inoutMode
  | sinkMode
  deriving DecidableEq, Repr, BEq

inductive Cap where
  | ffi
  | mem
  | asm
  | spawn
  deriving DecidableEq, Repr, BEq

abbrev CapSet := List Cap

def CapSet.has (cs : CapSet) (c : Cap) : Bool :=
  cs.contains c

def CapSet.subset (a b : CapSet) : Bool :=
  a.all (fun c => b.contains c)

inductive SyncHandle where
  | atomicI64
  | mutexI64
  | channelI64
  | joinHandle
  deriving DecidableEq, Repr, BEq

inductive NonSendHandle where
  | safeString
  | vecI64
  | mutexGuardI64
  deriving DecidableEq, Repr, BEq

inductive Ty where
  | i64
  | bool
  | unit
  | rawPtr (inner : Ty)
  | rawMutPtr (inner : Ty)
  | fixedArray (elem : Ty) (len : Nat)
  | slice (elem : Ty)
  | structTy (fields : List Ty)
  | enumTy (variants : List (List Ty))
  | sync (h : SyncHandle)
  | nonSend (h : NonSendHandle)
  deriving Repr

mutual
  def Ty.isSend : Ty → Bool
    | .i64 | .bool | .unit => true
    | .rawPtr _ | .rawMutPtr _ => false
    | .fixedArray elem _ => elem.isSend
    | .slice elem => elem.isSend
    | .structTy fields => Ty.listIsSend fields
    | .enumTy variants => Ty.variantsIsSend variants
    | .sync _ => true
    | .nonSend _ => false

  def Ty.listIsSend : List Ty → Bool
    | [] => true
    | t :: ts => t.isSend && Ty.listIsSend ts

  def Ty.variantsIsSend : List (List Ty) → Bool
    | [] => true
    | v :: vs => Ty.listIsSend v && Ty.variantsIsSend vs
end

mutual
  def Ty.containsRawPtr : Ty → Bool
    | .i64 | .bool | .unit | .sync _ | .nonSend _ => false
    | .rawPtr _ | .rawMutPtr _ => true
    | .fixedArray elem _ => elem.containsRawPtr
    | .slice elem => elem.containsRawPtr
    | .structTy fields => Ty.listContainsRawPtr fields
    | .enumTy variants => Ty.variantsContainsRawPtr variants

  def Ty.listContainsRawPtr : List Ty → Bool
    | [] => false
    | t :: ts => t.containsRawPtr || Ty.listContainsRawPtr ts

  def Ty.variantsContainsRawPtr : List (List Ty) → Bool
    | [] => false
    | v :: vs => Ty.listContainsRawPtr v || Ty.variantsContainsRawPtr vs
end

mutual
  def Ty.needsDrop : Ty → Bool
    | .i64 | .bool | .unit | .rawPtr _ | .rawMutPtr _ => false
    | .sync _ | .nonSend _ => true
    | .fixedArray elem _ => elem.needsDrop
    | .slice _ => false
    | .structTy fields => Ty.listNeedsDrop fields
    | .enumTy variants => Ty.variantsNeedsDrop variants

  def Ty.listNeedsDrop : List Ty → Bool
    | [] => false
    | t :: ts => t.needsDrop || Ty.listNeedsDrop ts

  def Ty.variantsNeedsDrop : List (List Ty) → Bool
    | [] => false
    | v :: vs => Ty.listNeedsDrop v || Ty.variantsNeedsDrop vs
end

namespace MVS

structure Place where
  root : VarId
  fields : List FieldId
  deriving DecidableEq, Repr, BEq

def Place.isPrefix (p q : Place) : Bool :=
  p.root == q.root && p.fields.isPrefixOf q.fields

def Place.overlaps (p q : Place) : Bool :=
  p.isPrefix q || q.isPrefix p

structure CallArg where
  mode : ParamMode
  place : Place
  deriving DecidableEq, Repr

def CallArgsExclusive (args : List CallArg) : Prop :=
  ∀ i j (hi : i < args.length) (hj : j < args.length),
    i ≠ j →
    (args[i].mode = .inoutMode ∨ args[j].mode = .inoutMode) →
    Place.overlaps args[i].place args[j].place = false

def Stage1InoutOnlyCheck (args : List CallArg) : Prop :=
  ∀ i j (hi : i < args.length) (hj : j < args.length),
    i ≠ j →
    (args[i].mode = .inoutMode ∧ args[j].mode = .inoutMode) →
    Place.overlaps args[i].place args[j].place = false

inductive MoveState where
  | live
  | moved
  | maybeMoved
  deriving DecidableEq, Repr, BEq

def MoveState.join : MoveState → MoveState → MoveState
  | .live, .live => .live
  | .moved, .moved => .moved
  | _, _ => .maybeMoved

def MoveState.le : MoveState → MoveState → Prop
  | .live, .live => True
  | .moved, .moved => True
  | _, .maybeMoved => True
  | _, _ => False

abbrev MoveEnv := VarId → MoveState

def MoveEnv.set (env : MoveEnv) (x : VarId) (s : MoveState) : MoveEnv :=
  fun y => if y = x then s else env y

def MoveEnv.join (e1 e2 : MoveEnv) : MoveEnv :=
  fun x => (e1 x).join (e2 x)

def MoveEnv.le (e1 e2 : MoveEnv) : Prop :=
  ∀ x, (e1 x).le (e2 x)

abbrev Store := VarId → Option Int

def Store.set (σ : Store) (x : VarId) (v : Option Int) : Store :=
  fun y => if y = x then v else σ y

def Matches (env : MoveEnv) (σ : Store) : Prop :=
  (∀ x, env x = .live → (σ x).isSome = true) ∧
  (∀ x, env x = .moved → σ x = none)

inductive Stmt where
  | skip
  | read (x : VarId)
  | assign (x : VarId) (v : Int)
  | sinkMove (x : VarId)
  | seq (s1 s2 : Stmt)
  | ite (s1 s2 : Stmt)
  | whileLoop (body : Stmt)
  deriving Repr

inductive SafetyError where
  | useAfterMove (x : VarId)
  | doubleFree (x : VarId)
  deriving DecidableEq, Repr

inductive ExecResult where
  | ok (σ : Store)
  | timeout
  | err (e : SafetyError)

def evalStmt : Nat → (Nat → Bool) → Store → Stmt → ExecResult
  | 0, _, _, _ => .timeout
  | _ + 1, _, σ, .skip => .ok σ
  | _ + 1, _, σ, .read x =>
      match σ x with
      | some _ => .ok σ
      | none => .err (.useAfterMove x)
  | _ + 1, _, σ, .assign x v => .ok (σ.set x (some v))
  | _ + 1, _, σ, .sinkMove x =>
      match σ x with
      | some _ => .ok (σ.set x none)
      | none => .err (.useAfterMove x)
  | k + 1, orb, σ, .seq s1 s2 =>
      match evalStmt k (fun n => orb (2 * n)) σ s1 with
      | .ok σ1 => evalStmt k (fun n => orb (2 * n + 1)) σ1 s2
      | .timeout => .timeout
      | .err e => .err e
  | k + 1, orb, σ, .ite s1 s2 =>
      if orb 0 then
        evalStmt k (fun n => orb (n + 1)) σ s1
      else
        evalStmt k (fun n => orb (n + 1)) σ s2
  | k + 1, orb, σ, .whileLoop body =>
      if orb 0 then
        match evalStmt k (fun n => orb (2 * n + 1)) σ body with
        | .ok σ1 => evalStmt k (fun n => orb (2 * n + 2)) σ1 (.whileLoop body)
        | .timeout => .timeout
        | .err e => .err e
      else
        .ok σ

inductive CheckStmt : MoveEnv → Stmt → MoveEnv → Prop where
  | skip (env : MoveEnv) : CheckStmt env .skip env
  | read {env : MoveEnv} {x : VarId} : env x = .live → CheckStmt env (.read x) env
  | assign (env : MoveEnv) (x : VarId) (v : Int) : CheckStmt env (.assign x v) (env.set x .live)
  | sinkMove {env : MoveEnv} {x : VarId} :
      env x = .live → CheckStmt env (.sinkMove x) (env.set x .moved)
  | seq {env env1 env2 : MoveEnv} {s1 s2 : Stmt} :
      CheckStmt env s1 env1 → CheckStmt env1 s2 env2 → CheckStmt env (.seq s1 s2) env2
  | ite {env env1 env2 : MoveEnv} {s1 s2 : Stmt} :
      CheckStmt env s1 env1 → CheckStmt env s2 env2 →
      CheckStmt env (.ite s1 s2) (MoveEnv.join env1 env2)
  | whileLoop {env envBody : MoveEnv} {body : Stmt} :
      CheckStmt env body envBody → MoveEnv.le envBody env → CheckStmt env (.whileLoop body) env

def runLifoDrops (env : MoveEnv) (σ : Store) : List VarId → Except SafetyError Store
  | [] => .ok σ
  | x :: xs =>
      match env x with
      | .moved => runLifoDrops env σ xs
      | .live =>
          match σ x with
          | some _ => runLifoDrops env (σ.set x none) xs
          | none => .error (.doubleFree x)
      | .maybeMoved =>
          match σ x with
          | some _ => runLifoDrops env (σ.set x none) xs
          | none => runLifoDrops env σ xs

end MVS

namespace Interval

abbrev I64 := BitVec 64
def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := (2 ^ 63) - 1

structure Interval where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq, Repr

def Interval.top : Interval := ⟨none, none⟩
def Interval.const (v : Int) : Interval := ⟨some v, some v⟩
def Interval.range (lo hi : Int) : Interval := ⟨some lo, some hi⟩

def Interval.contains (iv : Interval) (x : I64) : Prop :=
  (match iv.lo with | some a => a ≤ x.toInt | none => True) ∧
  (match iv.hi with | some b => x.toInt ≤ b | none => True)

def Interval.bitAnd (a b : Interval) : Interval :=
  let aNonNeg := match a.lo with | some lo => lo ≥ 0 | none => false
  let bNonNeg := match b.lo with | some lo => lo ≥ 0 | none => false
  if !aNonNeg && !bNonNeg then
    Interval.top
  else
    let aHi := if aNonNeg then a.hi.filter (· ≥ 0) else none
    let bHi := if bNonNeg then b.hi.filter (· ≥ 0) else none
    let upper := match aHi, bHi with
      | some u1, some u2 => some (min u1 u2)
      | some u, none | none, some u => some u
      | none, none => none
    ⟨some 0, upper⟩

def Interval.addWrapSound (a b : Interval) : Interval :=
  match a.lo, a.hi, b.lo, b.hi with
  | some l1, some h1, some l2, some h2 =>
      if I64_MIN ≤ l1 + l2 ∧ h1 + h2 ≤ I64_MAX then
        ⟨some (l1 + l2), some (h1 + h2)⟩
      else
        Interval.top
  | _, _, _, _ => Interval.top

def Interval.subWrapSound (a b : Interval) : Interval :=
  match a.lo, a.hi, b.lo, b.hi with
  | some l1, some h1, some l2, some h2 =>
      if I64_MIN ≤ l1 - h2 ∧ h1 - l2 ≤ I64_MAX then
        ⟨some (l1 - h2), some (h1 - l2)⟩
      else
        Interval.top
  | _, _, _, _ => Interval.top

def Interval.mulWrapSound (a b : Interval) : Interval :=
  match a.lo, a.hi, b.lo, b.hi with
  | some l1, some h1, some l2, some h2 =>
      let lo := min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2))
      let hi := max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2))
      if I64_MIN ≤ lo ∧ hi ≤ I64_MAX then
        ⟨some lo, some hi⟩
      else
        Interval.top
  | _, _, _, _ => Interval.top

def Interval.negWrapSound (a : Interval) : Interval :=
  match a.lo, a.hi with
  | some l1, some h1 =>
      if I64_MIN ≤ -h1 ∧ -l1 ≤ I64_MAX then
        ⟨some (-h1), some (-l1)⟩
      else
        Interval.top
  | _, _ => Interval.top

def checkedAdd (x y : I64) : Option I64 :=
  let s := x.toInt + y.toInt
  if I64_MIN ≤ s ∧ s ≤ I64_MAX then some (x + y) else none

def checkedSub (x y : I64) : Option I64 :=
  let d := x.toInt - y.toInt
  if I64_MIN ≤ d ∧ d ≤ I64_MAX then some (x - y) else none

def checkedMul (x y : I64) : Option I64 :=
  let p := x.toInt * y.toInt
  if I64_MIN ≤ p ∧ p ≤ I64_MAX then some (x * y) else none

def clampI64 (n : Int) : I64 :=
  if n < I64_MIN then BitVec.ofInt 64 I64_MIN
  else if n > I64_MAX then BitVec.ofInt 64 I64_MAX
  else BitVec.ofInt 64 n

def saturatingAdd (x y : I64) : I64 := clampI64 (x.toInt + y.toInt)
def saturatingSub (x y : I64) : I64 := clampI64 (x.toInt - y.toInt)
def saturatingMul (x y : I64) : I64 := clampI64 (x.toInt * y.toInt)

inductive CmpOp where
  | lt | le | eq | ne | ge | gt
  deriving DecidableEq, Repr

def CmpOp.evalConcrete (op : CmpOp) (x y : I64) : Bool :=
  match op with
  | .lt => decide (x.toInt < y.toInt)
  | .le => decide (x.toInt ≤ y.toInt)
  | .eq => decide (x.toInt = y.toInt)
  | .ne => decide (x.toInt ≠ y.toInt)
  | .ge => decide (x.toInt ≥ y.toInt)
  | .gt => decide (x.toInt > y.toInt)

inductive ContractVerdict where
  | proven
  | violated
  | unknown
  deriving DecidableEq, Repr

def evalLt (a b : Interval) : ContractVerdict :=
  match a.hi, b.lo with
  | some ah, some bl =>
      if ah < bl then .proven
      else match a.lo, b.hi with
        | some al, some bh => if al ≥ bh then .violated else .unknown
        | _, _ => .unknown
  | _, _ =>
      match a.lo, b.hi with
      | some al, some bh => if al ≥ bh then .violated else .unknown
      | _, _ => .unknown

def evalLe (a b : Interval) : ContractVerdict :=
  match a.hi, b.lo with
  | some ah, some bl =>
      if ah ≤ bl then .proven
      else match a.lo, b.hi with
        | some al, some bh => if al > bh then .violated else .unknown
        | _, _ => .unknown
  | _, _ =>
      match a.lo, b.hi with
      | some al, some bh => if al > bh then .violated else .unknown
      | _, _ => .unknown

def evalEq (a b : Interval) : ContractVerdict :=
  match a.lo, a.hi, b.lo, b.hi with
  | some al, some ah, some bl, some bh =>
      if al = ah ∧ bl = bh ∧ al = bl then .proven
      else if ah < bl ∨ bh < al then .violated
      else .unknown
  | _, some ah, some bl, _ => if ah < bl then .violated else .unknown
  | some al, _, _, some bh => if bh < al then .violated else .unknown
  | _, _, _, _ => .unknown

def evalCmp (op : CmpOp) (a b : Interval) : ContractVerdict :=
  match op with
  | .lt => evalLt a b
  | .le => evalLe a b
  | .gt => evalLt b a
  | .ge => evalLe b a
  | .eq => evalEq a b
  | .ne =>
      match evalEq a b with
      | .proven => .violated
      | .violated => .proven
      | .unknown => .unknown

end Interval

namespace Capabilities

structure FnDecl where
  caps : CapSet
  rawEffects : List Cap
  callees : List FnId
  deriving Repr

abbrev Program := FnId → FnDecl

def CapsWellFormed (P : Program) : Prop :=
  ∀ f : FnId,
    (∀ c ∈ (P f).rawEffects, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).callees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

inductive CallsReach (P : Program) : FnId → FnId → Prop where
  | refl (f : FnId) : CallsReach P f f
  | step {f g h : FnId} : g ∈ (P f).callees → CallsReach P g h → CallsReach P f h

abbrev ThreadHeap := Loc → Option ThreadId
abbrev ThreadLocals := ThreadId → VarId → Option (Loc × Ty)

structure ConcState where
  heap : ThreadHeap
  locals : ThreadLocals

def DisjointOwned (st : ConcState) : Prop :=
  (∀ t x loc ty, st.locals t x = some (loc, ty) → st.heap loc = some t) ∧
  (∀ t1 x1 t2 x2 loc ty1 ty2,
    st.locals t1 x1 = some (loc, ty1) →
    st.locals t2 x2 = some (loc, ty2) →
    t1 = t2 ∧ x1 = x2)

def sinkTransfer (st : ConcState) (tSrc : ThreadId) (xSrc : VarId)
    (tDst : ThreadId) (xDst : VarId) : Option ConcState :=
  match st.locals tSrc xSrc, st.locals tDst xDst with
  | some (loc, ty), none =>
      if ty.isSend then
        some {
          heap := fun l => if l = loc then some tDst else st.heap l
          locals := fun t x =>
            if t = tSrc ∧ x = xSrc then none
            else if t = tDst ∧ x = xDst then some (loc, ty)
            else st.locals t x
        }
      else none
  | _, _ => none

structure MultiCapFnDecl where
  caps : CapSet
  rawBlocks : List CapSet
  callees : List FnId
  deriving Repr

abbrev MultiCapProgram := FnId → MultiCapFnDecl

def MultiCapsWellFormed (P : MultiCapProgram) : Prop :=
  ∀ f : FnId,
    (∀ S ∈ (P f).rawBlocks, ∀ c ∈ S, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).callees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

inductive MultiCallsReach (P : MultiCapProgram) : FnId → FnId → Prop where
  | refl (f : FnId) : MultiCallsReach P f f
  | step {f g h : FnId} : g ∈ (P f).callees → MultiCallsReach P g h → MultiCallsReach P f h

inductive MemIntrinsic where
  | ptrOf
  | ptrMut
  | intToPtr
  | volatileRead
  | volatileWrite
  deriving DecidableEq, Repr, BEq

inductive ExprOp where
  | safeArith
  | safeCastIntToInt
  | memIntrinsic (op : MemIntrinsic)
  | asmBlock
  | ffiCall
  deriving DecidableEq, Repr, BEq

def ExprOp.requiredCaps : ExprOp → CapSet
  | .safeArith => []
  | .safeCastIntToInt => []
  | .memIntrinsic _ => [.mem]
  | .asmBlock => [.asm]
  | .ffiCall => [.ffi]

def ExprOp.forgesRawPtrOrMMIO : ExprOp → Bool
  | .memIntrinsic _ => true
  | _ => false

structure IntrinsicFnDecl where
  caps : CapSet
  ops : List ExprOp
  callees : List FnId
  deriving Repr

abbrev IntrinsicProgram := FnId → IntrinsicFnDecl

def IntrinsicProgWellFormed (P : IntrinsicProgram) : Prop :=
  ∀ f : FnId,
    (∀ op ∈ (P f).ops, ∀ c ∈ op.requiredCaps, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).callees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

inductive IntrinsicCallsReach (P : IntrinsicProgram) : FnId → FnId → Prop where
  | refl (f : FnId) : IntrinsicCallsReach P f f
  | step {f g h : FnId} :
      g ∈ (P f).callees → IntrinsicCallsReach P g h → IntrinsicCallsReach P f h

end Capabilities

namespace Projection

structure ScopeState where
  liveOwners : VarId → Bool
  activeProjections : List VarId

def ProjectionsLive (sc : ScopeState) : Prop :=
  ∀ owner ∈ sc.activeProjections, sc.liveOwners owner = true

inductive ScopeOp where
  | enterProjection (owner : VarId)
  | exitProjection (owner : VarId)
  | dropOwner (owner : VarId)
  deriving DecidableEq, Repr

def stepScope (sc : ScopeState) (op : ScopeOp) : Option ScopeState :=
  match op with
  | .enterProjection owner =>
      if sc.liveOwners owner then
        some { sc with activeProjections := owner :: sc.activeProjections }
      else none
  | .exitProjection owner =>
      match sc.activeProjections with
      | o :: rest =>
          if o = owner then some { sc with activeProjections := rest } else none
      | [] => none
  | .dropOwner owner =>
      if owner ∈ sc.activeProjections then none
      else some { sc with liveOwners := fun v => if v = owner then false else sc.liveOwners v }

end Projection

namespace Generics

abbrev TypeParamId := Nat
abbrev InterfaceId := Nat
abbrev MethodId := Nat
abbrev ConcreteTyId := Nat

inductive IfaceTy where
  | selfTy
  | concrete (c : ConcreteTyId)
  | unit
  | i64
  | bool
  deriving DecidableEq, Repr, BEq

inductive GenTy where
  | concrete (c : ConcreteTyId)
  | param (p : TypeParamId)
  | unit
  | i64
  | bool
  deriving DecidableEq, Repr, BEq

def IfaceTy.instParam (p : TypeParamId) : IfaceTy → GenTy
  | .selfTy => .param p
  | .concrete c => .concrete c
  | .unit => .unit
  | .i64 => .i64
  | .bool => .bool

def IfaceTy.instConcrete (c : ConcreteTyId) : IfaceTy → GenTy
  | .selfTy => .concrete c
  | .concrete c' => .concrete c'
  | .unit => .unit
  | .i64 => .i64
  | .bool => .bool

def GenTy.subst (σ : TypeParamId → ConcreteTyId) : GenTy → GenTy
  | .param p => .concrete (σ p)
  | .concrete c => .concrete c
  | .unit => .unit
  | .i64 => .i64
  | .bool => .bool

structure MethodSig where
  id : MethodId
  paramTy : IfaceTy
  retTy : IfaceTy
  deriving DecidableEq, Repr, BEq

structure ConcreteMethodSig where
  id : MethodId
  paramTy : GenTy
  retTy : GenTy
  deriving DecidableEq, Repr, BEq

def MethodSig.instConcrete (c : ConcreteTyId) (ms : MethodSig) : ConcreteMethodSig :=
  ⟨ms.id, ms.paramTy.instConcrete c, ms.retTy.instConcrete c⟩

abbrev InterfaceTable := InterfaceId → List MethodSig

structure GenericBound where
  param : TypeParamId
  iface : InterfaceId
  deriving DecidableEq, Repr, BEq

structure ImplRegistry where
  hasMethod : ConcreteTyId → ConcreteMethodSig → Prop

def Conforms (ifaces : InterfaceTable) (impls : ImplRegistry)
    (c : ConcreteTyId) (iface : InterfaceId) : Prop :=
  ∀ ms ∈ ifaces iface, impls.hasMethod c (ms.instConcrete c)

inductive GenExpr where
  | litI64 (n : Int)
  | litBool (b : Bool)
  | var (x : VarId)
  | callMethod (recv : GenExpr) (iface : InterfaceId) (ms : MethodSig) (arg : GenExpr)
  | seq (e1 e2 : GenExpr)
  deriving Repr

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

end Generics

namespace ResilientABI

def FMX1_MAGIC : BitVec 32 := 0x31584D46#32

structure VWT where
  magic : BitVec 32
  size : Nat
  align : Nat
  fieldOffset : FieldId → Option Nat
  fieldSize : FieldId → Option Nat
  hasDestructor : Bool
  destroySymbol : Option Nat

def VWTValid (v : VWT) : Prop :=
  v.magic = FMX1_MAGIC ∧
  0 < v.align ∧
  v.size % v.align = 0 ∧
  (∀ fid, (v.fieldOffset fid).isSome = (v.fieldSize fid).isSome) ∧
  (∀ fid off sz, v.fieldOffset fid = some off → v.fieldSize fid = some sz → off + sz ≤ v.size) ∧
  (∀ f1 f2 off1 sz1 off2 sz2,
    f1 ≠ f2 →
    v.fieldOffset f1 = some off1 → v.fieldSize f1 = some sz1 →
    v.fieldOffset f2 = some off2 → v.fieldSize f2 = some sz2 →
    off1 + sz1 ≤ off2 ∨ off2 + sz2 ≤ off1) ∧
  (v.hasDestructor = true → v.destroySymbol.isSome = true)

def ABICompatibleEvolution (v1 v2 : VWT) (clientFields : List FieldId) : Prop :=
  VWTValid v1 ∧
  VWTValid v2 ∧
  (∀ fid ∈ clientFields, ∀ sz, v1.fieldSize fid = some sz → v2.fieldSize fid = some sz)

def exampleVWTv1 : VWT where
  magic := FMX1_MAGIC
  size := 16
  align := 8
  fieldOffset := fun f => if f = 0 then some 0 else if f = 1 then some 8 else none
  fieldSize := fun f => if f = 0 then some 8 else if f = 1 then some 8 else none
  hasDestructor := false
  destroySymbol := none

def exampleVWTv2 : VWT where
  magic := FMX1_MAGIC
  size := 24
  align := 8
  fieldOffset := fun f =>
    if f = 1 then some 0 else if f = 2 then some 8 else if f = 0 then some 16 else none
  fieldSize := fun f =>
    if f = 1 then some 8 else if f = 2 then some 4 else if f = 0 then some 8 else none
  hasDestructor := true
  destroySymbol := some 1001

end ResilientABI

namespace EmitLean

def OBLIGATION_SCHEMA_VERSION : String := "fmx-lean-v1"

structure VarBound where
  varId : VarId
  interval : Interval.Interval
  deriving DecidableEq, Repr

structure ProofObligation where
  id : Nat
  schemaVersion : String
  hyps : List VarBound
  op : Interval.CmpOp
  lhs : VarId
  rhs : VarId
  deriving DecidableEq, Repr

def EnvSatisfies (hyps : List VarBound) (ρ : VarId → Interval.I64) : Prop :=
  ∀ b ∈ hyps, b.interval.contains (ρ b.varId)

def ObligationHolds (ob : ProofObligation) : Prop :=
  ∀ ρ : VarId → Interval.I64,
    EnvSatisfies ob.hyps ρ → ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true

def NeedsExport (verdict : Interval.ContractVerdict) : Bool :=
  verdict == .unknown

end EmitLean

/-! ## Advertised Theorems (Discharged in `Solution.lean` / `FermixFormal.Basic`) -/

theorem send_no_raw_ptr (t : Ty) (h : t.isSend = true) : t.containsRawPtr = false := by
  sorry

theorem enum_raw_ptr_not_send :
    (Ty.enumTy [[Ty.i64], [Ty.rawMutPtr Ty.i64]]).isSend = false := by
  sorry

theorem exclusivity_forbids_rw_and_ww_alias {args : List MVS.CallArg}
    (hex : MVS.CallArgsExclusive args)
    {i j : Nat} {hi : i < args.length} {hj : j < args.length}
    (hne : i ≠ j) (hov : MVS.Place.overlaps args[i].place args[j].place = true) :
    args[i].mode ≠ .inoutMode ∧ args[j].mode ≠ .inoutMode := by
  sorry

theorem stage1_inout_only_misses_rw_alias :
    let x : MVS.Place := ⟨0, []⟩
    let args : List MVS.CallArg := [⟨.inoutMode, x⟩, ⟨.letMode, x⟩]
    MVS.Stage1InoutOnlyCheck args ∧ ¬ MVS.CallArgsExclusive args := by
  sorry

theorem sink_flow_soundness {s : MVS.Stmt} {env env' : MVS.MoveEnv}
    (hchk : MVS.CheckStmt env s env') :
    ∀ k orb σ, MVS.Matches env σ →
      match MVS.evalStmt k orb σ s with
      | .ok σ' => MVS.Matches env' σ'
      | .timeout => True
      | .err _ => False := by
  sorry

theorem single_pass_while_unsound_witness :
    let env0 : MVS.MoveEnv := fun _ => .live
    let σ0 : MVS.Store := fun _ => some 42
    let loopStmt : MVS.Stmt := .whileLoop (.sinkMove 0)
    (MVS.evalStmt 5 (fun _ => true) σ0 loopStmt = .err (.useAfterMove 0)) ∧
    (¬ ∃ env', MVS.CheckStmt env0 loopStmt env') := by
  sorry

theorem lifo_drop_sound {env : MVS.MoveEnv} {locals : List VarId}
    (hnodup : locals.Nodup) :
    ∀ {σ : MVS.Store}, MVS.Matches env σ →
      ∃ σ', MVS.runLifoDrops env σ locals = .ok σ' ∧
            (∀ x ∈ locals, σ' x = none) ∧
            (∀ x ∉ locals, σ' x = σ x) := by
  sorry

theorem bit_and_nonneg_sound (x c : Interval.I64) (hc : 0 ≤ c.toInt) :
    0 ≤ (x &&& c).toInt ∧ (x &&& c).toInt ≤ c.toInt := by
  sorry

theorem bit_and_interval_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.bitAnd b).contains (x &&& y) := by
  sorry

theorem add_wrap_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.addWrapSound b).contains (x + y) := by
  sorry

theorem unbounded_add_unsound_under_fwrapv :
    let x : Interval.I64 := BitVec.ofInt 64 Interval.I64_MAX
    let y : Interval.I64 := BitVec.ofInt 64 1
    let ivX := Interval.Interval.range 1 Interval.I64_MAX
    let ivY := Interval.Interval.const 1
    let naiveSum := Interval.Interval.range (1 + 1) (Interval.I64_MAX + 1)
    ivX.contains x ∧ ivY.contains y ∧ ¬ naiveSum.contains (x + y) ∧ (x + y).toInt < 0 := by
  sorry

theorem eval_cmp_sound (op : Interval.CmpOp) (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (Interval.evalCmp op a b = .proven → op.evalConcrete x y = true) ∧
    (Interval.evalCmp op a b = .violated → op.evalConcrete x y = false) := by
  sorry

theorem capability_confinement {P : Capabilities.Program} (hwf : Capabilities.CapsWellFormed P)
    {f g : FnId} (hreach : Capabilities.CallsReach P f g) {c : Cap}
    (heff : c ∈ (P g).rawEffects) :
    c ∈ (P f).caps := by
  sorry

theorem send_sink_preserves_disjoint_ownership
    {st st' : Capabilities.ConcState} {tSrc tDst : ThreadId} {xSrc xDst : VarId}
    (hinv : Capabilities.DisjointOwned st)
    (htr : Capabilities.sinkTransfer st tSrc xSrc tDst xDst = some st') :
    Capabilities.DisjointOwned st' := by
  sorry

theorem projection_never_dangles {sc sc' : Projection.ScopeState} {op : Projection.ScopeOp}
    (hlive : Projection.ProjectionsLive sc) (hstep : Projection.stepScope sc op = some sc') :
    Projection.ProjectionsLive sc' := by
  sorry

theorem sub_wrap_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.subWrapSound b).contains (x - y) := by
  sorry

theorem mul_wrap_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.mulWrapSound b).contains (x * y) := by
  sorry

theorem neg_wrap_sound (a : Interval.Interval) (x : Interval.I64) (hx : a.contains x) :
    a.negWrapSound.contains (-x) := by
  sorry

theorem checked_add_spec (x y : Interval.I64) :
    (∀ r, Interval.checkedAdd x y = some r →
      r.toInt = x.toInt + y.toInt ∧
      Interval.I64_MIN ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt ≤ Interval.I64_MAX) ∧
    (Interval.checkedAdd x y = none ↔
      x.toInt + y.toInt < Interval.I64_MIN ∨ x.toInt + y.toInt > Interval.I64_MAX) := by
  sorry

theorem checked_sub_spec (x y : Interval.I64) :
    (∀ r, Interval.checkedSub x y = some r →
      r.toInt = x.toInt - y.toInt ∧
      Interval.I64_MIN ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ Interval.I64_MAX) ∧
    (Interval.checkedSub x y = none ↔
      x.toInt - y.toInt < Interval.I64_MIN ∨ x.toInt - y.toInt > Interval.I64_MAX) := by
  sorry

theorem checked_mul_spec (x y : Interval.I64) :
    (∀ r, Interval.checkedMul x y = some r →
      r.toInt = x.toInt * y.toInt ∧
      Interval.I64_MIN ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ Interval.I64_MAX) ∧
    (Interval.checkedMul x y = none ↔
      x.toInt * y.toInt < Interval.I64_MIN ∨ x.toInt * y.toInt > Interval.I64_MAX) := by
  sorry

theorem saturating_add_spec (x y : Interval.I64) :
    (Interval.saturatingAdd x y).toInt =
      max Interval.I64_MIN (min Interval.I64_MAX (x.toInt + y.toInt)) := by
  sorry

theorem saturating_sub_spec (x y : Interval.I64) :
    (Interval.saturatingSub x y).toInt =
      max Interval.I64_MIN (min Interval.I64_MAX (x.toInt - y.toInt)) := by
  sorry

theorem saturating_mul_spec (x y : Interval.I64) :
    (Interval.saturatingMul x y).toInt =
      max Interval.I64_MIN (min Interval.I64_MAX (x.toInt * y.toInt)) := by
  sorry

theorem multi_cap_confinement {P : Capabilities.MultiCapProgram}
    (hwf : Capabilities.MultiCapsWellFormed P)
    {f g : FnId} (hreach : Capabilities.MultiCallsReach P f g) {S : CapSet}
    (hblk : S ∈ (P g).rawBlocks) :
    ∀ c ∈ S, c ∈ (P f).caps := by
  sorry

theorem pure_safe_no_raw_ptr_or_mmio {P : Capabilities.IntrinsicProgram}
    (hwf : Capabilities.IntrinsicProgWellFormed P)
    {f g : FnId} (hnomem : Cap.mem ∉ (P f).caps)
    (hreach : Capabilities.IntrinsicCallsReach P f g) {op : Capabilities.ExprOp}
    (hop : op ∈ (P g).ops) :
    op.forgesRawPtrOrMMIO = false := by
  sorry

theorem definition_site_generic_soundness
    {ifaces : Generics.InterfaceTable} {impls : Generics.ImplRegistry}
    {bounds : List Generics.GenericBound} {Γ : VarId → Generics.GenTy}
    {e : Generics.GenExpr} {ty : Generics.GenTy}
    (hchk : Generics.CheckGenExpr ifaces bounds Γ e ty)
    {σ : Generics.TypeParamId → Generics.ConcreteTyId}
    (hconf : ∀ b ∈ bounds, Generics.Conforms ifaces impls (σ b.param) b.iface) :
    Generics.CheckMonoExpr impls (fun x => (Γ x).subst σ) e (ty.subst σ) := by
  sorry

theorem vwt_evolution_field_access_safe
    {v1 v2 : ResilientABI.VWT} {clientFields : List FieldId}
    (hevo : ResilientABI.ABICompatibleEvolution v1 v2 clientFields)
    {fid : FieldId} {sz : Nat}
    (hmem : fid ∈ clientFields) (hsz1 : v1.fieldSize fid = some sz) :
    ∃ off2,
      v2.fieldOffset fid = some off2 ∧
      v2.fieldSize fid = some sz ∧
      off2 + sz ≤ v2.size ∧
      (∀ fid' off2' sz',
        fid' ≠ fid →
        v2.fieldOffset fid' = some off2' →
        v2.fieldSize fid' = some sz' →
        off2 + sz ≤ off2' ∨ off2' + sz' ≤ off2) := by
  sorry

theorem vwt_evolution_destructor_safe {v : ResilientABI.VWT}
    (hv : ResilientABI.VWTValid v) (hd : v.hasDestructor = true) :
    ∃ sym, v.destroySymbol = some sym := by
  sorry

theorem vwt_reorder_and_add_field_safe :
    ResilientABI.ABICompatibleEvolution ResilientABI.exampleVWTv1 ResilientABI.exampleVWTv2 [0, 1] := by
  sorry

theorem emit_lean_discharge_sound {ob : EmitLean.ProofObligation}
    (hdis : EmitLean.ObligationHolds ob)
    {ρ : VarId → Interval.I64} (henv : EmitLean.EnvSatisfies ob.hyps ρ) :
    ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true := by
  sorry

theorem emit_lean_proven_implies_obligation_holds
    {ob : EmitLean.ProofObligation} {ivL ivR : Interval.Interval}
    (hl : ⟨ob.lhs, ivL⟩ ∈ ob.hyps) (hr : ⟨ob.rhs, ivR⟩ ∈ ob.hyps)
    (hprov : Interval.evalCmp ob.op ivL ivR = .proven) :
    EmitLean.ObligationHolds ob := by
  sorry

theorem emit_lean_unknown_needs_export :
    EmitLean.NeedsExport
      (Interval.evalCmp .lt (Interval.Interval.range 0 10) (Interval.Interval.range 5 15)) = true := by
  sorry

end FermixFormal
