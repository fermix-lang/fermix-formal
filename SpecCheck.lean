import FermixFormalCore

/-!
# `SpecCheck` — Read-only definition lock, statement lock, and concrete anchors

Compiled in CI with `-KwarningAsError=true`.  Every `example` below fails to typecheck if any
core definition is weakened, abstracted, or altered, or if any proved theorem drifts from its
advertised statement.
-/

/-! ## `FermixFormal.Types` -/

namespace SpecCheck.Types

open FermixFormal

example (cs : CapSet) (c : Cap) : cs.has c = cs.contains c := rfl
example (t : Ty) (h : t.isSend = true) : t.containsRawPtr = false :=
  FermixFormal.Types.send_no_raw_ptr t h
example : (Ty.enumTy [[Ty.i64], [Ty.rawMutPtr Ty.i64]]).isSend = false :=
  FermixFormal.Types.enum_raw_ptr_not_send
example : (Ty.structTy [Ty.i64, Ty.sync .atomicI64]).isSend = true := by decide
example : (Ty.structTy [Ty.i64, Ty.nonSend .vecI64]).isSend = false := by decide
example : (Ty.nonSend .safeString).needsDrop = true := by decide

end SpecCheck.Types

/-! ## `FermixFormal.MVS` -/

namespace SpecCheck.MVS

open FermixFormal
open FermixFormal.MVS

example (p q : Place) : p.overlaps q = (p.isPrefix q || q.isPrefix p) := rfl
example (a b : MoveState) : MoveEnv.join (fun _ => a) (fun _ => b) 0 = a.join b := rfl

example {args : List CallArg} (hex : CallArgsExclusive args)
    {i j : Nat} {hi : i < args.length} {hj : j < args.length}
    (hne : i ≠ j) (hov : Place.overlaps args[i].place args[j].place = true) :
    args[i].mode ≠ .inoutMode ∧ args[j].mode ≠ .inoutMode :=
  FermixFormal.MVS.exclusivity_forbids_rw_and_ww_alias hex hne hov

example :
    let x : Place := ⟨0, []⟩
    let args : List CallArg := [⟨.inoutMode, x⟩, ⟨.letMode, x⟩]
    Stage1InoutOnlyCheck args ∧ ¬ CallArgsExclusive args :=
  FermixFormal.MVS.stage1_inout_only_misses_rw_alias

example {s : Stmt} {env env' : MoveEnv} (hchk : CheckStmt env s env') :
    ∀ k orb σ, Matches env σ →
      match evalStmt k orb σ s with
      | .ok σ' => Matches env' σ'
      | .timeout => True
      | .err _ => False :=
  FermixFormal.MVS.sink_flow_soundness hchk

example :
    let env0 : MoveEnv := fun _ => .live
    let σ0 : Store := fun _ => some 42
    let loopStmt : Stmt := .whileLoop (.sinkMove 0)
    (evalStmt 5 (fun _ => true) σ0 loopStmt = .err (.useAfterMove 0)) ∧
    (¬ ∃ env', CheckStmt env0 loopStmt env') :=
  FermixFormal.MVS.single_pass_while_unsound_witness

example {env : MoveEnv} {locals : List VarId} (hnodup : locals.Nodup) :
    ∀ {σ : Store}, Matches env σ →
      ∃ σ', runLifoDrops env σ locals = .ok σ' ∧
            (∀ x ∈ locals, σ' x = none) ∧
            (∀ x ∉ locals, σ' x = σ x) :=
  FermixFormal.MVS.lifo_drop_sound hnodup

example : Place.overlaps ⟨0, [1]⟩ ⟨0, [2]⟩ = false := by decide
example : Place.overlaps ⟨0, []⟩ ⟨0, [1]⟩ = true := by decide

end SpecCheck.MVS

/-! ## `FermixFormal.Interval` -/

namespace SpecCheck.Interval

open FermixFormal.Interval

example : I64_MIN = -(2 ^ 63) := rfl
example : I64_MAX = (2 ^ 63) - 1 := rfl

example (x c : I64) (hc : 0 ≤ c.toInt) :
    0 ≤ (x &&& c).toInt ∧ (x &&& c).toInt ≤ c.toInt :=
  FermixFormal.Interval.bit_and_nonneg_sound x c hc

example (i mask : I64) (len : Int) (h0 : 0 ≤ mask.toInt) (hl : mask.toInt < len) :
    0 ≤ (i &&& mask).toInt ∧ (i &&& mask).toInt < len :=
  FermixFormal.Interval.bit_and_bounds_elim i mask len h0 hl

example (a b : Interval) (x y : I64) (hx : a.contains x) (hy : b.contains y) :
    (a.bitAnd b).contains (x &&& y) :=
  FermixFormal.Interval.bit_and_interval_sound a b x y hx hy

example (x y : I64) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    0 ≤ (x ||| y).toInt ∧ (x ||| y).toInt ≤ x.toInt + y.toInt :=
  FermixFormal.Interval.bit_or_nonneg_sound x y hx hy

example (x y : I64) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    0 ≤ (x ^^^ y).toInt ∧ (x ^^^ y).toInt ≤ x.toInt + y.toInt :=
  FermixFormal.Interval.bit_xor_nonneg_sound x y hx hy

example (a b : Interval) (x y : I64) (hx : a.contains x) (hy : b.contains y) :
    (a.addWrapSound b).contains (x + y) :=
  FermixFormal.Interval.add_wrap_sound a b x y hx hy

example :
    let x : I64 := BitVec.ofInt 64 I64_MAX
    let y : I64 := BitVec.ofInt 64 1
    let ivX := Interval.range 1 I64_MAX
    let ivY := Interval.const 1
    let naiveSum := Interval.range (1 + 1) (I64_MAX + 1)
    ivX.contains x ∧ ivY.contains y ∧ ¬ naiveSum.contains (x + y) ∧ (x + y).toInt < 0 :=
  FermixFormal.Interval.unbounded_add_unsound_under_fwrapv

example (op : CmpOp) (a b : Interval) (x y : I64) (hx : a.contains x) (hy : b.contains y) :
    (evalCmp op a b = .proven → op.evalConcrete x y = true) ∧
    (evalCmp op a b = .violated → op.evalConcrete x y = false) :=
  FermixFormal.Interval.eval_cmp_sound op a b x y hx hy

example : evalCmp .lt (Interval.range 0 15) (Interval.const 16) = .proven := by decide

end SpecCheck.Interval

/-! ## `FermixFormal.Capabilities` -/

namespace SpecCheck.Capabilities

open FermixFormal
open FermixFormal.Capabilities

example : mainImplicitCaps = [.ffi] := rfl
example : Cap.mem ∉ mainImplicitCaps ∧ Cap.asm ∉ mainImplicitCaps ∧ Cap.spawn ∉ mainImplicitCaps :=
  FermixFormal.Capabilities.main_lacks_privileged_caps

example {P : Program} (hwf : CapsWellFormed P)
    {f g : FnId} (hreach : CallsReach P f g) {c : Cap} (heff : c ∈ (P g).rawEffects) :
    c ∈ (P f).caps :=
  FermixFormal.Capabilities.capability_confinement hwf hreach heff

example {st st' : ConcState} {tSrc tDst : ThreadId} {xSrc xDst : VarId}
    (hinv : DisjointOwned st) (htr : sinkTransfer st tSrc xSrc tDst xDst = some st') :
    DisjointOwned st' :=
  FermixFormal.Capabilities.send_sink_preserves_disjoint_ownership hinv htr

example {st : ConcState} (hinv : DisjointOwned st)
    {t1 t2 : ThreadId} {x1 x2 : VarId} {loc : Loc} {ty1 ty2 : Ty}
    (h1 : st.locals t1 x1 = some (loc, ty1)) (h2 : st.locals t2 x2 = some (loc, ty2)) :
    t1 = t2 :=
  FermixFormal.Capabilities.disjoint_owned_no_cross_thread_alias hinv h1 h2

end SpecCheck.Capabilities

/-! ## `FermixFormal.Projection` -/

namespace SpecCheck.Projection

open FermixFormal
open FermixFormal.Projection

example (owner : VarId) : canEscape (.projected owner) = false :=
  FermixFormal.Projection.projected_cannot_escape owner

example :
    (∀ b, yieldAllowed .fnBody b = false) ∧
    (yieldAllowed (.subscriptBody .shared) true = false) ∧
    (yieldAllowed (.subscriptBody .mutable) true = true) :=
  FermixFormal.Projection.yield_mode_consistent

example {sc sc' : ScopeState} {op : ScopeOp}
    (hlive : ProjectionsLive sc) (hstep : stepScope sc op = some sc') :
    ProjectionsLive sc' :=
  FermixFormal.Projection.projection_never_dangles hlive hstep

end SpecCheck.Projection

/-! ## `FermixFormal.Basic` (Advertised Surface Lock) -/

namespace SpecCheck.Basic

open FermixFormal

example (t : Ty) (h : t.isSend = true) : t.containsRawPtr = false :=
  FermixFormal.send_no_raw_ptr t h
example (x c : Interval.I64) (hc : 0 ≤ c.toInt) :
    0 ≤ (x &&& c).toInt ∧ (x &&& c).toInt ≤ c.toInt :=
  FermixFormal.bit_and_nonneg_sound x c hc

end SpecCheck.Basic
