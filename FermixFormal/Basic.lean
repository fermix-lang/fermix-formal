import FermixFormal.Types
import FermixFormal.MVS
import FermixFormal.Interval
import FermixFormal.Capabilities
import FermixFormal.Projection

/-!
# `FermixFormal.Basic` — Advertised theorem surface matching `Challenge.lean`

Re-exports and proves, with **zero `sorry`**, every theorem advertised in `Challenge.lean`
under the exact same fully qualified `FermixFormal.*` names.  `Solution.lean` imports this
module so Comparator checks `Challenge` against `Solution`.
-/

namespace FermixFormal

/-- Theorem 1 (Structural `Send`): No `Send` type contains an unencapsulated raw pointer. -/
theorem send_no_raw_ptr (t : Ty) (h : t.isSend = true) : t.containsRawPtr = false :=
  Types.send_no_raw_ptr t h

/-- Theorem 2 (Stage-1 Gap Witness): An enum carrying `*var i64` is non-`Send`. -/
theorem enum_raw_ptr_not_send :
    (Ty.enumTy [[Ty.i64], [Ty.rawMutPtr Ty.i64]]).isSend = false :=
  Types.enum_raw_ptr_not_send

/-- Theorem 3 (MVS Law of Exclusivity): Full exclusivity forbids `inout × inout` and `inout × let`. -/
theorem exclusivity_forbids_rw_and_ww_alias {args : List MVS.CallArg}
    (hex : MVS.CallArgsExclusive args)
    {i j : Nat} {hi : i < args.length} {hj : j < args.length}
    (hne : i ≠ j) (hov : MVS.Place.overlaps args[i].place args[j].place = true) :
    args[i].mode ≠ .inoutMode ∧ args[j].mode ≠ .inoutMode :=
  MVS.exclusivity_forbids_rw_and_ww_alias hex hne hov

/-- Theorem 4 (Stage-1 Gap Witness): `inout`-only checking misses `f(inout x, x)`. -/
theorem stage1_inout_only_misses_rw_alias :
    let x : MVS.Place := ⟨0, []⟩
    let args : List MVS.CallArg := [⟨.inoutMode, x⟩, ⟨.letMode, x⟩]
    MVS.Stage1InoutOnlyCheck args ∧ ¬ MVS.CallArgsExclusive args :=
  MVS.stage1_inout_only_misses_rw_alias

/-- Theorem 5 (Flow-Sensitive `sink` Soundness): Well-checked statements never use-after-move. -/
theorem sink_flow_soundness {s : MVS.Stmt} {env env' : MVS.MoveEnv}
    (hchk : MVS.CheckStmt env s env') :
    ∀ k orb σ, MVS.Matches env σ →
      match MVS.evalStmt k orb σ s with
      | .ok σ' => MVS.Matches env' σ'
      | .timeout => True
      | .err _ => False :=
  MVS.sink_flow_soundness hchk

/-- Theorem 6 (Stage-1 Gap Witness): Moving an outer variable in `while` fails on iteration 2. -/
theorem single_pass_while_unsound_witness :
    let env0 : MVS.MoveEnv := fun _ => .live
    let σ0 : MVS.Store := fun _ => some 42
    let loopStmt : MVS.Stmt := .whileLoop (.sinkMove 0)
    (MVS.evalStmt 5 (fun _ => true) σ0 loopStmt = .err (.useAfterMove 0)) ∧
    (¬ ∃ env', MVS.CheckStmt env0 loopStmt env') :=
  MVS.single_pass_while_unsound_witness

/-- Theorem 7 (Deterministic LIFO `Drop`): Never double-frees and reclaims every local. -/
theorem lifo_drop_sound {env : MVS.MoveEnv} {locals : List VarId}
    (hnodup : locals.Nodup) :
    ∀ {σ : MVS.Store}, MVS.Matches env σ →
      ∃ σ', MVS.runLifoDrops env σ locals = .ok σ' ∧
            (∀ x ∈ locals, σ' x = none) ∧
            (∀ x ∉ locals, σ' x = σ x) :=
  MVS.lifo_drop_sound hnodup

/-- Theorem 8 (ADR-13 Bitwise Narrowing): `0 ≤ (x &&& c).toInt ≤ c.toInt` for all `x : I64`, `c ≥ 0`. -/
theorem bit_and_nonneg_sound (x c : Interval.I64) (hc : 0 ≤ c.toInt) :
    0 ≤ (x &&& c).toInt ∧ (x &&& c).toInt ≤ c.toInt :=
  Interval.bit_and_nonneg_sound x c hc

/-- Theorem 9 (`Interval.bitAnd` Soundness): Abstract bitwise AND is sound over `BitVec 64`. -/
theorem bit_and_interval_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.bitAnd b).contains (x &&& y) :=
  Interval.bit_and_interval_sound a b x y hx hy

/-- Theorem 10 (`-fwrapv` Wrap-Guarded Addition Soundness): Sound addition over `BitVec 64`. -/
theorem add_wrap_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.addWrapSound b).contains (x + y) :=
  Interval.add_wrap_sound a b x y hx hy

/-- Theorem 11 (Stage-0 Gap Witness): Unbounded `add` is unsound under `-fwrapv`. -/
theorem unbounded_add_unsound_under_fwrapv :
    let x : Interval.I64 := BitVec.ofInt 64 Interval.I64_MAX
    let y : Interval.I64 := BitVec.ofInt 64 1
    let ivX := Interval.Interval.range 1 Interval.I64_MAX
    let ivY := Interval.Interval.const 1
    let naiveSum := Interval.Interval.range (1 + 1) (Interval.I64_MAX + 1)
    ivX.contains x ∧ ivY.contains y ∧ ¬ naiveSum.contains (x + y) ∧ (x + y).toInt < 0 :=
  Interval.unbounded_add_unsound_under_fwrapv

/-- Theorem 12 (ADR-04 Dual-Track Contracts): `evalCmp` verdicts are sound. -/
theorem eval_cmp_sound (op : Interval.CmpOp) (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (Interval.evalCmp op a b = .proven → op.evalConcrete x y = true) ∧
    (Interval.evalCmp op a b = .violated → op.evalConcrete x y = false) :=
  Interval.eval_cmp_sound op a b x y hx hy

/-- Theorem 13 (ADR-09/12 Capability Confinement): Call chains never exceed declared capabilities. -/
theorem capability_confinement {P : Capabilities.Program} (hwf : Capabilities.CapsWellFormed P)
    {f g : FnId} (hreach : Capabilities.CallsReach P f g) {c : Cap}
    (heff : c ∈ (P g).rawEffects) :
    c ∈ (P f).caps :=
  Capabilities.capability_confinement hwf hreach heff

/-- Theorem 14 (ADR-12 Zero Data Races): `Send` `sink` transfer preserves disjoint thread ownership. -/
theorem send_sink_preserves_disjoint_ownership
    {st st' : Capabilities.ConcState} {tSrc tDst : ThreadId} {xSrc xDst : VarId}
    (hinv : Capabilities.DisjointOwned st)
    (htr : Capabilities.sinkTransfer st tSrc xSrc tDst xDst = some st') :
    Capabilities.DisjointOwned st' :=
  Capabilities.send_sink_preserves_disjoint_ownership hinv htr

/-- Theorem 15 (ADR-03 Non-Escaping Projections): Checked scope ops never create dangling views. -/
theorem projection_never_dangles {sc sc' : Projection.ScopeState} {op : Projection.ScopeOp}
    (hlive : Projection.ProjectionsLive sc) (hstep : Projection.stepScope sc op = some sc') :
    Projection.ProjectionsLive sc' :=
  Projection.projection_never_dangles hlive hstep

end FermixFormal
