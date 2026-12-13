import FermixFormal.Types
import FermixFormal.MVS
import FermixFormal.Interval
import FermixFormal.Capabilities
import FermixFormal.Projection
import FermixFormal.Generics
import FermixFormal.ResilientABI
import FermixFormal.EmitLean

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

/-- Theorem 16 (F1 `-fwrapv` Subtraction): Wrap-guarded subtraction is sound over `BitVec 64`. -/
theorem sub_wrap_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.subWrapSound b).contains (x - y) :=
  Interval.sub_wrap_sound a b x y hx hy

/-- Theorem 17 (F1 `-fwrapv` Multiplication): Wrap-guarded multiplication is sound over `BitVec 64`. -/
theorem mul_wrap_sound (a b : Interval.Interval) (x y : Interval.I64)
    (hx : a.contains x) (hy : b.contains y) :
    (a.mulWrapSound b).contains (x * y) :=
  Interval.mul_wrap_sound a b x y hx hy

/-- Theorem 18 (F1 `-fwrapv` Negation): Wrap-guarded negation is sound over `BitVec 64`. -/
theorem neg_wrap_sound (a : Interval.Interval) (x : Interval.I64) (hx : a.contains x) :
    a.negWrapSound.contains (-x) :=
  Interval.neg_wrap_sound a x hx

/-- Theorem 19 (F1 `checked_add` Spec): Exact mathematical addition iff in `[I64_MIN, I64_MAX]`. -/
theorem checked_add_spec (x y : Interval.I64) :
    (∀ r, Interval.checkedAdd x y = some r →
      r.toInt = x.toInt + y.toInt ∧
      Interval.I64_MIN ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt ≤ Interval.I64_MAX) ∧
    (Interval.checkedAdd x y = none ↔
      x.toInt + y.toInt < Interval.I64_MIN ∨ x.toInt + y.toInt > Interval.I64_MAX) :=
  Interval.checked_add_spec x y

/-- Theorem 20 (F1 `checked_sub` Spec): Exact mathematical subtraction iff in `[I64_MIN, I64_MAX]`. -/
theorem checked_sub_spec (x y : Interval.I64) :
    (∀ r, Interval.checkedSub x y = some r →
      r.toInt = x.toInt - y.toInt ∧
      Interval.I64_MIN ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ Interval.I64_MAX) ∧
    (Interval.checkedSub x y = none ↔
      x.toInt - y.toInt < Interval.I64_MIN ∨ x.toInt - y.toInt > Interval.I64_MAX) :=
  Interval.checked_sub_spec x y

/-- Theorem 21 (F1 `checked_mul` Spec): Exact mathematical multiplication iff in `[I64_MIN, I64_MAX]`. -/
theorem checked_mul_spec (x y : Interval.I64) :
    (∀ r, Interval.checkedMul x y = some r →
      r.toInt = x.toInt * y.toInt ∧
      Interval.I64_MIN ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ Interval.I64_MAX) ∧
    (Interval.checkedMul x y = none ↔
      x.toInt * y.toInt < Interval.I64_MIN ∨ x.toInt * y.toInt > Interval.I64_MAX) :=
  Interval.checked_mul_spec x y

/-- Theorem 22 (F1 `saturating_add` Spec): Exact clamping to `[I64_MIN, I64_MAX]`. -/
theorem saturating_add_spec (x y : Interval.I64) :
    (Interval.saturatingAdd x y).toInt =
      max Interval.I64_MIN (min Interval.I64_MAX (x.toInt + y.toInt)) :=
  Interval.saturating_add_spec x y

/-- Theorem 23 (F1 `saturating_sub` Spec): Exact clamping to `[I64_MIN, I64_MAX]`. -/
theorem saturating_sub_spec (x y : Interval.I64) :
    (Interval.saturatingSub x y).toInt =
      max Interval.I64_MIN (min Interval.I64_MAX (x.toInt - y.toInt)) :=
  Interval.saturating_sub_spec x y

/-- Theorem 24 (F1 `saturating_mul` Spec): Exact clamping to `[I64_MIN, I64_MAX]`. -/
theorem saturating_mul_spec (x y : Interval.I64) :
    (Interval.saturatingMul x y).toInt =
      max Interval.I64_MIN (min Interval.I64_MAX (x.toInt * y.toInt)) :=
  Interval.saturating_mul_spec x y

/-- Theorem 25 (F2 Multi-Cap `raw(S)` Confinement): Reachable `raw(S)` sets stay in caller caps. -/
theorem multi_cap_confinement {P : Capabilities.MultiCapProgram}
    (hwf : Capabilities.MultiCapsWellFormed P)
    {f g : FnId} (hreach : Capabilities.MultiCallsReach P f g) {S : CapSet}
    (hblk : S ∈ (P g).rawBlocks) :
    ∀ c ∈ S, c ∈ (P f).caps :=
  Capabilities.multi_cap_confinement hwf hreach hblk

/-- Theorem 26 (F2 Raw Pointer & MMIO Confinement): Pure safe functions never forge raw pointers or MMIO. -/
theorem pure_safe_no_raw_ptr_or_mmio {P : Capabilities.IntrinsicProgram}
    (hwf : Capabilities.IntrinsicProgWellFormed P)
    {f g : FnId} (hnomem : Cap.mem ∉ (P f).caps)
    (hreach : Capabilities.IntrinsicCallsReach P f g) {op : Capabilities.ExprOp}
    (hop : op ∈ (P g).ops) :
    op.forgesRawPtrOrMMIO = false :=
  Capabilities.pure_safe_no_raw_ptr_or_mmio hwf hnomem hreach hop

/-- Theorem 27 (F3 ADR-02 Generic Bound Soundness): Definition-site checked generics monomorphize safely. -/
theorem definition_site_generic_soundness
    {ifaces : Generics.InterfaceTable} {impls : Generics.ImplRegistry}
    {bounds : List Generics.GenericBound} {Γ : VarId → Generics.GenTy}
    {e : Generics.GenExpr} {ty : Generics.GenTy}
    (hchk : Generics.CheckGenExpr ifaces bounds Γ e ty)
    {σ : Generics.TypeParamId → Generics.ConcreteTyId}
    (hconf : ∀ b ∈ bounds, Generics.Conforms ifaces impls (σ b.param) b.iface) :
    Generics.CheckMonoExpr impls (fun x => (Γ x).subst σ) e (ty.subst σ) :=
  Generics.definition_site_generic_soundness hchk hconf

/-- Theorem 28 (F3 `"FMX1"` VWT Layout-Evolution Safety): Reordered/extended VWT field access stays safe. -/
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
        off2 + sz ≤ off2' ∨ off2' + sz' ≤ off2) :=
  ResilientABI.vwt_evolution_field_access_safe hevo hmem hsz1

/-- Theorem 29 (F3 `"FMX1"` VWT Destructor Safety): Valid VWT with destructor exposes a destroy symbol. -/
theorem vwt_evolution_destructor_safe {v : ResilientABI.VWT}
    (hv : ResilientABI.VWTValid v) (hd : v.hasDestructor = true) :
    ∃ sym, v.destroySymbol = some sym :=
  ResilientABI.vwt_evolution_destructor_safe hv hd

/-- Theorem 30 (F3 `"FMX1"` Concrete Evolution Witness): Reordering + adding a field is ABI-compatible. -/
theorem vwt_reorder_and_add_field_safe :
    ResilientABI.ABICompatibleEvolution ResilientABI.exampleVWTv1 ResilientABI.exampleVWTv2 [0, 1] :=
  ResilientABI.vwt_reorder_and_add_field_safe

/-- Theorem 31 (F4 `fermix1 emit-lean` Discharge Soundness): Discharged obligations imply concrete truth. -/
theorem emit_lean_discharge_sound {ob : EmitLean.ProofObligation}
    (hdis : EmitLean.ObligationHolds ob)
    {ρ : VarId → Interval.I64} (henv : EmitLean.EnvSatisfies ob.hyps ρ) :
    ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true :=
  EmitLean.emit_lean_discharge_sound hdis henv

/-- Theorem 32 (F4 `fermix1 emit-lean` Consistency): Compiler-proven contracts satisfy `ObligationHolds`. -/
theorem emit_lean_proven_implies_obligation_holds
    {ob : EmitLean.ProofObligation} {ivL ivR : Interval.Interval}
    (hl : ⟨ob.lhs, ivL⟩ ∈ ob.hyps) (hr : ⟨ob.rhs, ivR⟩ ∈ ob.hyps)
    (hprov : Interval.evalCmp ob.op ivL ivR = .proven) :
    EmitLean.ObligationHolds ob :=
  EmitLean.emit_lean_proven_implies_obligation_holds hl hr hprov

/-- Theorem 33 (F4 `fermix1 emit-lean` Trigger Witness): Overlapping intervals trigger `Unknown` export. -/
theorem emit_lean_unknown_needs_export :
    EmitLean.NeedsExport
      (Interval.evalCmp .lt (Interval.Interval.range 0 10) (Interval.Interval.range 5 15)) = true :=
  EmitLean.emit_lean_unknown_needs_export

end FermixFormal
