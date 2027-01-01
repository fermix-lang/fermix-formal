import FermixFormalCore

/-!
# `SpecCheck` — Read-only definition lock, statement lock, and concrete anchors

Compiled in CI with `lake build --wfail` (`-DwarningAsError=true`).  Every `example` below fails to typecheck if any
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

example (a b : Interval) (x y : I64) (hx : a.contains x) (hy : b.contains y) :
    (a.subWrapSound b).contains (x - y) :=
  FermixFormal.Interval.sub_wrap_sound a b x y hx hy

example (a b : Interval) (x y : I64) (hx : a.contains x) (hy : b.contains y) :
    (a.mulWrapSound b).contains (x * y) :=
  FermixFormal.Interval.mul_wrap_sound a b x y hx hy

example (a : Interval) (x : I64) (hx : a.contains x) :
    a.negWrapSound.contains (-x) :=
  FermixFormal.Interval.neg_wrap_sound a x hx

example : (Interval.const I64_MIN).negWrapSound = Interval.top := by decide

example (x y : I64) :
    (∀ r, checkedAdd x y = some r →
      r.toInt = x.toInt + y.toInt ∧ I64_MIN ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt ≤ I64_MAX) ∧
    (checkedAdd x y = none ↔ x.toInt + y.toInt < I64_MIN ∨ x.toInt + y.toInt > I64_MAX) :=
  FermixFormal.Interval.checked_add_spec x y

example (x y : I64) :
    (∀ r, checkedSub x y = some r →
      r.toInt = x.toInt - y.toInt ∧ I64_MIN ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ I64_MAX) ∧
    (checkedSub x y = none ↔ x.toInt - y.toInt < I64_MIN ∨ x.toInt - y.toInt > I64_MAX) :=
  FermixFormal.Interval.checked_sub_spec x y

example (x y : I64) :
    (∀ r, checkedMul x y = some r →
      r.toInt = x.toInt * y.toInt ∧ I64_MIN ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ I64_MAX) ∧
    (checkedMul x y = none ↔ x.toInt * y.toInt < I64_MIN ∨ x.toInt * y.toInt > I64_MAX) :=
  FermixFormal.Interval.checked_mul_spec x y

example (x y : I64) :
    (saturatingAdd x y).toInt = max I64_MIN (min I64_MAX (x.toInt + y.toInt)) :=
  FermixFormal.Interval.saturating_add_spec x y

example (x y : I64) :
    (saturatingSub x y).toInt = max I64_MIN (min I64_MAX (x.toInt - y.toInt)) :=
  FermixFormal.Interval.saturating_sub_spec x y

example (x y : I64) :
    (saturatingMul x y).toInt = max I64_MIN (min I64_MAX (x.toInt * y.toInt)) :=
  FermixFormal.Interval.saturating_mul_spec x y

example : checkedAdd (BitVec.ofInt 64 I64_MAX) (BitVec.ofInt 64 1) = none := by decide
example : saturatingAdd (BitVec.ofInt 64 I64_MAX) (BitVec.ofInt 64 1) = BitVec.ofInt 64 I64_MAX := by decide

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

example {P : MultiCapProgram} (hwf : MultiCapsWellFormed P)
    {f g : FnId} (hreach : MultiCallsReach P f g) {S : CapSet} (hblk : S ∈ (P g).rawBlocks) :
    ∀ c ∈ S, c ∈ (P f).caps :=
  FermixFormal.Capabilities.multi_cap_confinement hwf hreach hblk

example {P : IntrinsicProgram} (hwf : IntrinsicProgWellFormed P)
    {f g : FnId} (hnomem : Cap.mem ∉ (P f).caps)
    (hreach : IntrinsicCallsReach P f g) {op : ExprOp} (hop : op ∈ (P g).ops) :
    op.forgesRawPtrOrMMIO = false :=
  FermixFormal.Capabilities.pure_safe_no_raw_ptr_or_mmio hwf hnomem hreach hop

example : (ExprOp.memIntrinsic .intToPtr).requiredCaps = [.mem] := rfl
example : (ExprOp.safeCastIntToInt).forgesRawPtrOrMMIO = false := rfl

example (P : IndirectProgram) (f g : FnId) (c : Cap) :
    IndirectCapsWellFormed P →
    IndirectReach P f g →
    c ∈ (P g).rawEffects →
    c ∈ (P f).caps :=
  @FermixFormal.Capabilities.stmt_cap_confinement_indirect_call_sound P f g c

example :
    ∃ (P : IndirectProgram) (f g : FnId) (c : Cap),
      IndirectCapsWellFormed P ∧
      IndirectReach P f g ∧
      c ∈ (P g).rawEffects ∧
      c ∈ (P f).caps :=
  FermixFormal.Capabilities.stmt_cap_confinement_indirect_call_positive_witness

example :
    ∃ (P : IndirectProgram) (f g : FnId) (c : Cap),
      (∀ f : FnId,
        (∀ c ∈ (P f).rawEffects, c ∈ (P f).caps) ∧
        (∀ g ∈ (P f).directCallees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)) ∧
      ¬ IndirectCapsWellFormed P ∧
      IndirectReach P f g ∧
      c ∈ (P g).rawEffects ∧
      c ∉ (P f).caps :=
  FermixFormal.Capabilities.stmt_cap_confinement_indirect_call_unchecked_target_witness

example (st st' : ConcState) (trace : List SchedStep) :
    DisjointOwned st →
    execSchedTrace st trace = some st' →
    DisjointOwned st' :=
  @FermixFormal.Capabilities.stmt_send_sink_interleaving_disjoint_sound st st' trace

example :
    ∃ (st st' : ConcState) (trace : List SchedStep),
      DisjointOwned st ∧
      execSchedTrace st trace = some st' ∧
      DisjointOwned st' :=
  FermixFormal.Capabilities.stmt_send_sink_interleaving_disjoint_positive_witness

example :
    ∃ (st : ConcState) (trace : List SchedStep),
      DisjointOwned st ∧
      (∃ loc ty, st.locals 0 0 = some (loc, ty) ∧ ty.isSend = false) ∧
      execSchedTrace st trace = none :=
  FermixFormal.Capabilities.stmt_send_sink_interleaving_non_send_rejected_witness

example (P : IntrinsicProgram) (f g : FnId) (op : ExprOp) :
    IntrinsicProgWellFormed P →
    Cap.mem ∉ (P f).caps →
    IntrinsicCallsReach P f g →
    op ∈ (P g).ops →
    evalCapOp (P f).caps op = some .pureVal ∧
    evalCapOp (P f).caps op ≠ some .rawPtrOrMmio :=
  @FermixFormal.Capabilities.stmt_pure_eval_no_raw_ptr_or_mmio_sound P f g op

example :
    ∃ (P : IntrinsicProgram) (f g : FnId) (op : ExprOp),
      IntrinsicProgWellFormed P ∧
      Cap.mem ∉ (P f).caps ∧
      IntrinsicCallsReach P f g ∧
      op ∈ (P g).ops ∧
      evalCapOp (P f).caps op = some .pureVal ∧
      evalCapOp (P f).caps op ≠ some .rawPtrOrMmio :=
  FermixFormal.Capabilities.stmt_pure_eval_no_raw_ptr_or_mmio_positive_witness

example :
    ∃ (P : IntrinsicProgram) (f g : FnId) (op : ExprOp),
      Cap.mem ∉ (P f).caps ∧
      IntrinsicCallsReach P f g ∧
      op ∈ (P g).ops ∧
      ¬ IntrinsicProgWellFormed P ∧
      evalCapOp (P f).caps op = none ∧
      evalCapOp (P f).caps op ≠ some .rawPtrOrMmio :=
  FermixFormal.Capabilities.stmt_pure_eval_no_raw_ptr_or_mmio_unguarded_mem_intrinsic_witness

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

/-! ## `FermixFormal.Generics` -/

namespace SpecCheck.Generics

open FermixFormal
open FermixFormal.Generics

example (p : TypeParamId) (σ : TypeParamId → ConcreteTyId) :
    (IfaceTy.selfTy.instParam p).subst σ = IfaceTy.selfTy.instConcrete (σ p) := rfl

example {ifaces : InterfaceTable} {impls : ImplRegistry} {bounds : List GenericBound}
    {Γ : VarId → GenTy} {e : GenExpr} {ty : GenTy}
    (hchk : CheckGenExpr ifaces bounds Γ e ty)
    {σ : TypeParamId → ConcreteTyId}
    (hconf : ∀ b ∈ bounds, Conforms ifaces impls (σ b.param) b.iface) :
    CheckMonoExpr impls (fun x => (Γ x).subst σ) e (ty.subst σ) :=
  FermixFormal.Generics.definition_site_generic_soundness hchk hconf

end SpecCheck.Generics

/-! ## `FermixFormal.ResilientABI` -/

namespace SpecCheck.ResilientABI

open FermixFormal
open FermixFormal.ResilientABI

example : FMX1_MAGIC = 0x464D5831#32 := rfl

example {v1 v2 : VWT} {clientFields : List FieldId}
    (hevo : ABICompatibleEvolution v1 v2 clientFields)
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
  FermixFormal.ResilientABI.vwt_evolution_field_access_safe hevo hmem hsz1

example {v : VWT} (hv : VWTValid v) (hd : v.hasDestructor = true) :
    ∃ sym, v.destroySymbol = some sym :=
  FermixFormal.ResilientABI.vwt_evolution_destructor_safe hv hd

example : ABICompatibleEvolution exampleVWTv1 exampleVWTv2 [0, 1] :=
  FermixFormal.ResilientABI.vwt_reorder_and_add_field_safe

example : VWT_V1_MAGIC = 0x464D5831 := rfl
example : minVwtSize = 144 := rfl
example : minVwtSizeLP64 = 144 := rfl
example : minVwtSizeILP32 = 120 := rfl
example : ABI_HEADER_BYTES = 16 := rfl
example : FERMIX_VWT_FLAG_TRIVIAL = 1 := rfl

example (hdr : VwtHeader) :
    vwtCompatible hdr = true ↔
      hdr.header.abi_magic = VWT_V1_MAGIC ∧
      hdr.header.abi_major = ABI_V1_MAJOR ∧
      hdr.header.abi_minor < 65536 ∧
      hdr.header.struct_bytes ≥ minVwtSize ∧
      incompatFlags hdr.header.flags = 0 :=
  FermixFormal.ResilientABI.vwt_compat_load_safe hdr

example (hdr : VwtHeader) (hIncompat : incompatFlags hdr.header.flags ≠ 0) :
    vwtCompatible hdr = false :=
  FermixFormal.ResilientABI.vwt_incompat_flag_rejected hdr hIncompat

example (hdr : VwtHeader) (hHigh : 65536 ≤ hdr.header.flags) :
    vwtCompatible hdr = false :=
  FermixFormal.ResilientABI.vwt_incompat_high_bit_rejected hdr hHigh

example (size align : Nat) : size ≤ alignUp size align :=
  FermixFormal.ResilientABI.alignUp_ge size align

example (size align : Nat) (hpos : 0 < align) : align ∣ alignUp size align :=
  FermixFormal.ResilientABI.alignUp_dvd size align hpos

example (hdr : VwtHeader) (bytes : List Nat) (htriv : hasTrivialFlag hdr = true) :
    vwtBulkCopyDrop hdr bytes = { dst := bytes, dropCalls := 0 } :=
  FermixFormal.ResilientABI.trivial_vwt_bitwise_drop_equiv hdr bytes htriv

example (oldKind newKind : TypeEvolutionKind) :
    evolutionCompatible oldKind newKind = true ↔ oldKind = newKind :=
  FermixFormal.ResilientABI.born_frozen_immutable oldKind newKind

example : evolutionCompatible .frozen .frozen = true :=
  FermixFormal.ResilientABI.born_frozen_preserved

example : evolutionCompatible .resilient .resilient = true :=
  FermixFormal.ResilientABI.born_resilient_preserved

example : evolutionCompatible .frozen .resilient = false :=
  FermixFormal.ResilientABI.born_frozen_to_resilient_rejected

example : evolutionCompatible .resilient .frozen = false :=
  FermixFormal.ResilientABI.born_resilient_to_frozen_rejected

example (params : List AbiParam) :
    assignAbiSlots (eraseZstParams params) = assignAbiSlots params :=
  FermixFormal.ResilientABI.zst_register_erasure_preserves_abi_slots params

example {T E : Type} (r : ResultTaggedUnion T E) :
    (r.is_ok = 1 → readOkPayload r = some r.okPayload ∧ readErrPayload r = none) ∧
    (r.is_ok = 0 → readOkPayload r = none ∧ readErrPayload r = some r.errPayload) ∧
    ¬ ((readOkPayload r).isSome = true ∧ (readErrPayload r).isSome = true) :=
  FermixFormal.ResilientABI.no_unwind_result_union_disjoint r

example (c : FmxClosure) (t : Nat) (hStd : c.fnPtrBytes = 8 ∧ c.ctxPtrBytes = 8) :
    fmxClosureSize c = 16 ∧
    (closureValidAt c t → ¬ closureEscapesAt c t) ∧
    (closureEscapesAt c t → ¬ closureValidAt c t) :=
  FermixFormal.ResilientABI.thick_closure_pair_non_escaping c t hStd

example : FMXI_ABI_VERSION = "FMX1" := rfl

example (oldIface newIface : FmxiExport)
    (hCompat : fmxiExportCompatible oldIface newIface = true) :
    oldIface.abiVersion = FMXI_ABI_VERSION ∧
    newIface.abiVersion = FMXI_ABI_VERSION ∧
    (∀ s ∈ oldIface.symbols,
      s.visibility = .pubExport ∧
      ∃ s' ∈ newIface.symbols,
        s'.name = s.name ∧ s'.signature = s.signature ∧ s'.visibility = .pubExport) ∧
    (∀ t ∈ oldIface.typeTable,
      ∃ t' ∈ newIface.typeTable,
        t'.typeName = t.typeName ∧ t'.evolutionKind = t.evolutionKind) ∧
    (∀ s ∈ newIface.symbols,
      s.visibility = .pubExport ∧
      s.visibility ≠ .internalHidden ∧
      s.visibility ≠ .monomorphizedInternal) :=
  FermixFormal.ResilientABI.fmxi_export_compat_preserves_abi oldIface newIface hCompat

example :
    let v1 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let v2 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [
        { name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport },
        { name := "fmx_sub", signature := "(i64,i64)->i64", visibility := .pubExport }
      ]
      typeTable := [
        { typeName := "Point", evolutionKind := .frozen },
        { typeName := "Config", evolutionKind := .resilient }
      ]
    }
    fmxiExportCompatible v1 v2 = true :=
  FermixFormal.ResilientABI.fmxi_export_additive_evolution_compat

example :
    let v1 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let leakedHidden : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [
        { name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport },
        { name := "_fmx_helper", signature := "()->void", visibility := .internalHidden }
      ]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let leakedMono : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [
        { name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport },
        { name := "fmx_vec_push$i64", signature := "(ptr,i64)->void", visibility := .monomorphizedInternal }
      ]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    fmxiExportCompatible v1 leakedHidden = false ∧
    fmxiExportCompatible v1 leakedMono = false :=
  FermixFormal.ResilientABI.fmxi_export_rejects_leaked_internal_and_monomorph_symbols

example :
    let v1 : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let brokenSig : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i32,i32)->i32", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .frozen }]
    }
    let flippedFrozen : FmxiExport := {
      abiVersion := FMXI_ABI_VERSION
      symbols := [{ name := "fmx_add", signature := "(i64,i64)->i64", visibility := .pubExport }]
      typeTable := [{ typeName := "Point", evolutionKind := .resilient }]
    }
    fmxiExportCompatible v1 brokenSig = false ∧
    fmxiExportCompatible v1 flippedFrozen = false :=
  FermixFormal.ResilientABI.fmxi_export_rejects_born_frozen_flip_and_sig_break

example : COMPAT_MASK &&& INCOMPAT_MASK = 0 :=
  FermixFormal.ResilientABI.compat_incompat_disjoint

example : COMPAT_MASK ||| INCOMPAT_MASK = 0xFFFFFFFF :=
  FermixFormal.ResilientABI.compat_incompat_complete

example (minBytes : Nat) (h : FmxAbiHeader) (flags : UInt32) (hBad : (flags &&& INCOMPAT_MASK) ≠ 0) :
    abiHeaderValid minBytes { h with flags := flags.toNat } = false :=
  FermixFormal.ResilientABI.abiHeaderValid_incompat_fail_closed minBytes h flags hBad

example (minBytes : Nat) (h : FmxAbiHeader) (flags delta : UInt32)
    (hCompat : (delta &&& INCOMPAT_MASK) = 0)
    (hOk : abiHeaderValid minBytes { h with flags := flags.toNat } = true) :
    abiHeaderValid minBytes { h with flags := (flags ||| delta).toNat } = true :=
  FermixFormal.ResilientABI.abiHeaderValid_compat_or_mono minBytes h flags delta hCompat hOk

example :
    let offHeader := 0
    let offDrop := closureVTableDropOffset
    let offCall := closureVTableCallOffset 8
    let totalSize := closureVTableSizeFor 8
    offHeader = 0 ∧ offHeader % 8 = 0 ∧
    offDrop = 16 ∧ offDrop % 8 = 0 ∧
    offCall = 24 ∧ offCall % 8 = 0 ∧
    offDrop + 8 = offCall ∧
    offCall + 8 = totalSize ∧
    totalSize = 32 ∧ totalSize % 8 = 0 :=
  FermixFormal.ResilientABI.closure_vtable_lp64_layout

example :
    let offHeader := 0
    let offDrop := closureVTableDropOffset
    let offCall := closureVTableCallOffset 4
    let totalSize := closureVTableSizeFor 4
    offHeader = 0 ∧ offHeader % 4 = 0 ∧
    offDrop = 16 ∧ offDrop % 4 = 0 ∧
    offCall = 20 ∧ offCall % 4 = 0 ∧
    offDrop + 4 = offCall ∧
    offCall + 4 = totalSize ∧
    totalSize = 24 ∧ totalSize % 4 = 0 ∧ totalSize % 8 = 0 :=
  FermixFormal.ResilientABI.closure_vtable_ilp32_layout

example (ptrSize : Nat) (hdr : VwtHeader) :
    (hdr.pad0 ≠ 0 ∨ hdr.pad1 ≠ 0) →
    vwtPhase0HardenedFor ptrSize hdr = false :=
  @FermixFormal.ResilientABI.stmt_vwt_pad_zero_cold_reject_sound ptrSize hdr

example :
    ∃ (ptrSize : Nat) (hdr : VwtHeader),
      hdr.pad0 = 0 ∧ hdr.pad1 = 0 ∧
      vwtPhase0HardenedFor ptrSize hdr = true :=
  FermixFormal.ResilientABI.stmt_vwt_pad_zero_cold_reject_positive_witness

example :
    ∃ (ptrSize : Nat) (hdr : VwtHeader),
      hdr.pad0 = 1 ∧ hdr.pad1 = 0 ∧
      vwtPhase0HardenedFor ptrSize hdr = false :=
  FermixFormal.ResilientABI.stmt_vwt_pad_zero_cold_reject_pad0_witness

example :
    ∃ (ptrSize : Nat) (hdr : VwtHeader),
      hdr.pad0 = 0 ∧ hdr.pad1 = 1 ∧
      vwtPhase0HardenedFor ptrSize hdr = false :=
  FermixFormal.ResilientABI.stmt_vwt_pad_zero_cold_reject_pad1_witness

example (k0 : TypeEvolutionKind) (steps : List TypeEvolutionKind) :
    evolutionChainOk k0 steps = true →
    ∀ k ∈ steps, k = k0 :=
  @FermixFormal.ResilientABI.stmt_born_frozen_resilient_chain_immutable k0 steps

example :
    ∃ (k0 : TypeEvolutionKind) (steps : List TypeEvolutionKind),
      evolutionChainOk k0 steps = true ∧
      2 ≤ steps.length ∧
      ∀ k ∈ steps, k = k0 :=
  FermixFormal.ResilientABI.stmt_born_frozen_resilient_chain_immutable_positive_witness

example :
    ∃ (k0 : TypeEvolutionKind) (steps : List TypeEvolutionKind),
      evolutionChainOk k0 steps = false ∧
      ∃ k ∈ steps, k ≠ k0 :=
  FermixFormal.ResilientABI.stmt_born_frozen_resilient_chain_immutable_midchain_flip_witness

example (validMask bits : UInt64) :
    bitsetGuardOk validMask bits = true ↔ (bits &&& validMask = bits) :=
  @FermixFormal.ResilientABI.stmt_bitset_valid_mask_guard_sound validMask bits

example :
    ∃ (validMask bits : UInt64),
      bitsetGuardOk validMask bits = true ∧ bits &&& validMask = bits :=
  FermixFormal.ResilientABI.stmt_bitset_valid_mask_guard_sound_positive_witness

example :
    ∃ (validMask bits : UInt64),
      bitsetGuardOk validMask bits = false ∧ bits &&& validMask ≠ bits :=
  FermixFormal.ResilientABI.stmt_bitset_valid_mask_guard_sound_undeclared_bit_witness

example (addrLimit : Nat) (s : FmxStrView) :
    (fmxStrValid addrLimit s = true →
      s.ptr ≠ 0 ∧ (∀ i, i < s.len → s.ptr + i < addrLimit)) ∧
    (∀ litPtr n, litPtr ≠ 0 → 1 ≤ n → litPtr + n ≤ addrLimit →
      ∃ v, fmxStrFromLiteral litPtr n = some v ∧
        v.len = n - 1 ∧
        fmxStrValid addrLimit v = true ∧
        (∀ i, i < v.len → v.ptr + i < addrLimit)) :=
  @FermixFormal.ResilientABI.stmt_fmx_str_view_bounds_sound addrLimit s

example :
    ∃ (addrLimit litPtr n : Nat) (v : FmxStrView),
      litPtr ≠ 0 ∧ 1 ≤ n ∧ litPtr + n ≤ addrLimit ∧
      fmxStrFromLiteral litPtr n = some v ∧
      v.len = n - 1 ∧
      fmxStrValid addrLimit v = true ∧
      (∀ i, i < v.len → v.ptr + i < addrLimit) :=
  FermixFormal.ResilientABI.stmt_fmx_str_view_bounds_sound_positive_literal_witness

example :
    fmxStrFromLiteral 0 8 = none ∧
    fmxStrFromLiteral 1 0 = none ∧
    fmxStrValid 8 { ptr := 0, len := 3 } = false ∧
    (fmxStrValid 4 { ptr := 3, len := 2 } = false ∧
      ∃ i, i < (2 : Nat) ∧ (4 : Nat) ≤ 3 + i) :=
  FermixFormal.ResilientABI.stmt_fmx_str_view_bounds_sound_null_wraparound_witness

end SpecCheck.ResilientABI

/-! ## `FermixFormal.EmitLean` -/

namespace SpecCheck.EmitLean

open FermixFormal
open FermixFormal.EmitLean

example : OBLIGATION_SCHEMA_VERSION = "fmx-lean-v1" := rfl
example : NeedsExport .unknown = true := by decide
example : NeedsExport .proven = false := by decide

example {ob : ProofObligation} (hdis : ObligationHolds ob)
    {ρ : VarId → Interval.I64} (henv : EnvSatisfies ob.hyps ρ) :
    ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = true :=
  FermixFormal.EmitLean.emit_lean_discharge_sound hdis henv

example {ob : ProofObligation} {ivL ivR : Interval.Interval}
    (hl : ⟨ob.lhs, ivL⟩ ∈ ob.hyps) (hr : ⟨ob.rhs, ivR⟩ ∈ ob.hyps)
    (hprov : Interval.evalCmp ob.op ivL ivR = .proven) :
    ObligationHolds ob :=
  FermixFormal.EmitLean.emit_lean_proven_implies_obligation_holds hl hr hprov

example :
    NeedsExport (Interval.evalCmp .lt (Interval.Interval.range 0 10) (Interval.Interval.range 5 15)) = true :=
  FermixFormal.EmitLean.emit_lean_unknown_needs_export

end SpecCheck.EmitLean

/-! ## `FermixFormal.CapKernelBridge` (`fmx-lean-v2` Implementation Bridge Lock) -/

namespace SpecCheck.CapKernelBridge

open FermixFormal.CapKernelBridge

example (parent_rights req_rights : UInt32) :
    (cap_attenuate parent_rights req_rights &&& parent_rights) =
      cap_attenuate parent_rights req_rights :=
  FermixFormal.CapKernelBridge.cap_attenuate_monotonic parent_rights req_rights

example (slots obj_gens : Array UInt32) (slot_idx handle_gen req : UInt32)
    (h_ovf : slot_idx.toNat * 4 ≥ UInt32.size) :
    (cap_table_verify slots obj_gens slot_idx handle_gen req).err = CapError.Overflow :=
  FermixFormal.CapKernelBridge.cap_verify_mul_overflow_safe slots obj_gens slot_idx handle_gen req h_ovf

example (slots obj_gens : Array UInt32) (slot_idx handle_gen req : UInt32)
    (h_ok : (cap_table_verify slots obj_gens slot_idx handle_gen req).err = CapError.Ok) :
    let r := cap_table_verify slots obj_gens slot_idx handle_gen req
    obj_gens.getD r.obj_id.toNat 0 = handle_gen ∧
    (req &&& r.effective_rights) = req :=
  FermixFormal.CapKernelBridge.cap_verify_ok_sound slots obj_gens slot_idx handle_gen req h_ok

example (slots obj_gens : Array UInt32) (parent_slot parent_gen req_rights : UInt32)
    (h_ok : (cap_validate_derive slots obj_gens parent_slot parent_gen req_rights).err = CapError.Ok) :
    let parent_res := cap_table_verify slots obj_gens parent_slot parent_gen 0
    parent_res.err = CapError.Ok ∧
    (req_rights &&& parent_res.effective_rights) = req_rights :=
  FermixFormal.CapKernelBridge.cap_derive_no_escalation slots obj_gens parent_slot parent_gen req_rights h_ok

end SpecCheck.CapKernelBridge

/-! ## `FermixFormal.Atomics` (Memory Orderings & SMP Revocation Lock) -/

namespace SpecCheck.Atomics

open FermixFormal.Atomics

example : syncsWith .Release .Acquire = true :=
  FermixFormal.Atomics.release_acquire_syncs_with

example (tr : SmpEpochTrace) (staleGen : UInt32)
    (hws : tr.storeOrder = .Release) (hrl : tr.loadOrder = .Acquire)
    (hbump : staleGen < tr.publishedGen) :
    tr.observedGen ≠ staleGen :=
  FermixFormal.Atomics.smp_revocation_forbids_stale_ok tr staleGen hws hrl hbump

example : ∃ tr : SmpEpochTrace,
    tr.storeOrder = .Relaxed ∧ tr.loadOrder = .Relaxed ∧
    tr.publishedGen = 2 ∧ tr.observedGen = 1 :=
  FermixFormal.Atomics.relaxed_lacks_release_sync_witness

end SpecCheck.Atomics

/-! ## `FermixFormal.Closures` (Non-Escaping Closures Lock) -/

namespace SpecCheck.Closures

open FermixFormal.Closures

example (c : NonEscapingClosure) (targetScope : ScopeDepth)
    (hws : c.wellScoped) (hflow : canFlowTo c targetScope) :
    ∀ cap ∈ c.captures, cap.defScope ≤ targetScope :=
  FermixFormal.Closures.closure_cannot_escape_captured_scope c targetScope hws hflow

example (c : Capture) (cs : List Capture)
    (hexcl : capturesExclusive (c :: cs)) (hmode : c.mode = .Inout)
    (c' : Capture) (hmem : c' ∈ cs) :
    ¬ c.place.overlaps c'.place :=
  FermixFormal.Closures.closure_captures_respect_exclusivity c cs hexcl hmode c' hmem

end SpecCheck.Closures

/-! ## `FermixFormal.OsKernel` (`fermix-os` VMM / SPSC / PMM Lock) -/

namespace SpecCheck.OsKernel

open FermixFormal.OsKernel

example (permMode : Nat) (flags : UInt64)
    (h : pteFlagsForPerm permMode = some flags) :
    pteSatisfiesWX flags :=
  FermixFormal.OsKernel.vmm_wx_invariant permMode flags h

example : pteFlagsForPerm permRwxForbidden = none :=
  FermixFormal.OsKernel.vmm_rwx_rejected

example (idx : UInt64) : (idx &&& spscMask).toNat < spscCap :=
  FermixFormal.OsKernel.spsc_mask_in_bounds idx

example (q : SpscState) (hv : q.valid) : (spscPushStep q).1.valid :=
  FermixFormal.OsKernel.spsc_push_preserves_bound q hv

example (q : SpscState) (hv : q.valid) : (spscPopStep q).1.valid :=
  FermixFormal.OsKernel.spsc_pop_preserves_bound q hv

example (bm : FrameBitmap) (f1 f2 : Nat)
    (h2 : pmmValidAlloc (pmmMarkUsed bm f1) f2) : f2 ≠ f1 :=
  FermixFormal.OsKernel.pmm_alloc_disjoint bm f1 f2 h2

example : pteFlagsForPerm PERM_USER_RX = some (ptePresent ||| pteUser) := by decide
example : pteFlagsForPerm PERM_USER_RWX_FORBIDDEN = none :=
  FermixFormal.OsKernel.vmm_user_rwx_rejected
example : pteFlagsForPerm PERM_MMIO_UC_NX =
    some (ptePresent ||| pteWritable ||| ptePwt ||| ptePcd ||| pteNx) :=
  FermixFormal.OsKernel.vmm_mmio_sets_pcd_pwt_nx.1
example (permMode : Nat) (flags : UInt64)
    (hmode : IsKernelPermMode permMode)
    (h : pteFlagsForPerm permMode = some flags) : (flags &&& pteUser) = 0 :=
  FermixFormal.OsKernel.vmm_kernel_modes_no_user permMode flags hmode h
example (st : HostBridgeState) (guestId channelId payloadLen : Nat) :
    validateBridgeFrame st guestId channelId opAmbientHostRoot payloadLen =
      bridgeErrNoAmbientRoot :=
  FermixFormal.OsKernel.host_bridge_ambient_root_rejected st guestId channelId payloadLen
example (st : HostBridgeState) (guestA guestB channelId opcode payloadLen : Nat)
    (hne : guestA ≠ guestB) (hguestB : st.guestUsed guestB = true)
    (hchan : st.channelUsed channelId = true)
    (howner : st.channelGuest channelId = guestA)
    (hnotroot : opcode ≠ opAmbientHostRoot)
    (hlen : payloadLen ≤ bridgeMaxPayload) :
    validateBridgeFrame st guestB channelId opcode payloadLen = bridgeErrCapDenied :=
  FermixFormal.OsKernel.host_bridge_cross_guest_channel_denied
    st guestA guestB channelId opcode payloadLen hne hguestB hchan howner hnotroot hlen

end SpecCheck.OsKernel

/-! ## `FermixFormal.Basic` (Advertised Surface Lock) -/

namespace SpecCheck.Basic

open FermixFormal

example (t : Ty) (h : t.isSend = true) : t.containsRawPtr = false :=
  FermixFormal.send_no_raw_ptr t h
example (x c : Interval.I64) (hc : 0 ≤ c.toInt) :
    0 ≤ (x &&& c).toInt ∧ (x &&& c).toInt ≤ c.toInt :=
  FermixFormal.bit_and_nonneg_sound x c hc
example (a b : Interval.Interval) (x y : Interval.I64) (hx : a.contains x) (hy : b.contains y) :
    (a.mulWrapSound b).contains (x * y) :=
  FermixFormal.mul_wrap_sound a b x y hx hy
example : ResilientABI.ABICompatibleEvolution ResilientABI.exampleVWTv1 ResilientABI.exampleVWTv2 [0, 1] :=
  FermixFormal.vwt_reorder_and_add_field_safe

end SpecCheck.Basic

-- PackageDeps (package dependency DAG & supply-chain capability confinement)
#check @FermixFormal.PackageDeps.dep_graph_acyclic
#check @FermixFormal.PackageDeps.supply_chain_cap_confinement
#check @FermixFormal.PackageDeps.zero_cap_dep_cannot_exfiltrate
#check @FermixFormal.PackageDeps.transitive_deps_sha_pinned
#check @FermixFormal.PackageDeps.ambient_dep_poisoning_witness

/-! ## `FermixFormal.FCoreBCE` (Stage-1 F-Core Bulk Slice, Dominated BCE & Ghost Erasure Lock) -/

namespace SpecCheck.FCoreBCE

open FermixFormal
open FermixFormal.Interval
open FermixFormal.FCoreBCE

example (off len slen : I64) (hguard : BulkSliceGuard off len slen) :
    (slen - off).toInt = slen.toInt - off.toInt ∧
    (off + len).toInt = off.toInt + len.toInt ∧
    (off + len).toInt ≤ slen.toInt ∧
    ∀ k : I64, 0 ≤ k.toInt → k.toInt < len.toInt →
      (off + k).toInt = off.toInt + k.toInt ∧
      0 ≤ (off + k).toInt ∧
      (off + k).toInt < slen.toInt :=
  FermixFormal.FCoreBCE.bulk_slice_guard_overflow_free off len slen hguard

example :
    let off : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)
    let len : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)
    let slen : BitVec 64 := BitVec.ofNat 64 10
    off.toNat + len.toNat ≥ 2 ^ 64 ∧
    (off + len) ≤ slen ∧
    slen.toNat < off.toNat :=
  FermixFormal.FCoreBCE.naive_bulk_slice_wraparound_witness_u64

example :
    let off : I64 := BitVec.ofInt 64 (2 ^ 62)
    let len : I64 := BitVec.ofInt 64 (2 ^ 62)
    let slen : I64 := BitVec.ofInt 64 10
    0 ≤ off.toInt ∧ 0 ≤ len.toInt ∧ 0 ≤ slen.toInt ∧
    (off + len).toInt ≤ slen.toInt ∧
    off.toInt + len.toInt > slen.toInt ∧
    ¬ BulkSliceGuard off len slen :=
  FermixFormal.FCoreBCE.naive_bulk_slice_wraparound_witness_i64

example (base n slen : I64) :
    EarlyExitRejects base n slen = false ↔ DominatedLoopGuard base n slen :=
  FermixFormal.FCoreBCE.early_exit_false_iff_dominated_guard base n slen

example {α : Type} (s : Slice α) (base n i : I64)
    (hguard : DominatedLoopGuard base n s.slen)
    (hi0 : 0 ≤ i.toInt) (hin : i.toInt < n.toInt) :
    0 ≤ (base + i).toInt ∧
    (base + i).toInt < s.slen.toInt ∧
    checkedIndex s (base + i) = some (uncheckedIndex s (base + i)) :=
  FermixFormal.FCoreBCE.dominated_guard_bce_index_equiv s base n i hguard hi0 hin

example {α : Type} (s : Slice α) (base n : I64)
    (hguard : DominatedLoopGuard base n s.slen) :
    evalCheckedLoop s base n = some (evalUncheckedLoop s base n) :=
  FermixFormal.FCoreBCE.dominated_guard_bce_loop_equiv s base n hguard

example {α : Type} (s : Slice α) (base n : I64)
    (hpass : EarlyExitRejects base n s.slen = false) :
    evalCheckedLoop s base n = some (evalUncheckedLoop s base n) :=
  FermixFormal.FCoreBCE.early_exit_guard_implies_bce s base n hpass

example (m : CoreModule) (p : BceProof)
    (hacc : fcoreCheckBceProof m p = true) :
    EmitLean.ObligationHolds (emitBceUpperObligation m p) ∧
    ∀ ρ : VarId → I64, EmitLean.EnvSatisfies m.facts ρ →
      0 ≤ (ρ p.idxVar).toInt ∧ (ρ p.idxVar).toInt < (ρ p.lenVar).toInt :=
  FermixFormal.FCoreBCE.fcore_bce_implies_lean_obligation m p hacc

example (m : CoreModule) (hall : m.bceProofs.all (fcoreCheckBceProof m) = true) :
    ∀ p ∈ m.bceProofs,
      c23ElidesBoundsCheck m p = true ∧
      EmitLean.ObligationHolds (emitBceUpperObligation m p) ∧
      ∀ ρ : VarId → I64, EmitLean.EnvSatisfies m.facts ρ →
        0 ≤ (ρ p.idxVar).toInt ∧ (ρ p.idxVar).toInt < (ρ p.lenVar).toInt :=
  FermixFormal.FCoreBCE.fcore_module_all_bce_consistent m hall

example (s : GStmt) : ghostFree (eraseGhost s) = true :=
  FermixFormal.FCoreBCE.erase_ghost_is_ghost_free s

example (s : GStmt) : eraseGhost (eraseGhost s) = eraseGhost s :=
  FermixFormal.FCoreBCE.erase_ghost_idempotent s

example (k : Nat) (s : GStmt) (σ : RStore) (γ : GStore) :
    (evalGStmt k σ γ s).map Prod.fst = evalRuntime k σ (eraseGhost s) :=
  FermixFormal.FCoreBCE.ghost_erasure_zero_byte_sound k s σ γ

example (k : Nat) (s : GStmt) (σ : RStore) (γ1 γ2 : GStore) :
    (evalGStmt k σ γ1 s).map Prod.fst = (evalGStmt k σ γ2 (eraseGhost s)).map Prod.fst :=
  FermixFormal.FCoreBCE.erase_ghost_preserves_evalGStmt k s σ γ1 γ2

example :
    fcoreCheckBceProof
      { facts := [⟨0, Interval.range 0 15⟩, ⟨1, Interval.const 16⟩],
        bceProofs := [⟨0, 0, 1, Interval.range 0 15, Interval.const 16⟩] }
      ⟨0, 0, 1, Interval.range 0 15, Interval.const 16⟩ = true := by decide

end SpecCheck.FCoreBCE

section SpecCheck.VerifiedLowering

open FermixFormal.VerifiedLowering

example (c : CoreStmt) : c.isDeferFree = true :=
  FermixFormal.VerifiedLowering.core_stmt_is_defer_free c

example (s : SurfStmt) : (lowerProgram s).isDeferFree = true :=
  FermixFormal.VerifiedLowering.lower_is_defer_free s

example (s : SurfStmt) : evalCore (lowerProgram s) = evalSurfProgram s :=
  FermixFormal.VerifiedLowering.lower_defer_preserves_semantics s

example (v u r : Int) :
    evalCore (lowerProgram (.seq (.defer (.builtinPrint v)) (.seq (.builtinPrint u) (.retOk r)))) =
      (.retOk r, [.evPrint u, .evPrint v]) :=
  FermixFormal.VerifiedLowering.lower_preserves_builtin_print v u r

example (varId : Nat) (val dVal r : Int) :
    evalCore (lowerProgram (.seq (.defer (.builtinPrint dVal)) (.seq (.sinkReinit varId val) (.retOk r)))) =
      (.retOk r, [.evDrop varId, .evSinkReinit varId val, .evPrint dVal]) :=
  FermixFormal.VerifiedLowering.lower_preserves_sink_reinit varId val dVal r

example (a b c d e : Int) :
    let prog : SurfStmt :=
      .block (
        .seq (.defer (.builtinPrint a)) (
          .seq (.errdefer (.builtinPrint b)) (
            .block (
              .seq (.defer (.builtinPrint c)) (
                .seq (.errdefer (.builtinPrint d)) (
                  .retErr e))))))
    evalCore (lowerProgram prog) = (.retErr e, [.evPrint d, .evPrint c, .evPrint b, .evPrint a]) ∧
    evalSurfProgram prog = (.retErr e, [.evPrint d, .evPrint c, .evPrint b, .evPrint a]) :=
  FermixFormal.VerifiedLowering.lifo_nested_defer_errdefer_retErr a b c d e

example (a b c d v : Int) :
    let prog : SurfStmt :=
      .block (
        .seq (.defer (.builtinPrint a)) (
          .seq (.errdefer (.builtinPrint b)) (
            .block (
              .seq (.defer (.builtinPrint c)) (
                .seq (.errdefer (.builtinPrint d)) (
                  .retOk v))))))
    evalCore (lowerProgram prog) = (.retOk v, [.evPrint c, .evPrint a]) ∧
    evalSurfProgram prog = (.retOk v, [.evPrint c, .evPrint a]) :=
  FermixFormal.VerifiedLowering.lifo_nested_defer_errdefer_retOk a b c d v

example :
    let prog : SurfStmt := .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    evalCore (lowerProgram prog) = (.retOk 0, [.evPrint 1, .evPrint 42]) ∧
    (evalCore (lowerProgram prog)).2 ≠ [.evPrint 1] :=
  FermixFormal.VerifiedLowering.regression_defer_inline_builtin_print

example :
    let inlineProg : SurfStmt :=
      .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    let blockProg : SurfStmt :=
      .seq (.defer (.block (.builtinPrint 42))) (.seq (.builtinPrint 1) (.retOk 0))
    evalCore (lowerProgram blockProg) = (.retOk 0, [.evPrint 1, .evPrint 42]) ∧
    evalCore (lowerProgram blockProg) = evalCore (lowerProgram inlineProg) :=
  FermixFormal.VerifiedLowering.regression_defer_block_matches_inline_builtin_print

example :
    let errProg : SurfStmt := .seq (.errdefer (.builtinPrint 99)) (.retErr 7)
    let okProg : SurfStmt := .seq (.errdefer (.builtinPrint 99)) (.retOk 0)
    evalCore (lowerProgram errProg) = (.retErr 7, [.evPrint 99]) ∧
    evalCore (lowerProgram okProg) = (.retOk 0, []) :=
  FermixFormal.VerifiedLowering.regression_errdefer_only_on_err

example :
    let prog : SurfStmt := .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    let buggyCore : CoreStmt :=
      .seq (.builtinPrint 1) (.seq (buggyLowerDeferBody (.builtinPrint 42)) (.retOk 0))
    evalCore buggyCore = (.retOk 0, [.evPrint 1]) ∧
    evalCore buggyCore ≠ evalSurfProgram prog :=
  FermixFormal.VerifiedLowering.buggy_drop_builtin_defer_unsound_witness

example :
    evalCore (lowerProgram (.seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0)))) =
      (.retOk 0, [.evPrint 1, .evPrint 42]) := by decide


example (s : LoopSurfStmt) :
    evalLoopCore (lowerLoopIter s) = evalLoopIterSurf s :=
  FermixFormal.VerifiedLowering.lowerLoopIter_preserves_semantics s

example (iters : List LoopSurfStmt) :
    evalLoopCoreSeq (iters.map lowerLoopIter) = evalLoopSurfSeq iters :=
  FermixFormal.VerifiedLowering.lowerLoop_preserves_trace iters

example (a b c d : Int) :
    let iter1 : LoopSurfStmt :=
      .seq (.defer (.builtinPrint a)) (.seq (.defer (.builtinPrint b)) .cont)
    let iter2 : LoopSurfStmt :=
      .seq (.defer (.builtinPrint c)) (.seq (.defer (.builtinPrint d)) .brk)
    let iter3 : LoopSurfStmt := .builtinPrint 999
    let iters : List LoopSurfStmt := [iter1, iter2, iter3]
    evalLoopCoreSeq (iters.map lowerLoopIter) = [.evPrint b, .evPrint a, .evPrint d, .evPrint c] ∧
    evalLoopSurfSeq iters = [.evPrint b, .evPrint a, .evPrint d, .evPrint c] :=
  FermixFormal.VerifiedLowering.loop_defer_lifo_on_continue_and_break a b c d

example :
    let contIter : LoopSurfStmt := .seq (.defer (.builtinPrint 10)) .cont
    let brkIter : LoopSurfStmt := .seq (.defer (.builtinPrint 20)) .brk
    evalLoopCore (buggyLowerLoopIterNoExitUnwind contIter) = (.cont, []) ∧
    evalLoopIterSurf contIter = (.cont, [.evPrint 10]) ∧
    evalLoopCore (buggyLowerLoopIterNoExitUnwind contIter) ≠ evalLoopIterSurf contIter ∧
    evalLoopCore (buggyLowerLoopIterNoExitUnwind brkIter) = (.brk, []) ∧
    evalLoopIterSurf brkIter = (.brk, [.evPrint 20]) ∧
    evalLoopCore (buggyLowerLoopIterNoExitUnwind brkIter) ≠ evalLoopIterSurf brkIter :=
  FermixFormal.VerifiedLowering.buggy_skip_loop_defer_on_continue_break_unsound_witness

example {T : Type} (r : FallibleVal T) :
    (∀ v, r = .ok v → evalTryUnwrap r = .payload v) ∧
    (∀ e, r = .err e → evalTryUnwrap r = .propagateErr e) ∧
    (∀ raw, evalTryUnwrap r ≠ .leakedResult raw) :=
  FermixFormal.VerifiedLowering.try_unwrap_no_leaked_result_wrapper r

example (s : TrySurfStmt) : (lowerTryProgram s).isDeferFree = true :=
  FermixFormal.VerifiedLowering.lowerTryProgram_is_defer_free s

example (s : TrySurfStmt) :
    evalCore (lowerTryProgram s) = evalTrySurfProgram s :=
  FermixFormal.VerifiedLowering.lowerTryProgram_preserves_semantics s

example (v errCode d e : Int) :
    let okProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e)) (.retTry (.ok v)))
    let errProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e)) (.retTry (.err errCode)))
    evalCore (lowerTryProgram okProg) = (.retOk v, [.evPrint d]) ∧
    evalTrySurfProgram okProg = (.retOk v, [.evPrint d]) ∧
    evalCore (lowerTryProgram errProg) = (.retErr errCode, [.evPrint e, .evPrint d]) ∧
    evalTrySurfProgram errProg = (.retErr errCode, [.evPrint e, .evPrint d]) :=
  FermixFormal.VerifiedLowering.try_return_unwrap_semantics v errCode d e

example (errCode d e retVal : Int) :
    let okTrueProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e))
        (.seq (.assertTry (.ok true)) (.retOk retVal)))
    let okFalseProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e))
        (.seq (.assertTry (.ok false)) (.retOk retVal)))
    let errProg : TrySurfStmt :=
      .seq (.defer (.builtinPrint d)) (.seq (.errdefer (.builtinPrint e))
        (.seq (.assertTry (.err errCode)) (.retOk retVal)))
    evalCore (lowerTryProgram okTrueProg) = (.retOk retVal, [.evAssert true, .evPrint d]) ∧
    evalCore (lowerTryProgram okFalseProg) = (.panicked (-1), [.evAssert false, .evPanic (-1)]) ∧
    evalCore (lowerTryProgram errProg) = (.retErr errCode, [.evPrint e, .evPrint d]) :=
  FermixFormal.VerifiedLowering.try_assert_unwrap_semantics errCode d e retVal

example :
    buggyEvalTryUnwrapLeak (.ok (42 : Int)) = .leakedResult (.ok 42) ∧
    evalTryUnwrap (.ok (42 : Int)) = .payload 42 ∧
    buggyEvalTryUnwrapLeak (.ok (42 : Int)) ≠ evalTryUnwrap (.ok (42 : Int)) ∧
    buggyEvalTryUnwrapLeak (.err (7 : Int) : FallibleVal Int) = .leakedResult (.err 7) ∧
    evalTryUnwrap (.err (7 : Int) : FallibleVal Int) = .propagateErr 7 ∧
    buggyEvalTryUnwrapLeak (.err (7 : Int) : FallibleVal Int) ≠
      evalTryUnwrap (.err (7 : Int) : FallibleVal Int) :=
  FermixFormal.VerifiedLowering.buggy_try_unwrap_leak_unsound_witness

example (s : MatchSurfStmt) : (lowerMatchProgram s).isDeferFree = true :=
  FermixFormal.VerifiedLowering.lowerMatchProgram_is_defer_free s

example (s : MatchSurfStmt) :
    evalCore (lowerMatchProgram s) = evalMatchSurfProgram s :=
  FermixFormal.VerifiedLowering.lowerMatchProgram_preserves_semantics s

example (outerD armD1 armD2 afterMatch retVal : Int) :
    let armBody : MatchSurfStmt :=
      .seq (.defer (.builtinPrint armD1)) (.defer (.builtinPrint armD2))
    let prog : MatchSurfStmt :=
      .seq (.defer (.builtinPrint outerD)) (
        .seq (.matchStmt 1 (.cons 1 armBody (.fallback .skip))) (
          .seq (.builtinPrint afterMatch) (.retOk retVal)))
    (lowerMatchProgram prog).isDeferFree = true ∧
    evalCore (lowerMatchProgram prog) =
      (.retOk retVal, [.evPrint armD2, .evPrint armD1, .evPrint afterMatch, .evPrint outerD]) ∧
    evalMatchSurfProgram prog =
      (.retOk retVal, [.evPrint armD2, .evPrint armD1, .evPrint afterMatch, .evPrint outerD]) :=
  FermixFormal.VerifiedLowering.match_arm_defer_lifo_normal_exit outerD armD1 armD2 afterMatch retVal

example (outerD outerE armD armE retVal errCode : Int) :
    let okArm : MatchSurfStmt :=
      .seq (.defer (.builtinPrint armD)) (.seq (.errdefer (.builtinPrint armE)) (.retOk retVal))
    let errArm : MatchSurfStmt :=
      .seq (.defer (.builtinPrint armD)) (.seq (.errdefer (.builtinPrint armE)) (.retErr errCode))
    let okProg : MatchSurfStmt :=
      .seq (.defer (.builtinPrint outerD)) (.seq (.errdefer (.builtinPrint outerE)) (
        .seq (.matchStmt 1 (.cons 1 okArm (.fallback .skip))) (.builtinPrint 999)))
    let errProg : MatchSurfStmt :=
      .seq (.defer (.builtinPrint outerD)) (.seq (.errdefer (.builtinPrint outerE)) (
        .seq (.matchStmt 1 (.cons 1 errArm (.fallback .skip))) (.builtinPrint 999)))
    evalCore (lowerMatchProgram okProg) = (.retOk retVal, [.evPrint armD, .evPrint outerD]) ∧
    evalMatchSurfProgram okProg = (.retOk retVal, [.evPrint armD, .evPrint outerD]) ∧
    evalCore (lowerMatchProgram errProg) =
      (.retErr errCode, [.evPrint armE, .evPrint armD, .evPrint outerE, .evPrint outerD]) ∧
    evalMatchSurfProgram errProg =
      (.retErr errCode, [.evPrint armE, .evPrint armD, .evPrint outerE, .evPrint outerD]) :=
  FermixFormal.VerifiedLowering.match_arm_defer_lifo_early_return outerD outerE armD armE retVal errCode

example :
    let prog : MatchSurfStmt :=
      .seq (.matchStmt 1 (.cons 1 (.seq (.defer (.builtinPrint 77)) (.retOk 0)) (.fallback .skip)))
        (.retOk 1)
    let buggyCore : CoreStmt :=
      .seq (.ifThenElse true (.retOk 0) .skip) (.retOk 1)
    evalCore buggyCore = (.retOk 0, []) ∧
    evalMatchSurfProgram prog = (.retOk 0, [.evPrint 77]) ∧
    evalCore buggyCore ≠ evalMatchSurfProgram prog :=
  FermixFormal.VerifiedLowering.buggy_skip_match_arm_defer_unsound_witness

end SpecCheck.VerifiedLowering

/-! ## FermixFormal.TranslationValidator -/
namespace SpecCheck.TranslationValidator

open FermixFormal.VerifiedLowering
open FermixFormal.TranslationValidator

example (surf : SurfStmt) (core : CoreStmt) :
    validateWitness surf core =
      (if evalCore core = evalSurfProgram surf then
        .ok
      else
        .mismatch (evalSurfProgram surf) (evalCore core)) := rfl

example (surf : SurfStmt) (core : CoreStmt) :
    validateWitness surf core = .ok ↔ evalCore core = evalSurfProgram surf :=
  FermixFormal.TranslationValidator.validateWitness_iff surf core

example (surf : SurfStmt) (core : CoreStmt)
    (h : validateWitness surf core = .ok) :
    evalCore core = evalSurfProgram surf :=
  FermixFormal.TranslationValidator.validateWitness_sound surf core h

example (surf : SurfStmt) :
    validateWitness surf (lowerProgram surf) = .ok :=
  FermixFormal.TranslationValidator.validateWitness_complete_for_ref surf

example (surf : SurfStmt) (core : CoreStmt)
    (exp act : Outcome × List TraceEvent)
    (h : validateWitness surf core = .mismatch exp act) :
    exp = evalSurfProgram surf ∧ act = evalCore core ∧ act ≠ exp :=
  FermixFormal.TranslationValidator.validateWitness_mismatch_sound surf core exp act h

example (core : CoreStmt)
    (hDrop : evalCore core = (.retOk 0, [.evPrint 1])) :
    validateWitness
      (.seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0)))
      core ≠ .ok :=
  FermixFormal.TranslationValidator.validateWitness_rejects_dropped_defer_builtin core hDrop

example :
    let prog : SurfStmt := .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
    let buggyCore : CoreStmt :=
      .seq (.builtinPrint 1) (.seq (buggyLowerDeferBody (.builtinPrint 42)) (.retOk 0))
    validateWitness prog buggyCore =
      .mismatch (.retOk 0, [.evPrint 1, .evPrint 42]) (.retOk 0, [.evPrint 1]) :=
  FermixFormal.TranslationValidator.validateWitness_rejects_buggy_lower_defer_builtin

example :
    let prog : SurfStmt :=
      .seq (.defer (.builtinPrint 1)) (.seq (.defer (.builtinPrint 2)) (.retOk 0))
    let swappedCore : CoreStmt :=
      .seq (.builtinPrint 1) (.seq (.builtinPrint 2) (.retOk 0))
    validateWitness prog swappedCore =
      .mismatch (.retOk 0, [.evPrint 2, .evPrint 1]) (.retOk 0, [.evPrint 1, .evPrint 2]) :=
  FermixFormal.TranslationValidator.validateWitness_rejects_swapped_lifo

example :
    let prog : SurfStmt := .seq (.errdefer (.builtinPrint 99)) (.retOk 0)
    let buggyCore : CoreStmt := .seq (.builtinPrint 99) (.retOk 0)
    validateWitness prog buggyCore =
      .mismatch (.retOk 0, []) (.retOk 0, [.evPrint 99]) :=
  FermixFormal.TranslationValidator.validateWitness_rejects_errdefer_on_retOk

example :
    let prog : SurfStmt :=
      .seq (.defer (.builtinPrint 77)) (.seq (.sinkReinit 0 10) (.retOk 0))
    let buggyCore : CoreStmt :=
      .seq (.assign 0 10) (.seq (.builtinPrint 77) (.retOk 0))
    validateWitness prog buggyCore =
      .mismatch
        (.retOk 0, [.evDrop 0, .evSinkReinit 0 10, .evPrint 77])
        (.retOk 0, [.evAssign 0 10, .evPrint 77]) :=
  FermixFormal.TranslationValidator.validateWitness_rejects_missing_sinkReinit

example :
    validateWitness
      (.seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0)))
      (.seq (.builtinPrint 1) (.seq (.builtinPrint 42) (.retOk 0))) = .ok := by decide


open FermixFormal.VerifiedDropBceLowering in
example (surf : DropSurfStmt) (core : DropCoreStmt) :
    validateDropWitness surf core = .ok ↔ evalDropCore core = evalDropSurfProgram surf :=
  FermixFormal.TranslationValidator.validateDropWitness_iff surf core

open FermixFormal.VerifiedDropBceLowering in
example (surf : DropSurfStmt) (core : DropCoreStmt)
    (h : validateDropWitness surf core = .ok) :
    evalDropCore core = evalDropSurfProgram surf :=
  FermixFormal.TranslationValidator.validateDropWitness_sound surf core h

open FermixFormal.VerifiedDropBceLowering in
example (surf : DropSurfStmt) :
    validateDropWitness surf (lowerDropProgram surf) = .ok :=
  FermixFormal.TranslationValidator.validateDropWitness_complete_for_ref surf

open FermixFormal.VerifiedDropBceLowering in
example (surf : DropSurfStmt) (core : DropCoreStmt)
    (exp act : List DropEvent)
    (h : validateDropWitness surf core = .mismatch exp act) :
    exp = evalDropSurfProgram surf ∧ act = evalDropCore core ∧ act ≠ exp :=
  FermixFormal.TranslationValidator.validateDropWitness_mismatch_sound surf core exp act h

open FermixFormal.VerifiedDropBceLowering in
example :
    let prog : DropSurfStmt := .seq (.varDecl 0) (.branch true (.sinkMove 0) .skip)
    let buggyCore : DropCoreStmt :=
      .seq (.flagSet 0) (.seq (.branch true .skip .skip) (.ifFlagDrop 0))
    validateDropWitness prog buggyCore = .mismatch [] [.evDrop 0] :=
  FermixFormal.TranslationValidator.validateDropWitness_rejects_double_drop

open FermixFormal.VerifiedDropBceLowering in
example :
    let prog : DropSurfStmt := .seq (.varDecl 0) (.branch false (.sinkMove 0) .skip)
    let buggyCore : DropCoreStmt :=
      .seq (.flagSet 0) (.branch false (.flagClear 0) .skip)
    validateDropWitness prog buggyCore = .mismatch [.evDrop 0] [] :=
  FermixFormal.TranslationValidator.validateDropWitness_rejects_missed_drop

open FermixFormal.VerifiedDropBceLowering in
example (surf : BceSurfStmt) (core : BceCoreStmt) :
    validateBceWitness surf core = .ok ↔ evalBceCore core = evalBceSurf surf :=
  FermixFormal.TranslationValidator.validateBceWitness_iff surf core

open FermixFormal.VerifiedDropBceLowering in
example (surf : BceSurfStmt) (core : BceCoreStmt)
    (h : validateBceWitness surf core = .ok) :
    evalBceCore core = evalBceSurf surf :=
  FermixFormal.TranslationValidator.validateBceWitness_sound surf core h

open FermixFormal.VerifiedDropBceLowering in
example (surf : BceSurfStmt) :
    validateBceWitness surf (lowerBceStmt surf) = .ok :=
  FermixFormal.TranslationValidator.validateBceWitness_complete_for_ref surf

open FermixFormal.VerifiedDropBceLowering in
example (surf : BceSurfStmt) (core : BceCoreStmt)
    (exp act : BceOutcome × List BceEvent)
    (h : validateBceWitness surf core = .mismatch exp act) :
    exp = evalBceSurf surf ∧ act = evalBceCore core ∧ act ≠ exp :=
  FermixFormal.TranslationValidator.validateBceWitness_mismatch_sound surf core exp act h

open FermixFormal.VerifiedDropBceLowering in
example :
    validateBceWitness (.checkedLoop 4 3) (.uncheckedLoop 4) =
      .mismatch
        (.oobTrap 3 3, [.evAccess 0, .evAccess 1, .evAccess 2])
        (.ok, [.evAccess 0, .evAccess 1, .evAccess 2, .evAccess 3]) :=
  FermixFormal.TranslationValidator.validateBceWitness_rejects_unguarded_oob_bce

open FermixFormal.VerifiedDropBceLowering in
example :
    validateBceWitness (.ifBoundLeLen 4 3 (.checkedLoop 4 3)) (.uncheckedLoop 4) =
      .mismatch
        (.ok, [])
        (.ok, [.evAccess 0, .evAccess 1, .evAccess 2, .evAccess 3]) :=
  FermixFormal.TranslationValidator.validateBceWitness_rejects_elided_guard_oob_bce


open FermixFormal.DynamicCursorBce in
example (g : CursorGuardSpec) (accesses : List CursorAccessSpec) :
    validateCursorBceWitness g accesses = .ok ↔ ∀ a ∈ accesses, cursorAccessValid g a :=
  FermixFormal.TranslationValidator.validateCursorBceWitness_iff g accesses

open FermixFormal.DynamicCursorBce in
example (g : CursorGuardSpec) (accesses : List CursorAccessSpec)
    (h : validateCursorBceWitness g accesses = .ok) :
    ∀ a ∈ accesses,
      a.width = a.op.expectedWidth ∧
      (a.elided = true →
        CursorGuard g.pos g.margin g.len ∧
        g.pos + a.offset + a.width ≤ g.len ∧
        ∀ j < a.width, g.pos + a.offset + j < g.len) :=
  FermixFormal.TranslationValidator.validateCursorBceWitness_sound g accesses h

example (g : CursorGuardSpec) (accesses : List CursorAccessSpec)
    (h : ∀ a ∈ accesses, cursorAccessValid g a) :
    validateCursorBceWitness g accesses = .ok :=
  FermixFormal.TranslationValidator.validateCursorBceWitness_complete g accesses h

example :
    let g : CursorGuardSpec := { pos := 0, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 10, width := 8, elided := true }]
    validateCursorBceWitness g accesses = .invalid (.offsetOutOfMargin 0 10 8 16) :=
  FermixFormal.TranslationValidator.validateCursorBceWitness_rejects_elided_oob_load_u64_le

example :
    let g : CursorGuardSpec := { pos := 56, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 0, width := 8, elided := true }]
    validateCursorBceWitness g accesses = .invalid (.guardViolated 0 56 16 64) :=
  FermixFormal.TranslationValidator.validateCursorBceWitness_rejects_violated_guard

example :
    let g : CursorGuardSpec := { pos := 0, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 0, width := 4, elided := true }]
    validateCursorBceWitness g accesses = .invalid (.widthMismatch 0 .loadU64Le 8 4) :=
  FermixFormal.TranslationValidator.validateCursorBceWitness_rejects_width_mismatch

example :
    let g : CursorGuardSpec := { pos := 60, margin := 16, len := 64 }
    let accesses : List CursorAccessSpec :=
      [{ op := .loadU64Le, offset := 20, width := 8, elided := false }]
    validateCursorBceWitness g accesses = .ok :=
  FermixFormal.TranslationValidator.validateCursorBceWitness_accepts_non_elided_even_when_guard_violated

end SpecCheck.TranslationValidator

/-! ## FermixFormal.VerifiedDropBceLowering -/
namespace SpecCheck.VerifiedDropBceLowering

open FermixFormal.VerifiedDropBceLowering

example (s : DropSurfStmt) :
    evalDropCore (lowerDropProgram s) = evalDropSurfProgram s :=
  FermixFormal.VerifiedDropBceLowering.dropFlag_lowering_preserves_trace s

example (locals : List LocalId) (flags : LocalId → Bool) (x : LocalId)
    (hClear : flags x = false) :
    (evalDropCoreFrom (emitUnwindFlags locals) flags).2.count (.evDrop x) = 0 :=
  FermixFormal.VerifiedDropBceLowering.dropFlag_unwind_cleared_zero locals flags x hClear

example (locals : List LocalId) (flags : LocalId → Bool) (x : LocalId) :
    (evalDropCoreFrom (emitUnwindFlags locals) flags).2.count (.evDrop x) ≤ 1 :=
  FermixFormal.VerifiedDropBceLowering.dropFlag_unwind_at_most_once locals flags x

example (x : LocalId) (cond : Bool) :
    let prog : DropSurfStmt := .seq (.varDecl x) (.branch cond (.sinkMove x) .skip)
    (evalDropCore (lowerDropProgram prog)).count (.evDrop x) ≤ 1 ∧
    (cond = true → evalDropCore (lowerDropProgram prog) = []) ∧
    (cond = false → evalDropCore (lowerDropProgram prog) = [.evDrop x]) :=
  FermixFormal.VerifiedDropBceLowering.dropFlag_no_double_drop x cond

example (x : LocalId) :
    let liveOverwrite : DropSurfStmt := .seq (.varDecl x) (.overwrite x)
    let movedOverwrite : DropSurfStmt :=
      .seq (.varDecl x) (.seq (.sinkMove x) (.overwrite x))
    evalDropCore (lowerDropProgram liveOverwrite) = [.evDrop x, .evDrop x] ∧
    evalDropSurfProgram liveOverwrite = [.evDrop x, .evDrop x] ∧
    evalDropCore (lowerDropProgram movedOverwrite) = [.evDrop x] ∧
    evalDropSurfProgram movedOverwrite = [.evDrop x] :=
  FermixFormal.VerifiedDropBceLowering.dropFlag_overwrite_drops_old_once x

example (x : LocalId) (cond : Bool) :
    let prog : DropSurfStmt :=
      .seq (.varDecl x) (.seq (.branch cond (.sinkMove x) .skip) (.overwrite x))
    (cond = true → evalDropCore (lowerDropProgram prog) = [.evDrop x]) ∧
    (cond = false → evalDropCore (lowerDropProgram prog) = [.evDrop x, .evDrop x]) :=
  FermixFormal.VerifiedDropBceLowering.dropFlag_cond_move_then_overwrite x cond

example (x y : LocalId) (cond : Bool) (hxy : x ≠ y) :
    let prog : DropSurfStmt :=
      .seq (.varDecl x) (.seq (.varDecl y) (.branch cond (.sinkMove y) .skip))
    (cond = false → evalDropCore (lowerDropProgram prog) = [.evDrop y, .evDrop x]) ∧
    (cond = true → evalDropCore (lowerDropProgram prog) = [.evDrop x]) :=
  FermixFormal.VerifiedDropBceLowering.dropFlag_lifo_order x y cond hxy

example (bound len : Nat) (h : bound ≤ len) :
    evalCheckedLoop bound len = evalUncheckedLoop bound :=
  FermixFormal.VerifiedDropBceLowering.bce_checked_loop_eq_unchecked_of_le bound len h

example (bound len : Nat) (h : bound ≤ len) :
    (evalUncheckedLoop bound).1 = .ok ∧
    ∀ ev ∈ (evalUncheckedLoop bound).2, ∃ i, ev = .evAccess i ∧ i < len :=
  FermixFormal.VerifiedDropBceLowering.bce_unchecked_loop_zero_traps_zero_oob bound len h

example (bound len : Nat) :
    let surf : BceSurfStmt := .ifBoundLeLen bound len (.checkedLoop bound len)
    let core : BceCoreStmt := lowerBceStmt surf
    core = .ifBoundLeLen bound len (.uncheckedLoop bound) ∧
    evalBceCore core = evalBceSurf surf ∧
    (bound ≤ len →
      evalBceCore core = evalUncheckedLoop bound ∧
      (evalBceCore core).1 = .ok ∧
      ∀ ev ∈ (evalBceCore core).2, ∃ i, ev = .evAccess i ∧ i < len) :=
  FermixFormal.VerifiedDropBceLowering.bce_guarded_loop_preserves_semantics bound len

example (s : BceSurfStmt) :
    evalBceCore (lowerBceStmt s) = evalBceSurf s :=
  FermixFormal.VerifiedDropBceLowering.lowerBce_preserves_semantics s

example :
    evalCheckedLoop 4 3 = (.oobTrap 3 3, [.evAccess 0, .evAccess 1, .evAccess 2]) ∧
    evalUncheckedLoop 4 = (.ok, [.evAccess 0, .evAccess 1, .evAccess 2, .evAccess 3]) ∧
    evalCheckedLoop 4 3 ≠ evalUncheckedLoop 4 :=
  FermixFormal.VerifiedDropBceLowering.bce_unguarded_lowering_unsound_witness

example :
    evalDropCore (lowerDropProgram (.seq (.varDecl 0) (.branch true (.sinkMove 0) .skip))) = [] := by
  decide

example :
    evalBceCore (lowerBceStmt (.ifBoundLeLen 3 4 (.checkedLoop 3 4))) =
      (.ok, [.evAccess 0, .evAccess 1, .evAccess 2]) := by
  decide


example (s : FieldDropSurfStmt) :
    evalDropCore (lowerFieldDropProgram s) = evalFieldDropSurfProgram s :=
  FermixFormal.VerifiedDropBceLowering.fieldDrop_lowering_preserves_trace s

example (f1 f2 : LocalId) (hne : f1 ≠ f2) :
    let liveOverwrite : FieldDropSurfStmt :=
      .seq (.initStruct [f1, f2]) (.overwriteField f1)
    let movedOverwrite : FieldDropSurfStmt :=
      .seq (.initStruct [f1, f2]) (.seq (.moveField f1) (.overwriteField f1))
    evalDropCore (lowerFieldDropProgram liveOverwrite) = [.evDrop f1, .evDrop f2, .evDrop f1] ∧
    evalFieldDropSurfProgram liveOverwrite = [.evDrop f1, .evDrop f2, .evDrop f1] ∧
    evalDropCore (lowerFieldDropProgram movedOverwrite) = [.evDrop f2, .evDrop f1] ∧
    evalFieldDropSurfProgram movedOverwrite = [.evDrop f2, .evDrop f1] :=
  FermixFormal.VerifiedDropBceLowering.struct_field_overwrite_drop_before_write_sound f1 f2 hne

example :
    let prog : FieldDropSurfStmt := .seq (.initStruct [0, 1]) (.overwriteField 0)
    evalDropCore (buggyLowerFieldDropProgramDirectOverwrite prog) = [.evDrop 1, .evDrop 0] ∧
    evalFieldDropSurfProgram prog = [.evDrop 0, .evDrop 1, .evDrop 0] ∧
    (evalDropCore (buggyLowerFieldDropProgramDirectOverwrite prog)).count (.evDrop 0) = 1 ∧
    (evalFieldDropSurfProgram prog).count (.evDrop 0) = 2 ∧
    evalDropCore (buggyLowerFieldDropProgramDirectOverwrite prog) ≠ evalFieldDropSurfProgram prog :=
  FermixFormal.VerifiedDropBceLowering.buggy_direct_field_overwrite_leaks_old_value_witness

end SpecCheck.VerifiedDropBceLowering

/-! ## FermixFormal.DynamicCursorBce -/
namespace SpecCheck.DynamicCursorBce

open FermixFormal.DynamicCursorBce

example (pos margin len : Nat) : CursorGuard pos margin len = (pos + margin ≤ len) := rfl
example (ip srcLen op dstLen : Nat) :
    Lz4HotLoopGuard ip srcLen op dstLen = (ip + 16 ≤ srcLen ∧ op + 32 ≤ dstLen) := rfl

example (pos K len c : Nat) (hguard : CursorGuard pos K len) (hc : c < K) :
    pos + c < len :=
  FermixFormal.DynamicCursorBce.cursor_guard_offset_in_bounds pos K len c hguard hc

example (buf : List UInt8) (pos K c : Nat)
    (hguard : CursorGuard pos K buf.length) (hc : c < K) :
    checkedReadByte buf (pos + c) = some (uncheckedReadByte buf (pos + c)) :=
  FermixFormal.DynamicCursorBce.cursor_guard_bce_read_equiv buf pos K c hguard hc

example (pos K len step : Nat) (hguard : CursorGuard pos K len) (hstep : step ≤ K) :
    CursorGuard (pos + step) (K - step) len :=
  FermixFormal.DynamicCursorBce.cursor_guard_advance_preserves pos K len step hguard hstep

example (pos K len step c : Nat)
    (hguard : CursorGuard pos K len) (hstep : step ≤ K) (hc : c < K - step) :
    (pos + step) + c < len :=
  FermixFormal.DynamicCursorBce.cursor_guard_advance_offset_in_bounds pos K len step c hguard hstep hc

example (off width len : Nat) (h : off + width ≤ len) :
    ∀ j < width, off + j < len :=
  FermixFormal.DynamicCursorBce.fixed_width_load_bytes_in_bounds off width len h

example (buf : List UInt8) (off width : Nat) :
    uncheckedLoadLeNat buf off width < 2 ^ (8 * width) :=
  FermixFormal.DynamicCursorBce.uncheckedLoadLeNat_lt_pow buf off width

example (buf : List UInt8) (off width : Nat) (h : off + width ≤ buf.length) :
    checkedLoadLeNat buf off width = some (uncheckedLoadLeNat buf off width) :=
  FermixFormal.DynamicCursorBce.checked_load_le_eq_unchecked buf off width h

example (buf : List UInt8) (off : Nat) (h : off + 2 ≤ buf.length) :
    (∀ j < 2, off + j < buf.length) ∧
    checkedLoadU16Le buf off = some (uncheckedLoadU16Le buf off) ∧
    uncheckedLoadLeNat buf off 2 < 2 ^ 16 :=
  FermixFormal.DynamicCursorBce.load_u16_le_sound buf off h

example (buf : List UInt8) (off : Nat) (h : off + 4 ≤ buf.length) :
    (∀ j < 4, off + j < buf.length) ∧
    checkedLoadU32Le buf off = some (uncheckedLoadU32Le buf off) ∧
    uncheckedLoadLeNat buf off 4 < 2 ^ 32 :=
  FermixFormal.DynamicCursorBce.load_u32_le_sound buf off h

example (buf : List UInt8) (off : Nat) (h : off + 8 ≤ buf.length) :
    (∀ j < 8, off + j < buf.length) ∧
    checkedLoadU64Le buf off = some (uncheckedLoadU64Le buf off) ∧
    uncheckedLoadLeNat buf off 8 < 2 ^ 64 :=
  FermixFormal.DynamicCursorBce.load_u64_le_sound buf off h

example (srcOff dstOff width srcLen dstLen : Nat)
    (hsrc : srcOff + width ≤ srcLen) (hdst : dstOff + width ≤ dstLen) :
    ∀ j < width, srcOff + j < srcLen ∧ dstOff + j < dstLen :=
  FermixFormal.DynamicCursorBce.wildcopy_bytes_in_bounds srcOff dstOff width srcLen dstLen hsrc hdst

example (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff width : Nat) :
    (uncheckedWildcopy src srcOff dst dstOff width).length = dst.length :=
  FermixFormal.DynamicCursorBce.uncheckedWildcopy_length src srcOff dst dstOff width

example (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff width : Nat)
    (hsrc : srcOff + width ≤ src.length) (hdst : dstOff + width ≤ dst.length) :
    checkedWildcopy src srcOff dst dstOff width =
      some (uncheckedWildcopy src srcOff dst dstOff width) :=
  FermixFormal.DynamicCursorBce.checked_wildcopy_eq_unchecked src srcOff dst dstOff width hsrc hdst

example (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff width i : Nat)
    (hout : i < dstOff ∨ dstOff + width ≤ i) :
    (uncheckedWildcopy src srcOff dst dstOff width)[i]? = dst[i]? :=
  FermixFormal.DynamicCursorBce.wildcopy_preserves_outside src srcOff dst dstOff width i hout

example (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff width j : Nat)
    (hsrc : srcOff + width ≤ src.length) (hdst : dstOff + width ≤ dst.length) (hj : j < width) :
    (uncheckedWildcopy src srcOff dst dstOff width)[dstOff + j]? = src[srcOff + j]? :=
  FermixFormal.DynamicCursorBce.wildcopy_writes_window src srcOff dst dstOff width j hsrc hdst hj

example (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat)
    (hsrc : srcOff + 8 ≤ src.length) (hdst : dstOff + 8 ≤ dst.length) :
    (∀ j < 8, srcOff + j < src.length ∧ dstOff + j < dst.length) ∧
    checkedCopy8 src srcOff dst dstOff = some (uncheckedCopy8 src srcOff dst dstOff) ∧
    (uncheckedCopy8 src srcOff dst dstOff).length = dst.length ∧
    (∀ j < 8, (uncheckedCopy8 src srcOff dst dstOff)[dstOff + j]? = src[srcOff + j]?) ∧
    (∀ i, (i < dstOff ∨ dstOff + 8 ≤ i) →
      (uncheckedCopy8 src srcOff dst dstOff)[i]? = dst[i]?) :=
  FermixFormal.DynamicCursorBce.copy_8_sound src srcOff dst dstOff hsrc hdst

example (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat)
    (hsrc : srcOff + 16 ≤ src.length) (hdst : dstOff + 16 ≤ dst.length) :
    (∀ j < 16, srcOff + j < src.length ∧ dstOff + j < dst.length) ∧
    checkedCopy16 src srcOff dst dstOff = some (uncheckedCopy16 src srcOff dst dstOff) ∧
    (uncheckedCopy16 src srcOff dst dstOff).length = dst.length ∧
    (∀ j < 16, (uncheckedCopy16 src srcOff dst dstOff)[dstOff + j]? = src[srcOff + j]?) ∧
    (∀ i, (i < dstOff ∨ dstOff + 16 ≤ i) →
      (uncheckedCopy16 src srcOff dst dstOff)[i]? = dst[i]?) :=
  FermixFormal.DynamicCursorBce.copy_16_sound src srcOff dst dstOff hsrc hdst

example (src dst : List UInt8) (ip op : Nat)
    (h : Lz4HotLoopGuard ip src.length op dst.length) :
    (∀ c < 16, checkedReadByte src (ip + c) = some (uncheckedReadByte src (ip + c))) ∧
    (∀ c ≤ 14, checkedLoadU16Le src (ip + c) = some (uncheckedLoadU16Le src (ip + c))) ∧
    (∀ c ≤ 12, checkedLoadU32Le src (ip + c) = some (uncheckedLoadU32Le src (ip + c))) ∧
    (∀ c ≤ 8, checkedLoadU64Le src (ip + c) = some (uncheckedLoadU64Le src (ip + c))) ∧
    (∀ d ≤ 24, checkedCopy8 src ip dst (op + d) = some (uncheckedCopy8 src ip dst (op + d))) ∧
    (∀ d ≤ 16, checkedCopy16 src ip dst (op + d) = some (uncheckedCopy16 src ip dst (op + d))) :=
  FermixFormal.DynamicCursorBce.lz4_hot_loop_discharges_all_intrinsics src dst ip op h

example :
    let buf : List UInt8 := [10, 20, 30]
    let pos : Nat := 2
    let K : Nat := 2
    let c : Nat := 1
    pos + K > buf.length ∧
    c < K ∧
    pos + c ≥ buf.length ∧
    checkedReadByte buf (pos + c) = none ∧
    checkedReadByte buf (pos + c) ≠ some (uncheckedReadByte buf (pos + c)) :=
  FermixFormal.DynamicCursorBce.cursor_guard_violated_oob_witness

example :
    let buf : List UInt8 := [10, 20, 30]
    let pos : Nat := 1
    let K : Nat := 2
    let c : Nat := 2
    CursorGuard pos K buf.length ∧
    c ≥ K ∧
    pos + c ≥ buf.length ∧
    checkedReadByte buf (pos + c) = none ∧
    checkedReadByte buf (pos + c) ≠ some (uncheckedReadByte buf (pos + c)) :=
  FermixFormal.DynamicCursorBce.cursor_offset_exceeds_margin_oob_witness

example :
    let buf3 : List UInt8 := [1, 2, 3]
    let buf5 : List UInt8 := [1, 2, 3, 4, 5]
    let buf9 : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8, 9]
    (2 + 2 > buf3.length ∧ checkedLoadU16Le buf3 2 = none) ∧
    (2 + 4 > buf5.length ∧ checkedLoadU32Le buf5 2 = none) ∧
    (2 + 8 > buf9.length ∧ checkedLoadU64Le buf9 2 = none) :=
  FermixFormal.DynamicCursorBce.load_le_violated_guard_oob_witness

example :
    let b7 : List UInt8 := List.replicate 7 1
    let b8 : List UInt8 := List.replicate 8 2
    let b15 : List UInt8 := List.replicate 15 3
    let b16 : List UInt8 := List.replicate 16 4
    (0 + 8 > b7.length ∧ checkedCopy8 b7 0 b8 0 = none) ∧
    (0 + 8 > b7.length ∧ checkedCopy8 b8 0 b7 0 = none) ∧
    (0 + 16 > b15.length ∧ checkedCopy16 b15 0 b16 0 = none) ∧
    (0 + 16 > b15.length ∧ checkedCopy16 b16 0 b15 0 = none) :=
  FermixFormal.DynamicCursorBce.wildcopy_violated_guard_oob_witness

example :
    checkedLoadU16Le [0x34, 0x12] 0 = some (0x1234 : UInt16) ∧
    checkedLoadU32Le [0x78, 0x56, 0x34, 0x12] 0 = some (0x12345678 : UInt32) := by
  decide

end SpecCheck.DynamicCursorBce

/-! ## `FermixFormal.CfgDataflow` -/

namespace SpecCheck.CfgDataflow

open FermixFormal.CfgDataflow

example (a b : MoveLat) : a.le b = (a.join b == b) := rfl
example (a b : InitLat) : a.le b = (a.join b == b) := rfl
example (a b : MoveLat) : (a.join b).toNat = (a.toNat ||| b.toNat) :=
  MoveLat.join_toNat_eq_or a b
example (a b : MoveLat) : a.join b = b.join a := MoveLat.join_comm a b
example (a b c : MoveLat) : (a.join b).join c = a.join (b.join c) := MoveLat.join_assoc a b c
example (a : MoveLat) : a.join a = a := MoveLat.join_idem a
example (a b : InitLat) : a.join b = b.join a := InitLat.join_comm a b
example (a b c : InitLat) : (a.join b).join c = a.join (b.join c) := InitLat.join_assoc a b c
example (a : InitLat) : a.join a = a := InitLat.join_idem a
example (fn : CfgFunction) (hVal : validateCfgFunction fn = .ok) :
    ∃ eb, findBlock fn.blocks fn.entry = some eb ∧ eb.reachable = true :=
  cfg_entry_reachable fn hVal
example (w : CfgWitness) (h : validateCfgWitness w = .ok) :
    w.functions ≠ [] ∧ ∀ fn ∈ w.functions, validateCfgFunction fn = .ok :=
  validateCfgWitness_sound w h
example : MoveLat.owned.join MoveLat.moved = MoveLat.maybeMoved := by decide
example : InitLat.init.join InitLat.uninit = InitLat.uninit := by decide

end SpecCheck.CfgDataflow

/-! ## `FermixFormal.CoreIrLowering` -/

namespace SpecCheck.CoreIrLowering

open FermixFormal.CoreIrLowering

example (variantCount coveredVariants : Nat) (hasWildcard : Bool)
    (hPos : variantCount > 0)
    (hExh : coveredVariants ≥ variantCount ∨ hasWildcard = true) :
    ∀ tag < variantCount,
      evalMatchDecisionTree coveredVariants hasWildcard tag ≠ .stuckMissingVariant tag :=
  match_enum_lowering_no_stuck variantCount coveredVariants hasWildcard hPos hExh

example (fallibleCalls catchHandlers errPropagations : Nat)
    (errDefersRunBeforeReturn : Bool) (errDefers : List Nat)
    (hDefer : errDefersRunBeforeReturn = true)
    (hCover : fallibleCalls ≤ catchHandlers + errPropagations) :
    (evalTryCatchErrorExit errDefers errDefersRunBeforeReturn).errdeferCleanupOrder =
      errDefers.reverse ∧
    (evalTryCatchErrorExit errDefers errDefersRunBeforeReturn).returnedErr = true ∧
    fallibleCalls ≤ catchHandlers + errPropagations :=
  try_catch_errdefer_lifo_sound fallibleCalls catchHandlers errPropagations
    errDefersRunBeforeReturn errDefers hDefer hCover

example (closureName : String) (capturedSyms : List String)
    (escaping : Bool) (envStructFields : Nat)
    (hNonEsc : escaping = false) (hName : closureName ≠ "")
    (hFields : envStructFields = capturedSyms.length) :
    escaping = false ∧ closureName ≠ "" ∧
    (∀ i < capturedSyms.length, i < envStructFields) :=
  closure_env_capture_sound closureName capturedSyms escaping envStructFields hNonEsc hName hFields

example (w : CoreIrWitness) (h : validateCoreIrWitness w = .ok) :
    w.functions ≠ [] ∧ ∀ fn ∈ w.functions, coreIrFunctionValid fn :=
  validateCoreIrWitness_sound w h

example (evalOrder : String) (bindingCount : Nat)
    (hOrder : evalOrder = "left-to-right")
    (hCount : bindingCount > 0) :
    evalOrder = "left-to-right" ∧
    bindingCount > 0 ∧
    List.range bindingCount ≠ [] ∧
    (List.range bindingCount).length = bindingCount ∧
    (List.range bindingCount).Pairwise (· < ·) :=
  anf_seq_left_to_right_sound evalOrder bindingCount hOrder hCount

example :
    let w : CoreIrWitness := {
      source := "test.fmx",
      functions := [{
        name := "a", isGenericInstance := false, mangledName := "a",
        loweringSteps := [.anfSeq "right-to-left" 2],
        surfaceOpCount := 2, coreOpCount := 2
      }]
    }
    validateCoreIrWitness w = .invalid (.invalidAnfSeq "a" "right-to-left" 2) :=
  validateCoreIrWitness_rejects_invalid_anf_eval_order

example :
    let w : CoreIrWitness := {
      source := "test.fmx",
      functions := [{
        name := "a", isGenericInstance := false, mangledName := "a",
        loweringSteps := [.anfSeq "left-to-right" 0],
        surfaceOpCount := 2, coreOpCount := 2
      }]
    }
    validateCoreIrWitness w = .invalid (.invalidAnfSeq "a" "left-to-right" 0) :=
  validateCoreIrWitness_rejects_zero_anf_bindings

example : coreIrStepValid (.anfSeq "left-to-right" 1) := by simp [coreIrStepValid]

example : evalMatchDecisionTree 2 false 1 = .matchedBranch 1 := by decide
example : evalTryCatchErrorExit [1, 2] true = { errdeferCleanupOrder := [2, 1], returnedErr := true } := by decide


example (e : TaggedCoreExpr) (env : BranchEnv) :
    evalCoreFlat env (eraseBranchKindTags e) = evalTaggedCore env e :=
  erase_branch_kind_tags_preserves_semantics e env

example (e : SurfBranchExpr) :
    flattenSurfBranch e = eraseBranchKindTags (lowerSurfToTagged e) :=
  flatten_eq_erase_tagged e

example (e : SurfBranchExpr) (env : BranchEnv) :
    evalCoreFlat env (flattenSurfBranch e) = evalSurfBranch env e :=
  flatten_surf_branch_preserves_semantics e env

example (env : BranchEnv) (cond : Bool) (thenBr elseBr : SurfBranchExpr) :
    evalCoreFlat env (flattenSurfBranch (.surfIf cond thenBr elseBr)) =
      evalSurfBranch env (.surfIf cond thenBr elseBr) :=
  flatten_if_preserves_semantics env cond thenBr elseBr

example (env : BranchEnv) (scrutTag : Nat) (arms : SurfMatchArms)
    (payload : Int) (fallback : SurfBranchExpr) :
    evalCoreFlat env (flattenSurfBranch (.surfMatch scrutTag arms payload fallback)) =
      evalSurfBranch env (.surfMatch scrutTag arms payload fallback) :=
  flatten_match_preserves_semantics env scrutTag arms payload fallback

example (env : BranchEnv) (isErr : Bool) (okVal errPayload : Int)
    (errBindVar : Nat) (handler : SurfBranchExpr) :
    evalCoreFlat env (flattenSurfBranch (.surfCatch isErr okVal errPayload errBindVar handler)) =
      evalSurfBranch env (.surfCatch isErr okVal errPayload errBindVar handler) :=
  flatten_catch_preserves_semantics env isErr okVal errPayload errBindVar handler

end SpecCheck.CoreIrLowering

/-! ## `FermixFormal.C23Refinement` -/

namespace SpecCheck.C23Refinement

open FermixFormal.C23Refinement

example (a b : BitVec 64) :
    evalC23Arith true .add a b = .ok (evalCoreBv64 .add a b) ∧
    evalC23Arith true .add a b ≠ .ub :=
  wrapv_add_refines_core_bv64 a b

example (a b : BitVec 64) :
    evalC23Arith true .sub a b = .ok (evalCoreBv64 .sub a b) ∧
    evalC23Arith true .sub a b ≠ .ub :=
  wrapv_sub_refines_core_bv64 a b

example (a b : BitVec 64) :
    evalC23Arith true .mul a b = .ok (evalCoreBv64 .mul a b) ∧
    evalC23Arith true .mul a b ≠ .ub :=
  wrapv_mul_refines_core_bv64 a b

example (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat)
    (width ptrAddr : Nat)
    (alignedRequired boundsGuarded nonOverlapping : Bool)
    (hWidth : isValidFixedWidth width = true)
    (hUnalignedOk : alignedRequired = false)
    (hBounds : boundsGuarded = true)
    (hNonOverlap : nonOverlapping = true) :
    evalC23MemcpyFixed src srcOff dst dstOff width ptrAddr
      alignedRequired boundsGuarded nonOverlapping ≠ .ub :=
  memcpy_fixed_alignment_free_ub_free src srcOff dst dstOff width ptrAddr
    alignedRequired boundsGuarded nonOverlapping hWidth hUnalignedOk hBounds hNonOverlap

example (frame : StackFrameSpec) (initialized : Bool) (val : BitVec 64)
    (hSlot : frame.slot ≠ "") (hSize : frame.sizeBytes > 0)
    (hAlign : isValidFixedWidth frame.alignBytes = true)
    (hInit : frame.initBeforeRead = true) (hNoEscape : frame.escapesFrame = false)
    (hReadInit : initialized = true) :
    evalC23StackRead frame initialized val = .ok val ∧
    evalC23StackRead frame initialized val ≠ .ub :=
  stack_frame_lifetime_ub_free frame initialized val hSlot hSize hAlign hInit hNoEscape hReadInit

example (fn : C23Function) (h : validateC23Function fn = .ok) :
    c23FunctionValid fn :=
  validateC23Function_sound fn h

example (w : C23Witness) (h : validateC23Witness w = .ok) :
    "-std=c23" ∈ w.compilerFlags ∧
    "-fwrapv" ∈ w.compilerFlags ∧
    w.functions ≠ [] ∧
    ∀ fn ∈ w.functions, c23FunctionValid fn :=
  validateC23Witness_sound w h

example : isValidFixedWidth 8 = true ∧ isValidFixedWidth 3 = false := by decide
example : evalC23Arith true .add (BitVec.ofInt 64 i64Max) (BitVec.ofInt 64 1) =
    .ok (BitVec.ofInt 64 i64Min) := by decide

end SpecCheck.C23Refinement

/-! ## `FermixFormal.FlattenAudit` -/

namespace SpecCheck.FlattenAudit

open FermixFormal.FlattenAudit

example (a b : EscapeState) :
    EscapeState.join a b = EscapeState.join b a :=
  EscapeState.join_comm a b

example (a b c : EscapeState) :
    EscapeState.join (EscapeState.join a b) c = EscapeState.join a (EscapeState.join b c) :=
  EscapeState.join_assoc a b c

example (a : EscapeState) :
    EscapeState.join a a = a :=
  EscapeState.join_idem a

example (a : EscapeState) :
    EscapeState.join .noEscape a = a :=
  EscapeState.join_bot_left a

example {a₁ a₂ b₁ b₂ : EscapeState}
    (ha : EscapeState.le a₁ a₂) (hb : EscapeState.le b₁ b₂) :
    EscapeState.le (EscapeState.join a₁ b₁) (EscapeState.join a₂ b₂) :=
  EscapeState.join_mono ha hb

example (fn : FlattenFn) (h : FlattenableFn fn) : SroaEligible fn :=
  no_escape_sroa_eligible fn h

example (fn : FlattenFn) (h : FlattenableFn fn) : Vectorizable fn :=
  disjoint_aliasing_vectorizable fn h

example (fn : FlattenFn) (h : FlattenableFn fn) : DirectCallInlinable fn :=
  direct_calls_inlinable fn h

example (fn : FlattenFn) (h : FlattenableFn fn) : ScevBounded fn :=
  no_top_interval_scev_bounded fn h

example (fn : FlattenFn) (h : FlattenableFn fn) : PureTrapFreeReorderable fn :=
  pure_no_assert_reorderable fn h

example (fn : FlattenFn) (h : validateFlattenFn fn = .ok)
    (hAnn : fn.flattenAnnotated = true) : FlattenableFn fn :=
  validateFlattenFn_sound fn h hAnn

example (w : FlattenWitness) (h : validateFlattenWitness w = .ok) :
    w.functions ≠ [] ∧
    (∃ fn ∈ w.functions, fn.flattenAnnotated = true) ∧
    ∀ fn ∈ w.functions, fn.flattenAnnotated = true → FlattenableFn fn :=
  validateFlattenWitness_sound w h

example : EscapeState.join .noEscape .argEscape = .argEscape ∧
    EscapeState.join .argEscape .globalEscape = .globalEscape := by decide

end SpecCheck.FlattenAudit

/-! ## `FermixFormal.BorrowSlice` -/

namespace SpecCheck.BorrowSlice

open FermixFormal.BorrowSlice

example : ParamMode.inBorrow.canMutate = false := rfl

example : SliceKind.readSlice.canMutate = false := rfl

example :
    let b := lowerParam .inBorrow
    b.cLower = .constRestrictPtr ∧
    b.zeroCopy = true ∧
    b.escape = .noEscape ∧
    b.mode.canMutate = false :=
  in_borrow_zero_copy_no_escape

example (a b : Access) :
    mvsPairCompatible a b = mvsPairCompatible b a :=
  mvsPairCompatible_symm a b

example {args : List Access}
    (hreads : ∀ a ∈ args, a.kind.canMutate = false) :
    mvsCallValid args :=
  in_borrow_shared_read_sound hreads

example (r : RootId) :
    ¬ mvsCallValid [⟨r, .param .inoutBorrow⟩, ⟨r, .param .inBorrow⟩] :=
  inout_in_alias_rejected r

example (v : Int) :
    writeThrough (.param .inBorrow) v = .error .mutatingReadOnlyBorrow :=
  in_borrow_mutation_rejected v

example (r : RootId) :
    ¬ mvsCallValid [⟨r, .slice .mutSlice⟩, ⟨r, .slice .readSlice⟩] ∧
    ¬ mvsCallValid [⟨r, .slice .mutSlice⟩, ⟨r, .slice .mutSlice⟩] :=
  mut_slice_overlap_rejected r

example (view : SliceView) (callerScope : ScopeDepth)
    (hlt : callerScope < view.scope) :
    checkSliceReturn view callerScope = .error .escapingView ∧
    sliceEscapeValid view callerScope .noEscape = false ∧
    sliceEscapeValid view view.scope .escapesScope = false :=
  slice_escape_rejected view callerScope hlt

example (view : SliceView) (idx : Int)
    (hge : 0 ≤ idx) (hlt : idx < (view.len : Int)) :
    ∃ addr, view.indexAddr idx = .ok addr ∧
      addr = view.ptr + idx.toNat ∧
      idx.toNat < view.len :=
  slice_inbounds_safe view idx hge hlt

example : mvsPairCompatible ⟨0, .param .inBorrow⟩ ⟨0, .slice .readSlice⟩ = true ∧
    mvsPairCompatible ⟨0, .param .inoutBorrow⟩ ⟨0, .param .inBorrow⟩ = false := by decide


example : flattenByValMaxBytes = 64 := rfl

example (args : List Access) (h : checkPairwiseMvs args = none) :
    mvsCallValid args :=
  checkPairwiseMvs_none_implies_mvsCallValid args h

example (fn : BorrowSliceFn) (h : validateBorrowSliceFn fn = .ok) :
    borrowSliceFnValid fn :=
  validateBorrowSliceFn_sound fn h

example (w : BorrowSliceWitness) (h : validateBorrowSliceWitness w = .ok) :
    w.functions ≠ [] ∧ ∀ fn ∈ w.functions, borrowSliceFnValid fn :=
  validateBorrowSliceWitness_sound w h

end SpecCheck.BorrowSlice

namespace SpecCheck.DynamicSubSlice
open FermixFormal.BorrowSlice
open FermixFormal.FlattenAudit

example (lo hi len : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ len) :
    (hi - lo) + lo = hi ∧ hi - lo ≤ len :=
  subslice_bounds_no_underflow lo hi len hlo hhi

example (lo hi len i : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ len) (hi_lt : i < hi - lo) :
    lo + i < hi ∧ lo + i < len :=
  subslice_offset_in_bounds lo hi len i hlo hhi hi_lt

example (lo hi len : Nat) (heq : lo = hi) (hhi : hi ≤ len) :
    hi - lo = 0 :=
  subslice_empty_one_past_end_safe lo hi len heq hhi

example (fn : FlattenFn) (subSymName : String) (lo hi len : Nat)
    (hFlat : FlattenableFn fn) (hlo : lo ≤ hi) (hhi : hi ≤ len) :
    (hi - lo) + lo = hi ∧
    hi - lo ≤ len ∧
    FlattenableFn (subsliceFlattenFn fn subSymName) ∧
    SroaEligible (subsliceFlattenFn fn subSymName) ∧
    Vectorizable (subsliceFlattenFn fn subSymName) ∧
    DirectCallInlinable (subsliceFlattenFn fn subSymName) ∧
    ScevBounded (subsliceFlattenFn fn subSymName) ∧
    PureTrapFreeReorderable (subsliceFlattenFn fn subSymName) :=
  subslice_preserves_flatten_safety fn subSymName lo hi len hFlat hlo hhi

end SpecCheck.DynamicSubSlice

namespace SpecCheck.SourceCrossCheck
open FermixFormal.SourceCrossCheck

example (fmxFns : List FmxFnSig) (witFns : List WitnessFnSpec)
    (h : checkFlattenBijection fmxFns witFns = .ok) :
    (∀ f ∈ fmxFns, ∃ w ∈ witFns, w.name = f.name ∧
      (∀ modes, w.paramModes = some modes → f.paramModes = modes)) ∧
    (∀ w ∈ witFns, ∃ f ∈ fmxFns, f.name = w.name) :=
  flatten_set_bijection_sound fmxFns witFns h

example (fnName : String) (allowedCallees : List String) (body : List Tok)
    (h : auditCBody fnName allowedCallees body = .ok) :
    CBodyTrapFreeAndClean allowedCallees body :=
  c_body_trap_free_sound fnName allowedCallees body h

example (fmxFn : FmxFnSig) (cFn : CFnDef) (wFn : WitnessFnSpec)
    (h : checkSkeletonAlignment fmxFn cFn wFn = .ok) :
    SkeletonAligned fmxFn cFn wFn :=
  checkSkeletonAlignment_sound fmxFn cFn wFn h

example (fmxSrc cSrc : String) (w : CrossCheckWitness)
    (h : crossCheckSourceAndC fmxSrc cSrc w = .ok) :
    let fmxToks := lexSource fmxSrc
    let cToks := lexSource cSrc
    let fmxAll := extractFmxFns fmxToks
    let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
    let witFlat := witnessFlattenFns w
    let cFns := extractCFns cToks
    let allowed := computeAllowedCallees w fmxAll cFns
    witFlat ≠ [] ∧
    (∀ f ∈ fmxFlat, ∃ wf ∈ witFlat, wf.name = f.name ∧
      (∀ modes, wf.paramModes = some modes → f.paramModes = modes)) ∧
    (∀ wf ∈ witFlat, ∃ f ∈ fmxFlat, f.name = wf.name) ∧
    auditCDefines (witFlat.map (fun f => f.name)) cToks = .ok ∧
    (∀ wf ∈ witFlat,
      ∃ fmxFn ∈ fmxFlat, ∃ cFn ∈ cFns,
        fmxFn.name = wf.name ∧
        cFnMatchesName wf.name cFn.name = true ∧
        CBodyTrapFreeAndClean allowed cFn.body ∧
        SkeletonAligned fmxFn cFn wf) :=
  source_cross_check_sound fmxSrc cSrc w h

example (m : PreambleAbiManifest) (auditedNames : List String)
    (h : validatePreambleManifest auditedNames m = .ok) :
    PreambleManifestValid auditedNames m :=
  validatePreambleManifest_sound auditedNames m h

example (m : PreambleAbiManifest) (auditedNames : List String) (cToks : List Tok)
    (h : auditCDefinesWithManifest m auditedNames cToks = .ok) :
    PreambleManifestValid auditedNames m ∧
    ∀ d ∈ extractCDefines cToks, CDefineHygieneWithManifest m auditedNames d :=
  auditCDefinesWithManifest_sound m auditedNames cToks h

example (m : PreambleAbiManifest) (fmxSrc cSrc : String) (w : CrossCheckWitness)
    (h : crossCheckSourceAndCWithManifest m fmxSrc cSrc w = .ok) :
    let fmxToks := lexSource fmxSrc
    let cToks := lexSource cSrc
    let fmxAll := extractFmxFns fmxToks
    let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
    let witFlat := witnessFlattenFns w
    let cFns := extractCFns cToks
    let allowed := computeAllowedCallees w fmxAll cFns
    witFlat ≠ [] ∧
    PreambleManifestValid (witFlat.map (fun f => f.name)) m ∧
    (∀ d ∈ extractCDefines cToks, CDefineHygieneWithManifest m (witFlat.map (fun f => f.name)) d) ∧
    (∀ wf ∈ witFlat,
      ∃ fmxFn ∈ fmxFlat, ∃ cFn ∈ cFns,
        fmxFn.name = wf.name ∧
        cFnMatchesName wf.name cFn.name = true ∧
        CBodyTrapFreeAndClean allowed cFn.body ∧
        SkeletonAligned fmxFn cFn wf ∧
        FmxUnsignedSubGuarded wf.name fmxFn.body) :=
  crossCheckSourceAndCWithManifest_sound m fmxSrc cSrc w h

end SpecCheck.SourceCrossCheck

namespace SpecCheck.UnsignedSubAudit26
open FermixFormal.Interval
open FermixFormal.FlattenAudit
open FermixFormal.ResilientABI
open FermixFormal.SourceCrossCheck

example (x : U64) (k : Nat) (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k :=
  u64_sub_no_underflow x k hk

example (iv : UIntInterval) (x : U64) (k : Nat) (hx : iv.contains x) :
    (iv.subConstUnsigned k).contains (x - BitVec.ofNat 64 k) :=
  unsigned_sub_const_sound iv x k hx

example (lo hi k : Nat) (hge : k ≤ lo) (hle : lo ≤ hi) (hmax : hi ≤ U64_MAX) :
    (UIntInterval.range lo hi).subConstUnsigned k = UIntInterval.range (lo - k) (hi - k) :=
  unsigned_sub_const_shifted_of_ge lo hi k hge hle hmax

example (lo hi k : Nat) (hlt : lo < k) :
    (UIntInterval.range lo hi).subConstUnsigned k = UIntInterval.top :=
  unsigned_sub_const_top_of_lt lo hi k hlt

example (fn : FlattenFn) (lo hi k : Nat) (hlt : lo < k) :
    (UIntInterval.range lo hi).subConstUnsigned k = UIntInterval.top ∧
    (recordUnsignedSubInterval fn (UIntInterval.range lo hi) k).topIntervalCount > 0 ∧
    ¬ ScevBounded (recordUnsignedSubInterval fn (UIntInterval.range lo hi) k) ∧
    ¬ FlattenableFn (recordUnsignedSubInterval fn (UIntInterval.range lo hi) k) :=
  unsigned_sub_unguarded_forces_top_forbids_bce fn lo hi k hlt

example (hdr : VwtHeader) (hNonZero : hdr.reserved0 ≠ 0 ∨ hdr.reserved1 ≠ 0) :
    vwtPhase0Hardened hdr = false :=
  vwt_phase0_nonzero_reserved_rejected hdr (Or.inr (Or.inr hNonZero))

example (fmxSrc cSrc : String) (w : CrossCheckWitness)
    (h : crossCheckSourceAndC fmxSrc cSrc w = .ok) :
    let fmxToks := lexSource fmxSrc
    let cToks := lexSource cSrc
    let fmxAll := extractFmxFns fmxToks
    let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
    let witFlat := witnessFlattenFns w
    let cFns := extractCFns cToks
    let allowed := computeAllowedCallees w fmxAll cFns
    ∀ wf ∈ witFlat,
      ∃ fmxFn ∈ fmxFlat, ∃ cFn ∈ cFns,
        fmxFn.name = wf.name ∧
        cFnMatchesName wf.name cFn.name = true ∧
        CBodyTrapFreeAndClean allowed cFn.body ∧
        SkeletonAligned fmxFn cFn wf ∧
        FmxUnsignedSubGuarded wf.name fmxFn.body :=
  source_cross_check_unsigned_sub_sound fmxSrc cSrc w h

end SpecCheck.UnsignedSubAudit26

namespace SpecCheck.PwtMonotonicPrefix
open FermixFormal.PwtMonotonicPrefix

example : PWT_MAGIC = 0x464D5831 := rfl
example : PWT_ABI_MAJOR = 1 := rfl
example : PWT_HEADER_BYTES = 64 := rfl
example : PWT_DROP_FN_OFFSET = 64 := rfl

example (i n ptrSize : Nat) (hPtr : 0 < ptrSize) :
    pwtSlotEndOffset i ptrSize ≤ pwtTableBytes n ptrSize ↔ i < n :=
  pwt_slot_in_bounds_iff i n ptrSize hPtr

example {ptrSize : Nat} {v : PwtTable} (hv : PwtTableValid ptrSize v) :
    PrefixSub ptrSize v v :=
  prefixSub_refl hv

example {ptrSize : Nat} {v1 v2 v3 : PwtTable}
    (h12 : PrefixSub ptrSize v1 v2) (h23 : PrefixSub ptrSize v2 v3) :
    PrefixSub ptrSize v1 v3 :=
  prefixSub_trans h12 h23

example {ptrSize : Nat} {v1 v2 : PwtTable}
    (hSub : PrefixSub ptrSize v1 v2) {i sig : Nat} (hi : i < v1.header.slot_count)
    (hsig : v1.slots[i]? = some (some sig)) :
    v2.slots[i]? = some (some sig) ∧
    v1.header.header.struct_bytes ≤ v2.header.header.struct_bytes :=
  prefixSub_preserves_slot hSub hi hsig

example {ptrSize : Nat} (hPtr : 0 < ptrSize)
    {vCaller vProv : PwtTable} (hCompat : PrefixCompatible ptrSize vCaller vProv)
    {i sig : Nat} (hCallerSlot : vCaller.slots[i]? = some (some sig)) :
    pwtDispatch ptrSize vCaller vProv i = some (pwtHotDispatch vProv i sig) ∧
    (i < vProv.header.slot_count →
      (vProv.slots[i]? = some (some sig) ∧
       pwtHotDispatch vProv i sig = .providerSlot i sig ∧
       pwtSlotEndOffset i ptrSize ≤ vProv.header.header.struct_bytes) ∨
      (vProv.slots[i]? = some none ∧
       pwtHotDispatch vProv i sig = .defaultFallback i sig)) ∧
    (vProv.header.slot_count ≤ i →
      pwtHotDispatch vProv i sig = .defaultFallback i sig) :=
  pwt_dispatch_sound hPtr hCompat hCallerSlot

example {ptrSize : Nat} (hPtr : 0 < ptrSize) {v1_0 v1_1 : PwtTable}
    (hSub : PrefixSub ptrSize v1_0 v1_1) :
    pwtColdValidate ptrSize
      v1_0.header.interface_hash0
      v1_0.header.interface_hash1
      v1_0.header.interface_hash2
      v1_0.header.interface_hash3
      v1_1.header = true ∧
    (∀ i, i < v1_0.header.slot_count →
      pwtSlotEndOffset i ptrSize ≤ v1_1.header.header.struct_bytes) ∧
    (∀ i sig, i < v1_0.header.slot_count →
      v1_0.slots[i]? = some (some sig) →
      pwtDispatch ptrSize v1_0 v1_1 i = some (.providerSlot i sig)) :=
  pwt_v1_0_consumer_accepts_v1_1_provider hPtr hSub

end SpecCheck.PwtMonotonicPrefix

namespace SpecCheck.ResilientGenericStride
open FermixFormal.ResilientGenericStride

example (size align : Nat) :
    alignedStride size align = ((size + align - 1) / align) * align := rfl

example (size align : Nat) (hAlign : 0 < align) :
    align ∣ alignedStride size align ∧
    size ≤ alignedStride size align ∧
    alignedStride size align < size + align ∧
    (∀ i : Nat, align ∣ elemOffset i size align) :=
  alignedStride_spec size align hAlign

example (i j size align : Nat) (hSize : 0 < size) (hAlign : 0 < align) (hne : i ≠ j) :
    slotIntervalsDisjoint i j size align :=
  elem_slots_disjoint i j size align hSize hAlign hne

example (i j size align b : Nat) (hSize : 0 < size) (hAlign : 0 < align) (hne : i ≠ j) :
    ¬ (elemOffset i size align ≤ b ∧ b < elemOffset i size align + size ∧
       elemOffset j size align ≤ b ∧ b < elemOffset j size align + size) :=
  elem_slots_no_shared_byte i j size align b hSize hAlign hne

example (i len cap size align : Nat)
    (hAlign : 0 < align) (hi : i < len) (hlen : len ≤ cap) :
    elemOffset i size align + size ≤ cap * alignedStride size align :=
  capacity_bounded_index_safe i len cap size align hAlign hi hlen

example (ptrSize1 ptrSize2 : Nat) (v1 v2 : VwtLayout) :
    genericBufHandleBytes ptrSize1 v1 = 24 ∧
    genericBufHandleBytes ptrSize1 v1 = genericBufHandleBytes ptrSize2 v2 :=
  generic_buf_handle_layout_invariant ptrSize1 ptrSize2 v1 v2

example :
    resilientTV1_0.stride = 12 ∧
    resilientTV1_1.stride = 24 ∧
    resilientTV1_0.stride % resilientTV1_0.align = 0 ∧
    resilientTV1_1.stride % resilientTV1_1.align = 0 ∧
    genericBufHandleBytes 8 resilientTV1_0 = 24 ∧
    genericBufHandleBytes 8 resilientTV1_1 = 24 ∧
    elemOffset 0 12 4 = 0 ∧
    elemOffset 1 12 4 = 12 ∧
    elemOffset 3 12 4 + 12 ≤ 4 * resilientTV1_0.stride ∧
    elemOffset 0 20 8 = 0 ∧
    elemOffset 1 20 8 = 24 ∧
    elemOffset 3 20 8 + 20 ≤ 4 * resilientTV1_1.stride :=
  resilient_t_v1_0_to_v1_1_witness

end SpecCheck.ResilientGenericStride

namespace SpecCheck.BackendTV
open FermixFormal.BackendTV

example (env : VEnv) (d a b : VReg) (c1 c2 : Word)
    (ha : env a = c1) (hb : env b = c2) :
    stepRtl env (.add d a b) = stepRtl env (.const d (c1 + c2)) :=
  rtl_const_fold_add env d a b c1 c2 ha hb

example (env : VEnv) (d s : VReg) (c : Word) (hs : env s = c) :
    stepRtl env (.neg d s) = stepRtl env (.const d (-c)) :=
  rtl_const_fold_neg env d s c hs

example (env : VEnv) (d a b : VReg) (hb : env b = 0#64) :
    stepRtl env (.sub d a b) = stepRtl env (.mov d a) :=
  rtl_alg_sub_zero env d a b hb

example (env : VEnv) (d : VReg) :
    stepRtl env (.mov d d) = stepRtl env .nop :=
  rtl_self_mov_elim env d

example (env : VEnv) (d s : VReg) (c : Word) (hs : env s = c) :
    stepRtl env (.mov d s) = stepRtl env (.const d c) :=
  rtl_const_prop_mov env d s c hs

example (env : VEnv) (live : VReg → Prop) (instr : RtlInstr)
    (h_dead : ∀ d, rtlDef instr = some d → ¬live d) :
    ∀ v, live v → stepRtl env instr v = stepRtl env .nop v :=
  rtl_dce_pure_def env live instr h_dead

example (env : VEnv) (d a b : VReg) (k : Nat) (hb : env b = 1#64 <<< k) :
    stepRtl env (.mul d a b) = stepRtl env (.shlI d a k) :=
  rtl_strength_reduce_shl env d a b k hb

example (venv : VEnv) (st : MachState) (alloc : VReg → Loc)
    (live : VReg → Prop) (instr : RtlInstr)
    (h_live : ∀ v, rtlVars instr v → live v)
    (h_agree : ∀ v, live v → readLoc st (alloc v) = venv v)
    (h_inj : ∀ u v, live u → live v → alloc u = alloc v → u = v) :
    (∀ v, live v → readLoc (stepLtl st (mapRtlToLtl alloc instr)) (alloc v) = stepRtl venv instr v) ∧
    (stepLtl st (mapRtlToLtl alloc instr)).sp = st.sp ∧
    (stepLtl st (mapRtlToLtl alloc instr)).fp = st.fp :=
  regalloc_injective_sound venv st alloc live instr h_live h_agree h_inj

example (venv : VEnv) (st : MachState) (scr1 scr2 : PReg)
    (alloc : VReg → Loc) (live : VReg → Prop) (instr : RtlInstr)
    (h_scr_ne : scr1 ≠ scr2)
    (h_scr1_fresh : ∀ v, live v → alloc v ≠ .reg scr1)
    (h_scr2_fresh : ∀ v, live v → alloc v ≠ .reg scr2)
    (h_live : ∀ v, rtlVars instr v → live v)
    (h_agree : ∀ v, live v → readLoc st (alloc v) = venv v)
    (h_inj : ∀ u v, live u → live v → alloc u = alloc v → u = v) :
    (∀ v, live v →
      readLoc (evalMach st (lowerRtlInstr scr1 scr2 alloc instr)) (alloc v) =
        stepRtl venv instr v) ∧
    (evalMach st (lowerRtlInstr scr1 scr2 alloc instr)).sp = st.sp ∧
    (evalMach st (lowerRtlInstr scr1 scr2 alloc instr)).fp = st.fp :=
  lower_rtl_to_mach_sound venv st scr1 scr2 alloc live instr
    h_scr_ne h_scr1_fresh h_scr2_fresh h_live h_agree h_inj

example (st : MachState) (r : PReg) (s : Slot) :
    evalMach st [.storeSpill r s, .loadSpill s r] = evalMach st [.storeSpill r s] :=
  mach_spill_reload_elim_sound st r s

example (x : Word) :
    (x * 2#64 = x <<< 1) ∧
    (x * 4#64 = x <<< 2) ∧
    (x * 8#64 = x <<< 3) ∧
    (∀ k : Nat, x * (1#64 <<< k) = x <<< k) :=
  shl_pow2_sound x

example (st : MachState) (body : List MachInstr)
    (calleeSaved : PReg → Prop) (h_safe : LeafBodySafe calleeSaved body) :
    (runLeafNoFp st body).sp = st.sp ∧
    (runLeafNoFp st body).fp = st.fp ∧
    (runLeafNoFp st body).stack = st.stack ∧
    (∀ r, calleeSaved r → (runLeafNoFp st body).regs r = st.regs r) :=
  leaf_omit_fp_sound st body calleeSaved h_safe

example (st : MachState) (frameBytes : Word) (savedFpSlot : Slot)
    (body : List MachInstr) (calleeSaved : PReg → Prop)
    (h_safe : LeafBodySafe calleeSaved body) :
    (runLeafNoFp st body).regs = (runWithFpFrame st frameBytes savedFpSlot body).regs ∧
    (runLeafNoFp st body).sp = (runWithFpFrame st frameBytes savedFpSlot body).sp ∧
    (runLeafNoFp st body).fp = (runWithFpFrame st frameBytes savedFpSlot body).fp ∧
    (∀ s, s ≠ savedFpSlot →
      (runLeafNoFp st body).stack s = (runWithFpFrame st frameBytes savedFpSlot body).stack s) :=
  leaf_omit_fp_refines_framed st frameBytes savedFpSlot body calleeSaved h_safe

end SpecCheck.BackendTV

/-! ## `FermixFormal.FCoreV2` -/

namespace SpecCheck.FCoreV2

open FermixFormal.FCoreV2

example : fmx1Magic = 0x464D5831 := rfl
example : e6002Code = 6002 := rfl

example (d1 d2 : ResilientStructDef) (hmagic : d1.vwtMagic = d2.vwtMagic) :
    exposesInternalOffsets (resilientCallerLayout d1) = false ∧
    resilientCallerLayout d1 = resilientCallerLayout d2 :=
  opaque_vwt_hides_internal_offsets d1 d2 hmagic

example (v1 v2 : ResilientStructDef)
    (hm1 : v1.vwtMagic = fmx1Magic) (hm2 : v2.vwtMagic = fmx1Magic) :
    resilientHandleContract v1 = resilientHandleContract v2 ∧
    (resilientHandleContract v1).layout = .opaqueVwt fmx1Magic :=
  resilient_layout_evolution_preserves_handle v1 v2 hm1 hm2

example (specs : List FieldSpec) (hpos : AllAlignPos specs) :
    let raw := placeFrozenFields 0 specs
    let fields := raw.1
    let size := raw.2
    let align := maxFieldAlign specs
    let stride := alignUp size align
    buildFrozenLayout specs = .concrete size align stride fields ∧
    (0 < align ∧ align ∣ stride ∧ size ≤ stride ∧ stride < size + align) ∧
    (∀ fl ∈ fields, 0 < fl.align ∧ fl.align ∣ fl.offset ∧ fl.offset + fl.size ≤ size) ∧
    (∀ (i j : Nat) (hi : i < fields.length) (hj : j < fields.length),
      i ≠ j → ByteIntervalsDisjoint fields[i].offset fields[i].size fields[j].offset fields[j].size) :=
  frozen_layout_fields_disjoint_and_aligned specs hpos

example (env : ExprEnv) (e : Expr) (v1 v2 : Word)
    (h1 : EvalExprRel env e v1) (h2 : EvalExprRel env e v2) :
    v1 = v2 :=
  fcore_v2_expr_eval_deterministic env e v1 v2 h1 h2

example (proven : Nat → Bool) (env : ExprEnv) (m : ByteMem)
    (st : StoreOp) (ldSame ldOther : LoadOp) (payload : List Byte)
    (hstProof : memProofLegal proven st.proofId st.flags = true)
    (hlen : payload.length = st.width)
    (hldSameProof : memProofLegal proven ldSame.proofId ldSame.flags = true)
    (haddrSame : loadAddr env ldSame = storeAddr env st)
    (hwidthSame : ldSame.width = st.width)
    (hdisj : ByteIntervalsDisjoint (loadAddr env ldOther) ldOther.width
      (storeAddr env st) st.width) :
    ∃ m',
      execStore proven env m st payload = some m' ∧
      execLoad proven env m' ldSame = some payload ∧
      execLoad proven env m' ldOther = execLoad proven env m ldOther :=
  fcore_v2_load_store_sound proven env m st ldSame ldOther payload
    hstProof hlen hldSameProof haddrSame hwidthSame hdisj

example :
    let types : List TypeEntry :=
      [ ⟨.prim, 0, 0, { frozen := true }⟩
      , ⟨.vector, 0, 4, { frozen := true }⟩ ]
    let paramsByVal : List ParamEntry := [⟨1, .letMode, 10⟩]
    let paramsByRef : List ParamEntry := [⟨1, .inMode, 10⟩]
    let exportSig : FnSigEntry :=
      ⟨1, 0, 0, 1, none, {}, { exportC := true, isPub := true }⟩
    checkFnSimdAbi types paramsByVal exportSig = .err e6002Code ∧
    checkResilientFieldSimdAbi types { resilient := true } 1 = .err e6002Code ∧
    checkFnSimdAbi types paramsByRef exportSig = .ok :=
  simd_byval_abi_rejected_e6002

example : envelopeMagicPrefix = "; FMX-ENV-V1 " := rfl
example : envelopeSchemaName = "fcore_v2_hir_cfg" := rfl
example : envelopeIrVer = 2 := rfl
example : fnv1a32Offset = 0x811C9DC5#32 := rfl
example : fnv1a32Prime = 0x01000193#32 := rfl

example (buf : List Byte) (ve : ValidatedWireEnvelope)
    (h : validateWireEnvelope buf = .ok ve) :
    WireEnvelopeValid ve :=
  validateWireEnvelope_sound buf ve h

example (abiHash : BitVec 32) (payload : List Byte)
    (hNoByp : hasPayloadBypassMarker payload = false) :
    validateWireEnvelope (emitWireEnvelope abiHash payload) =
      .ok
        { header :=
            { schema := envelopeSchemaName
            , irVer := envelopeIrVer
            , abiHash := abiHash
            , hirCfgLowered := true
            , payloadLen := payload.length
            , checksum := fnv1a32Bytes payload }
        , payload := payload } :=
  emit_validate_wire_envelope_roundtrip abiHash payload hNoByp

example (mod : FCoreV2Module) (h : checkModuleValid mod = true) :
    ModuleValid mod :=
  checkModuleValid_sound mod h

example (envBuf : List Byte) (mod : FCoreV2Module) (ve : ValidatedWireEnvelope)
    (h : validateEnvelopedModule envBuf mod = .ok ve) :
    validateWireEnvelope envBuf = .ok ve ∧
    WireEnvelopeValid ve ∧
    ModuleValid mod :=
  validateEnvelopedModule_sound envBuf mod ve h

end SpecCheck.FCoreV2

/-! ## `FermixFormal.SimdVec` -/

namespace SpecCheck.SimdVec

open FermixFormal.SimdVec

example (n k : Nat) (hk : 0 < k) :
    (∀ i : Fin n, joinLane n k hk (splitLane n k hk i) = i) ∧
    (∀ idx : ChunkTailIdx n k, splitLane n k hk (joinLane n k hk idx) = idx) ∧
    (n / k) * k + n % k = n :=
  pow2_chunk_plus_tail_partition n k hk

example {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    reassembleFromChunkTail hk
      (chunkTailMapBinary f (lowerToChunkTail hk a) (lowerToChunkTail hk b)) =
    mapBinary f a b :=
  chunk_tail_map_equiv hk f a b

example {w n k : Nat} (hk : 0 < k) (a b : SimdVec w n) :
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· + ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecAdd a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· - ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecSub a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· * ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecMul a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· ^^^ ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecXor a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· &&& ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecAnd a b) ∧
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (· ||| ·) (lowerToChunkTail hk a) (lowerToChunkTail hk b)) = vecOr a b) :=
  chunk_tail_core_ops_equiv hk a b

example :
    (validLaneCountBool 3 = true ∧ 3 / 4 = 0 ∧ 3 % 4 = 3) ∧
    (validLaneCountBool 5 = true ∧ 5 / 4 = 1 ∧ 5 % 4 = 1) ∧
    (validLaneCountBool 9 = true ∧ 9 / 4 = 2 ∧ 9 % 4 = 1 ∧ 9 / 8 = 1 ∧ 9 % 8 = 1) ∧
    (validLaneCountBool 27 = true ∧ 27 / 4 = 6 ∧ 27 % 4 = 3 ∧ 27 / 8 = 3 ∧ 27 % 8 = 3) :=
  non_pow2_partition_counts_witness

example (s : SimdStmt) (hwHasAvx2 : Bool)
    (hcap : requiresAvx2 s = true → hwHasAvx2 = true) :
    execSafe hwHasAvx2 s = true :=
  cpu_has_cap_discharge_sound s hwHasAvx2 hcap

example (thenBr elseBr : SimdStmt) (helse : requiresAvx2 elseBr = false) :
    requiresAvx2 (.ifCpuHasAvx2 thenBr elseBr) = false ∧
    ∀ hwHasAvx2 : Bool, execSafe hwHasAvx2 (.ifCpuHasAvx2 thenBr elseBr) = true :=
  if_cpu_has_avx2_discharges_then_branch thenBr elseBr helse

end SpecCheck.SimdVec

/-! ## `FermixFormal.FCoreV2Lowering` -/

namespace SpecCheck.FCoreV2Lowering

open FermixFormal.FCoreV2
open FermixFormal.SimdVec
open FermixFormal.FCoreV2Lowering

example (proven : Nat → Bool) (ts : TargetState) (e : Expr) :
    evalTargetProg proven ts (lowerExpr e) =
      some { ts with evalStack := evalExpr ts.regs e :: ts.evalStack } :=
  lowerExpr_sound proven ts e

example (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt) :
    evalTargetProg proven (liftState st stk) (lowerV2Stmt s) =
      (execV2Stmt proven st s).map (fun st' => liftState st' stk) :=
  lowerV2Stmt_sound proven st stk s

example (proven : Nat → Bool) (st : V2State) (stk : List Word)
    (stOp : StoreOp) (ldOther : LoadOp) (payload : List Byte)
    (hstProof : memProofLegal proven stOp.proofId stOp.flags = true)
    (hlen : payload.length = stOp.width)
    (hldOtherProof : memProofLegal proven ldOther.proofId ldOther.flags = true)
    (hdisj : ByteIntervalsDisjoint (loadAddr st.env ldOther) ldOther.width
      (storeAddr st.env stOp) stOp.width) :
    ∃ tsAfter tsBefore,
      evalTargetProg proven (liftState st stk)
        (lowerV2Stmt (.seq (.storeBytes stOp payload) (.loadBytes ldOther))) = some tsAfter ∧
      evalTargetProg proven (liftState st stk)
        (lowerV2Stmt (.loadBytes ldOther)) = some tsBefore ∧
      tsAfter.lastBytes = tsBefore.lastBytes :=
  lower_non_aliasing_store_load_preserves proven st stk stOp ldOther payload
    hstProof hlen hldOtherProof hdisj

example {w n k : Nat} (hk : 0 < k)
    (f : BitVec w → BitVec w → BitVec w) (a b init : SimdVec w n) :
    runSimdSteps hk f a b init (chunkTailSchedule n k) = mapBinary f a b ∧
    runSimdSteps hk f a b init (chunkTailSchedule n k) =
      reassembleFromChunkTail hk
        (chunkTailMapBinary f (lowerToChunkTail hk a) (lowerToChunkTail hk b)) :=
  simd_multistep_chunk_tail_equiv hk f a b init

example {w n : Nat} (feat : C23TargetFeatures)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    evalGuardedSimdBinary feat f a b = mapBinary f a b ∧
    evalGuardedSimdBinary feat f a b = evalGuardedSimdBinary scalarOnlyTarget f a b :=
  guarded_vector_size_equiv_scalar feat f a b

example (feat : C23TargetFeatures) :
    tierLegalForTarget feat (selectVectorTier feat) = true :=
  selectVectorTier_legal feat

example {α : Type} (p : CapBranchProg α)
    (callerHasAvx2 hwHasAvx2 : Bool)
    (hconf : capConfined callerHasAvx2 p = true)
    (hhw : callerHasAvx2 = true → hwHasAvx2 = true) (x : α) :
    (evalCapBranch hwHasAvx2 p x).isSome = true :=
  cap_confined_implies_no_trap p callerHasAvx2 hwHasAvx2 hconf hhw x

example {α : Type} (fastFn scalarFn : α → α)
    (hrefine : ∀ x, fastFn x = scalarFn x) :
    let p : CapBranchProg α := .ifCpuHasAvx2 (.avx2FastPath fastFn) (.pureScalar scalarFn)
    capConfined false p = true ∧
    ∀ (hwHasAvx2 : Bool) (x : α), evalCapBranch hwHasAvx2 p x = some (scalarFn x) :=
  cpu_has_branch_confinement_and_equiv fastFn scalarFn hrefine

example {w n : Nat} (f : BitVec w → BitVec w → BitVec w) :
    let fastFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (evalTierSimdBinary .avx256 f p.1 p.2, p.2)
    let scalarFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (mapBinary f p.1 p.2, p.2)
    let prog : CapBranchProg (SimdVec w n × SimdVec w n) :=
      .ifCpuHasAvx2 (.avx2FastPath fastFn) (.pureScalar scalarFn)
    capConfined false prog = true ∧
    ∀ (hwHasAvx2 : Bool) (a b : SimdVec w n),
      evalCapBranch hwHasAvx2 prog (a, b) = some (mapBinary f a b, b) :=
  cpu_has_simd_dispatch_equiv f

example :
    let unguarded : CapBranchProg (BitVec 64) := .avx2FastPath (fun x => x + 1#64)
    let guarded : CapBranchProg (BitVec 64) :=
      .ifCpuHasAvx2 (.avx2FastPath (fun x => x + 1#64)) (.pureScalar (fun x => x + 1#64))
    capConfined false unguarded = false ∧
    evalCapBranch false unguarded 41#64 = none ∧
    capConfined false guarded = true ∧
    evalCapBranch false guarded 41#64 = some 42#64 ∧
    evalCapBranch true guarded 41#64 = some 42#64 :=
  unguarded_avx2_call_violates_confinement_witness

example (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt)
    (e : WireEnvelopeError) (herr : validateEnvelopedModule envBuf mod = .error e) :
    compileEnvelopedV2Stmt envBuf mod s = .error e ∧
    lowerEnvelopedV2Stmt envBuf mod proven st stk s = .error e :=
  lowerEnvelopedV2Stmt_fail_closed envBuf mod proven st stk s e herr

example (envBuf : List Byte) (mod : FCoreV2Module)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt)
    (ve : ValidatedWireEnvelope) (res : Option TargetState)
    (h : lowerEnvelopedV2Stmt envBuf mod proven st stk s = .ok (ve, res)) :
    validateWireEnvelope envBuf = .ok ve ∧
    WireEnvelopeValid ve ∧
    ModuleValid mod ∧
    res = (execV2Stmt proven st s).map (fun st' => liftState st' stk) :=
  lowerEnvelopedV2Stmt_sound envBuf mod proven st stk s ve res h

end SpecCheck.FCoreV2Lowering

/-! ## `FermixFormal.FCoreV2C23Bridge` -/

namespace SpecCheck.FCoreV2C23Bridge

open FermixFormal.FCoreV2
open FermixFormal.SimdVec
open FermixFormal.FCoreV2Lowering
open FermixFormal.C23Refinement
open FermixFormal.FCoreV2C23Bridge

example (env : ExprEnv) (v : Word) : evalExprC23 true env (.const v) = .ok v := rfl
example (width : Nat) (alignedRequired boundsGuarded nonOverlapping oobTraps : Bool) :
    v2MemWidthToC23Ops width alignedRequired boundsGuarded nonOverlapping oobTraps =
      [.boundsAccess boundsGuarded oobTraps,
       .memcpyFixed width alignedRequired boundsGuarded nonOverlapping] := rfl
example (d : ResilientStructDef) (frame : StackFrameSpec) :
    (lowerResilientToC23 d frame).exposesOffsets = exposesInternalOffsets (resilientCallerLayout d) := rfl
example (d : ResilientStructDef) (frame : StackFrameSpec) :
    (lowerResilientToC23 d frame).stackFrame = frame := rfl

example (env : ExprEnv) (e : Expr) :
    evalExprC23 true env e = .ok (evalExpr env e) ∧
    evalExprC23 true env e ≠ .ub :=
  fcore_v2_expr_wrapv_refines_c23 env e

example (proven : Nat → Bool) (ts : TargetState) (e : Expr) :
    ∃ v : Word,
      evalTargetProg proven ts (lowerExpr e) = some { ts with evalStack := v :: ts.evalStack } ∧
      evalExprC23 true ts.regs e = .ok v ∧
      evalExprC23 true ts.regs e ≠ .ub :=
  expr_v2_lowering_c23_wrapv_bridge proven ts e

example (proven : Nat → Bool) (st : V2State) (stk : List Word)
    (stOp : StoreOp) (ldOp : LoadOp) (payload : List Byte)
    (hstProof : memProofLegal proven stOp.proofId stOp.flags = true)
    (hlen : payload.length = stOp.width)
    (hldProof : memProofLegal proven ldOp.proofId ldOp.flags = true)
    (haddr : loadAddr st.env ldOp = storeAddr st.env stOp)
    (hwidth : ldOp.width = stOp.width)
    (hFixed : isValidFixedWidth stOp.width = true)
    (hUnalignedOk : stOp.flags.unalignedOk = true)
    (hBounds : v2MemBoundsGuarded proven stOp.proofId stOp.flags = true)
    (hNonOverlap : stOp.flags.overlapSafe = true)
    (oobTraps : Bool) (hOobTraps : oobTraps = true)
    (src dst : List UInt8) (srcOff dstOff ptrAddr : Nat)
    (frames : List StackFrameSpec) :
    (∃ ts',
      evalTargetProg proven (liftState st stk)
        (lowerV2Stmt (.seq (.storeBytes stOp payload) (.loadBytes ldOp))) = some ts' ∧
      ts'.lastBytes = payload ∧
      ts'.evalStack = stk) ∧
    evalC23MemcpyFixed src srcOff dst dstOff stOp.width ptrAddr
      (!stOp.flags.unalignedOk) (v2MemBoundsGuarded proven stOp.proofId stOp.flags)
      stOp.flags.overlapSafe ≠ .ub ∧
    (∀ op ∈ v2MemFlagsToC23Ops proven stOp.width stOp.proofId stOp.flags oobTraps,
      C23StepSafe frames op) :=
  v2_load_store_c23_ub_free proven st stk stOp ldOp payload
    hstProof hlen hldProof haddr hwidth hFixed hUnalignedOk hBounds hNonOverlap
    oobTraps hOobTraps src dst srcOff dstOff ptrAddr frames

example (v1 v2 : ResilientStructDef) (frame : StackFrameSpec)
    (hm1 : v1.vwtMagic = fmx1Magic) (hm2 : v2.vwtMagic = fmx1Magic)
    (hFrame : c23StackFrameValid frame) (val : Word) :
    (lowerResilientToC23 v1 frame).exposesOffsets = false ∧
    lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame ∧
    (lowerResilientToC23 v1 frame).handleContract.layout = .opaqueVwt fmx1Magic ∧
    c23StackFrameValid (lowerResilientToC23 v1 frame).stackFrame ∧
    evalC23StackRead (lowerResilientToC23 v1 frame).stackFrame true val = .ok val ∧
    evalC23StackRead (lowerResilientToC23 v1 frame).stackFrame true val ≠ .ub :=
  resilient_v2_c23_abi_safe v1 v2 frame hm1 hm2 hFrame val

example {w n : Nat} (feat : C23TargetFeatures)
    (f : BitVec w → BitVec w → BitVec w) (a b init : SimdVec w n)
    (hwHasAvx2 : Bool) (op : CoreArithOp) (x y : Word)
    (src dst : List UInt8) (srcOff dstOff width ptrAddr : Nat)
    (alignedRequired boundsGuarded nonOverlapping : Bool)
    (hWidth : isValidFixedWidth width = true)
    (hUnalignedOk : alignedRequired = false)
    (hBounds : boundsGuarded = true)
    (hNonOverlap : nonOverlapping = true) :
    let tier := selectVectorTier feat
    let k := tierChunkWidth tier
    let hk := tierChunkWidth_pos tier
    let fastFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (evalTierSimdBinary .avx256 f p.1 p.2, p.2)
    let scalarFn : SimdVec w n × SimdVec w n → SimdVec w n × SimdVec w n :=
      fun p => (mapBinary f p.1 p.2, p.2)
    let prog : CapBranchProg (SimdVec w n × SimdVec w n) :=
      .ifCpuHasAvx2 (.avx2FastPath fastFn) (.pureScalar scalarFn)
    tierLegalForTarget feat tier = true ∧
    runSimdSteps hk f a b init (chunkTailSchedule n k) = mapBinary f a b ∧
    evalGuardedSimdBinary feat f a b = mapBinary f a b ∧
    capConfined false prog = true ∧
    evalCapBranch hwHasAvx2 prog (a, b) = some (mapBinary f a b, b) ∧
    evalC23Arith true op x y = .ok (evalCoreBv64 op x y) ∧
    evalC23Arith true op x y ≠ .ub ∧
    evalC23MemcpyFixed src srcOff dst dstOff width ptrAddr
      alignedRequired boundsGuarded nonOverlapping ≠ .ub :=
  simd_v2_c23_refines_ub_free feat f a b init hwHasAvx2 op x y src dst srcOff dstOff width ptrAddr
    alignedRequired boundsGuarded nonOverlapping hWidth hUnalignedOk hBounds hNonOverlap

example (mod : FCoreV2Module) (hMod : ModuleValid mod)
    (proven : Nat → Bool) (st : V2State) (stk : List Word) (s : V2Stmt) (e : Expr)
    (v1 v2 : ResilientStructDef) (frame : StackFrameSpec)
    (hm1 : v1.vwtMagic = fmx1Magic) (hm2 : v2.vwtMagic = fmx1Magic)
    (hFrame : c23StackFrameValid frame)
    {w n : Nat} (feat : C23TargetFeatures) (f : BitVec w → BitVec w → BitVec w)
    (a b init : SimdVec w n) (hwHasAvx2 : Bool)
    (wit : C23Witness) (hWit : validateC23Witness wit = .ok) :
    ModuleValid mod ∧
    evalTargetProg proven (liftState st stk) (lowerV2Stmt s) =
      (execV2Stmt proven st s).map (fun st' => liftState st' stk) ∧
    (evalExprC23 true st.env e = .ok (evalExpr st.env e) ∧ evalExprC23 true st.env e ≠ .ub) ∧
    ((lowerResilientToC23 v1 frame).exposesOffsets = false ∧
      lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame ∧
      c23StackFrameValid (lowerResilientToC23 v1 frame).stackFrame) ∧
    (tierLegalForTarget feat (selectVectorTier feat) = true ∧
      evalGuardedSimdBinary feat f a b = mapBinary f a b ∧
      runSimdSteps (tierChunkWidth_pos (selectVectorTier feat)) f a b init
        (chunkTailSchedule n (tierChunkWidth (selectVectorTier feat))) = mapBinary f a b ∧
      evalCapBranch hwHasAvx2
        (.ifCpuHasAvx2
          (.avx2FastPath (fun p : SimdVec w n × SimdVec w n =>
            (evalTierSimdBinary .avx256 f p.1 p.2, p.2)))
          (.pureScalar (fun p : SimdVec w n × SimdVec w n =>
            (mapBinary f p.1 p.2, p.2)))) (a, b) = some (mapBinary f a b, b)) ∧
    ("-std=c23" ∈ wit.compilerFlags ∧
      "-fwrapv" ∈ wit.compilerFlags ∧
      ∀ fn ∈ wit.functions, c23FunctionValid fn) :=
  fcore_v2_to_c23_e2e_sound mod hMod proven st stk s e v1 v2 frame hm1 hm2 hFrame feat f a b init hwHasAvx2 wit hWit

example :
    let e : Expr := .binop .add (.const 0x7FFFFFFFFFFFFFFF#64) (.const 1#64)
    let env : ExprEnv := fun _ => 0#64
    evalExprC23 false env e = .ub ∧
    evalExprC23 true env e = .ok (evalExpr env e) ∧
    evalExpr env e = 0x8000000000000000#64 :=
  unguarded_signed_overflow_without_wrapv_ub_witness

example :
    let v1 : ResilientStructDef := { vwtMagic := fmx1Magic, privateFields := [⟨0, 4, 4⟩] }
    let v2 : ResilientStructDef := { vwtMagic := fmx1Magic, privateFields := [⟨0, 8, 8⟩, ⟨1, 4, 4⟩] }
    let frame : StackFrameSpec := {
      slot := "resilient_vwt_handle"
      sizeBytes := 16
      alignBytes := 8
      initBeforeRead := true
      escapesFrame := false
    }
    let badLay1 := buildFrozenLayout v1.privateFields
    let badLay2 := buildFrozenLayout v2.privateFields
    exposesInternalOffsets badLay1 = true ∧
    badLay1 ≠ badLay2 ∧
    (lowerResilientToC23 v1 frame).exposesOffsets = false ∧
    lowerResilientToC23 v1 frame = lowerResilientToC23 v2 frame :=
  exposing_resilient_offsets_breaks_abi_witness

example (rawUnaligned signedOverflow : Nat) :
    let src : List UInt8 := [1, 2, 3, 4]
    let dst : List UInt8 := [0, 0, 0, 0]
    let badWit : C23Witness := {
      source := "v2_simd.fmx",
      compilerFlags := ["-std=c23"],
      functions := [{
        name := "v2_add", wrapvEnabled := true,
        stackFrames := [],
        ops := [.arithWrapv "add_i64" "(a + b)" true],
        rawUnalignedDerefCount := rawUnaligned, signedOverflowUbCount := signedOverflow,
        uninitReadCount := 0, danglingEscapeCount := 0
      }]
    }
    evalC23MemcpyFixed src 0 dst 0 4 3 true true true = .ub ∧
    evalC23MemcpyFixed src 0 dst 0 4 3 false true true = .ok [1, 2, 3, 4] ∧
    validateC23Witness badWit = .invalid .missingWrapvFlag :=
  unaligned_raw_deref_c23_ub_witness rawUnaligned signedOverflow

example :
    let unsafeFlags : MemFlags := {
      checked := false, elidedExact := false, volatile := false,
      unalignedOk := true, overlapSafe := false
    }
    let ops := v2MemFlagsToC23Ops (fun _ => false) 8 none unsafeFlags true
    (¬ ∀ op ∈ ops, C23StepSafe [] op) ∧
    evalC23MemcpyFixed [1, 2, 3, 4, 5, 6, 7, 8] 0 [0, 0, 0, 0, 0, 0, 0, 0] 0
      8 0 (!unsafeFlags.unalignedOk)
      (v2MemBoundsGuarded (fun _ => false) none unsafeFlags)
      unsafeFlags.overlapSafe = .ub :=
  non_safe_mem_flags_rejected_witness

end SpecCheck.FCoreV2C23Bridge

/-! ## `FermixFormal.FCoreV2PureExprAnf` -/

namespace SpecCheck.FCoreV2PureExprAnf

open FermixFormal.FCoreV2
open FermixFormal.C23Refinement
open FermixFormal.FCoreV2PureExprAnf

example (env : ExprEnv) (e : PureExpr) (v1 v2 : Word)
    (h1 : EvalPureExprRel env e v1) (h2 : EvalPureExprRel env e v2) :
    v1 = v2 :=
  fcore_v2_pure_expr_eval_deterministic env e v1 v2 h1 h2

example (env : ExprEnv) (e : Expr) :
    evalPureExpr env (embedExpr e) = evalExpr env e :=
  evalPureExpr_embedExpr env e

example :
    isFc2PureScalarOp .binDiv = false ∧
    isFc2PureScalarOp .binMod = false ∧
    isFc2PureScalarOp .binShl = false ∧
    isFc2PureScalarOp .binShr = false ∧
    isFc2PureScalarOp .binAndAnd = false ∧
    isFc2PureScalarOp .binOrOr = false ∧
    isFc2PureScalarOp .call = false ∧
    isFc2PureScalarOp .load = false ∧
    isFc2PureScalarOp .store = false :=
  pure_scalar_classifier_excludes_effectful_ops

example (env : ExprEnv) (e : PureExpr) :
    evalPureExprC23 true env e = .ok (evalPureExpr env e) ∧
    evalPureExprC23 true env e ≠ .ub :=
  pure_expr_wrapv_refines_c23 env e

example :
    let env : ExprEnv := fun _ => 0#64
    let i64Min : Word := 0x8000000000000000#64
    let i64Max : Word := 0x7FFFFFFFFFFFFFFF#64
    evalPureExprC23 true env (.binop .slt (.constInt i64Min) (.constInt 0#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .sgt (.constInt i64Max) (.constInt i64Min)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .sle (.constInt i64Min) (.constInt i64Min)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .sge (.constInt 0#64) (.constInt i64Max)) = .ok 0#64 ∧
    evalPureExprC23 true env (.binop .eq (.constInt 7#64) (.constInt 7#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.binop .ne (.constInt 7#64) (.constInt 8#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.unop .logNot (.constInt 0#64)) = .ok 1#64 ∧
    evalPureExprC23 true env (.unop .logNot (.constInt 42#64)) = .ok 0#64 ∧
    evalPureExprC23 false env (.unop .neg (.constInt i64Min)) = .ub ∧
    evalPureExprC23 true env (.unop .neg (.constInt i64Min)) = .ok i64Min :=
  pure_cmp_lognot_c23_ub_free_witness

example (callee : CalleeModel) (st : AnfState) (se : SrcExpr) (next : Nat)
    (hfresh : SrcVarsBelow next se) :
    match evalSrcL2R callee st se, evalAnf callee st (lowerToAnf next se) with
    | .ok st1 v1, .ok st2 v2 =>
      v2 = v1 ∧ st2.mem = st1.mem ∧ st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x)
    | .trap st1, .trap st2 =>
      st2.mem = st1.mem ∧ st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x)
    | _, _ => False :=
  anf_lowering_preserves_l2r_and_mem callee st se next hfresh

example :
    let callee : CalleeModel := fun _ _ m => (0#64, m)
    let st0 : AnfState := { env := fun _ => 0#64, mem := fun _ => 1#64, trace := [] }
    let lhs : SrcExpr := .store (.pure (.constInt 0#64)) (.pure (.constInt 10#64))
    let rhs : SrcExpr := .load (.pure (.constInt 0#64))
    let expr : SrcExpr := .binop .add lhs rhs
    let l2r := evalSrcL2R callee st0 expr
    let r2l := evalBinopR2L callee st0 .add lhs rhs
    let anf := evalAnf callee st0 (lowerToAnf 0 expr)
    (∃ s1 s2 s3,
      l2r = .ok s1 20#64 ∧
      s1.trace = [.store 0 10#64, .load 0 10#64] ∧
      r2l = .ok s2 11#64 ∧
      s2.trace = [.load 0 1#64, .store 0 10#64] ∧
      anf = .ok s3 20#64 ∧
      s3.trace = s1.trace ∧
      s3.mem 0 = s1.mem 0) :=
  unordered_c_binop_violates_determinism_witness

end SpecCheck.FCoreV2PureExprAnf

/-! ## `FermixFormal.FCoreV2ControlExprAndCast` -/

namespace SpecCheck.FCoreV2ControlExprAndCast

open FermixFormal.FCoreV2
open FermixFormal.FCoreV2PureExprAnf
open FermixFormal.SourceCrossCheck
open FermixFormal.FCoreV2ControlExprAndCast

example (src dst : IntCastTy) (v : Word) :
    evalIntCastC23 true src dst v = .ok (evalIntCast dst (evalIntCast src v)) ∧
    evalIntCastC23 true src dst v ≠ .ub :=
  int_cast_explicit_refines_c23 src dst v

example (nextVar : Nat) (st : CtrlState) (e : CtrlExpr) (hb : CtrlVarsBelow nextVar e) :
    let (entry, cfg) := lowerCtrlToCfg nextVar e
    ∃ f,
      match evalCtrl st e, execHirCfg f cfg entry st with
      | .okVal s1 v1, .retOk s2 v2 =>
        v2 = v1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
        s2.liveResources = st.liveResources ∧
        (∀ x < nextVar, s2.env x = st.env x)
      | .errVal s1 e1, .retErr s2 e2 =>
        e2 = e1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
        s2.liveResources = st.liveResources ∧
        (∀ x < nextVar, s2.env x = st.env x)
      | .earlyRet s1 e1, .retErr s2 e2 =>
        e2 = e1 ∧ s2.mem = s1.mem ∧ s2.trace = s1.trace ∧
        s2.liveResources = st.liveResources ∧
        (∀ x < nextVar, s2.env x = st.env x)
      | .trap s1, .trap s2 =>
        s2.mem = s1.mem ∧ s2.trace = s1.trace
      | _, _ => False :=
  ctrl_anf_lowering_to_hircfg_sound nextVar st e hb

example (fnName : String) (nextVar : Nat) (e : CtrlExpr) :
    checkTable3CtrlWitness (summarizeCtrlExpr fnName nextVar e) = .ok :=
  summarizeCtrlExpr_passes_witness fnName nextVar e

example (w : Table3CtrlWitness) (hw : checkTable3CtrlWitness w = .ok) :
    w.implicitNarrowCount = 0 ∧
    w.cleanupBalanced = true ∧
    w.allMemChecked = true ∧
    (w.matchExprCount > 0 → w.hasWildcardOrExhaustiveMatch = true) ∧
    w.hirBlocks > 0 :=
  checkTable3CtrlWitness_sound w hw

example :
    let st0 : CtrlState := {
      env := fun _ => 0#64
      mem := fun _ => 0#64
      memCap := 8
      liveResources := []
      trace := []
    }
    let expr : CtrlExpr :=
      .scoped 10 (.scoped 20
        (.ifExpr (.pure (.constBool true))
          (.matchExpr (.pure (.constInt 2#64))
            (.cons 1#64 (.pure (.constInt 100#64))
              (.cons 2#64 (.tryExpr (.failErr (.constInt 7#64))) .nil))
            (.pure (.constInt 0#64)))
          (.pure (.constInt 99#64))))
    let (entry, cfg) := lowerCtrlToCfg 0 expr
    ∃ s1 s2,
      evalCtrl st0 expr = .earlyRet s1 7#64 ∧
      execHirCfg 32 cfg entry st0 = .retErr s2 7#64 ∧
      s1.trace = [.acquire 10, .acquire 20, .retEarly 7#64, .drop 20, .drop 10] ∧
      s2.trace = s1.trace ∧
      s2.liveResources = [] :=
  ctrl_if_match_try_lifo_witness

end SpecCheck.FCoreV2ControlExprAndCast

/-! ## `FermixFormal.FCoreV2TrappingAndShortCircuit` -/

namespace SpecCheck.FCoreV2TrappingAndShortCircuit

open FermixFormal.FCoreV2
open FermixFormal.C23Refinement
open FermixFormal.FCoreV2PureExprAnf
open FermixFormal.FCoreV2C23Bridge
open FermixFormal.FCoreV2TrappingAndShortCircuit

example (lhs rhs : Word) :
    divModGuard lhs rhs = true ↔
      rhs ≠ 0#64 ∧ ¬(lhs = i64MinWord ∧ rhs = i64NegOneWord) :=
  divModGuard_eq_true_iff lhs rhs

example (shift : Word) :
    shiftGuard shift = true ↔ shift.toNat < 64 :=
  shiftGuard_iff_toNat_lt_64 shift

example (op : TrapBinOp) (l r : Word) :
    (evalTrapBinOp op l r).isSome = true ↔ trapOpGuard op l r = true :=
  evalTrapBinOp_isSome_iff_guard op l r

example (l r : Word) (hg : divModGuard l r = true) :
    evalTrapC23 .sdiv l r = .ok (l.sdiv r) ∧
    evalTrapC23 .sdiv l r ≠ .ub ∧
    evalTrapBinOp .sdiv l r = some (l.sdiv r) :=
  guarded_sdiv_refines_c23 l r hg

example (l r : Word) (hg : divModGuard l r = true) :
    evalTrapC23 .smod l r = .ok (l.srem r) ∧
    evalTrapC23 .smod l r ≠ .ub ∧
    evalTrapBinOp .smod l r = some (l.srem r) :=
  guarded_smod_refines_c23 l r hg

example (l r : Word) (hg : shiftGuard r = true) :
    evalTrapC23 .shl l r = .ok (l <<< r.toNat) ∧
    evalTrapC23 .shl l r ≠ .ub ∧
    evalTrapBinOp .shl l r = some (l <<< r.toNat) :=
  guarded_shl_refines_c23 l r hg

example (l r : Word) (hg : shiftGuard r = true) :
    evalTrapC23 .shr l r = .ok (l.sshiftRight r.toNat) ∧
    evalTrapC23 .shr l r ≠ .ub ∧
    evalTrapBinOp .shr l r = some (l.sshiftRight r.toNat) :=
  guarded_shr_refines_c23 l r hg

example (l r : Word) (hz : r ≠ 0#64) :
    evalWrappedDivModC23 .sdiv l r = .ok (l.sdiv r) ∧
    evalWrappedDivModC23 .sdiv l r ≠ .ub :=
  nonzero_wrap_div_refines_bv64 l r hz

example :
    divModGuard i64MinWord i64NegOneWord = false ∧
    evalTrapC23 .sdiv i64MinWord i64NegOneWord = .ub ∧
    evalTrapC23 .smod i64MinWord i64NegOneWord = .ub ∧
    evalTrapBinOp .sdiv i64MinWord i64NegOneWord = none ∧
    evalTrapBinOp .smod i64MinWord i64NegOneWord = none ∧
    evalWrappedDivModC23 .sdiv i64MinWord i64NegOneWord = .ok i64MinWord ∧
    evalWrappedDivModC23 .smod i64MinWord i64NegOneWord = .ok 0#64 :=
  unguarded_div_overflow_ub_witness

example :
    divModGuard 42#64 0#64 = false ∧
    evalTrapC23 .sdiv 42#64 0#64 = .ub ∧
    evalTrapC23 .smod 42#64 0#64 = .ub ∧
    evalWrappedDivModC23 .sdiv 42#64 0#64 = .trap ∧
    evalWrappedDivModC23 .smod 42#64 0#64 = .trap ∧
    evalTrapBinOp .sdiv 42#64 0#64 = none ∧
    evalTrapBinOp .smod 42#64 0#64 = none :=
  unguarded_div_by_zero_ub_witness

example :
    shiftGuard 64#64 = false ∧
    shiftGuard i64NegOneWord = false ∧
    evalTrapC23 .shl 1#64 64#64 = .ub ∧
    evalTrapC23 .shr 1#64 64#64 = .ub ∧
    evalTrapC23 .shl 1#64 i64NegOneWord = .ub ∧
    evalTrapC23 .shr 1#64 i64NegOneWord = .ub ∧
    evalTrapBinOp .shl 1#64 64#64 = none ∧
    evalTrapBinOp .shr 1#64 64#64 = none ∧
    evalTrapBinOp .shl 1#64 i64NegOneWord = none ∧
    evalTrapBinOp .shr 1#64 i64NegOneWord = none :=
  unguarded_shift_oob_ub_witness

example (callee : CalleeModel) (st st1 : AnfState) (l r : SrcExpr) (next : Nat)
    (hfresh : SrcVarsBelow next (.shortCircuit .andAnd l r))
    (hl : evalSrcL2R callee st l = .ok st1 0#64) :
    ∃ st2,
      evalAnf callee st (lowerToAnf next (.shortCircuit .andAnd l r)) = .ok st2 0#64 ∧
      st2.mem = st1.mem ∧
      st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x) :=
  anf_and_shortcircuit_false_skips_rhs callee st st1 l r next hfresh hl

example (callee : CalleeModel) (st st1 : AnfState) (l r : SrcExpr) (lv : Word) (next : Nat)
    (hfresh : SrcVarsBelow next (.shortCircuit .orOr l r))
    (hl : evalSrcL2R callee st l = .ok st1 lv) (hnz : lv ≠ 0#64) :
    ∃ st2,
      evalAnf callee st (lowerToAnf next (.shortCircuit .orOr l r)) = .ok st2 1#64 ∧
      st2.mem = st1.mem ∧
      st2.trace = st1.trace ∧
      (∀ x < next, st2.env x = st1.env x) :=
  anf_or_shortcircuit_true_skips_rhs callee st st1 l r lv next hfresh hl hnz

example :
    let callee : CalleeModel := fun _ _ m => (0#64, m)
    let st0 : AnfState := { env := fun _ => 0#64, mem := fun _ => 1#64, trace := [] }
    let lhs : SrcExpr := .pure (.constBool false)
    let rhs : SrcExpr := .trapBinop .sdiv (.pure (.constInt 10#64)) (.pure (.constInt 0#64))
    let expr : SrcExpr := .shortCircuit .andAnd lhs rhs
    ∃ s1 s2 s3,
      evalSrcL2R callee st0 expr = .ok s1 0#64 ∧
      s1.trace = [] ∧
      evalAnf callee st0 (lowerToAnf 0 expr) = .ok s2 0#64 ∧
      s2.trace = [] ∧
      evalShortCircuitEager callee st0 .andAnd lhs rhs = .trap s3 :=
  eager_and_triggers_spurious_div0_trap_witness

example :
    let callee : CalleeModel := fun _ _ m => (0#64, m)
    let st0 : AnfState := { env := fun _ => 0#64, mem := fun _ => 1#64, trace := [] }
    let lhs : SrcExpr := .pure (.constBool true)
    let rhs : SrcExpr := .binop .add
      (.store (.pure (.constInt 0#64)) (.pure (.constInt 99#64)))
      (.trapBinop .sdiv (.pure (.constInt 10#64)) (.pure (.constInt 0#64)))
    let expr : SrcExpr := .shortCircuit .orOr lhs rhs
    ∃ s1 s2 s3,
      evalSrcL2R callee st0 expr = .ok s1 1#64 ∧
      s1.mem 0 = 1#64 ∧ s1.trace = [] ∧
      evalAnf callee st0 (lowerToAnf 0 expr) = .ok s2 1#64 ∧
      s2.mem 0 = 1#64 ∧ s2.trace = [] ∧
      evalShortCircuitEager callee st0 .orOr lhs rhs = .trap s3 ∧
      s3.mem 0 = 99#64 ∧ s3.trace = [.store 0 99#64] :=
  eager_or_triggers_spurious_trap_and_store_witness

example : i32MinBv = 0x80000000#32 := rfl
example : i32NegOneBv = 0xFFFFFFFF#32 := rfl
example (env : ExprEnv) (v : Word) : evalExprC23Full true false env (.const v) = .ok v := rfl

example (lhs rhs : BitVec 32) :
    divModGuard32 lhs rhs = true ↔
      rhs ≠ 0#32 ∧ ¬(lhs = i32MinBv ∧ rhs = i32NegOneBv) :=
  divModGuard32_eq_true_iff lhs rhs

example (shift : BitVec 32) :
    shiftGuard32 shift = true ↔ shift.toNat < 32 :=
  shiftGuard32_iff_toNat_lt_32 shift

example (op : TrapBinOp) (l r : BitVec 32) (hg : trapOpGuard32 op l r = true) :
    evalTrapC23_32 op l r = .ok (evalTrapBv32 op l r) ∧
    evalTrapC23_32 op l r ≠ .ub ∧
    evalWrappedDivModC23_32 op l r = .ok (evalTrapBv32 op l r) :=
  guarded_trap_op32_refines_c23 op l r hg

example (l r : BitVec 32) (hz : r ≠ 0#32) :
    evalWrappedDivModC23_32 .sdiv l r = .ok (l.sdiv r) ∧
    evalWrappedDivModC23_32 .sdiv l r ≠ .ub :=
  nonzero_wrap_div32_refines_bv32 l r hz

example (l r : BitVec 32) (hz : r ≠ 0#32) :
    evalWrappedDivModC23_32 .smod l r = .ok (l.srem r) ∧
    evalWrappedDivModC23_32 .smod l r ≠ .ub :=
  nonzero_wrap_mod32_refines_bv32 l r hz

example (wrapv wrappedDivMod : Bool) (env : ExprEnv) (e : Expr) :
    evalExprC23Full wrapv wrappedDivMod env (embedExprToFull e) =
      evalExprC23 wrapv env e :=
  evalExprC23Full_embedExpr_eq_evalExprC23 wrapv wrappedDivMod env e

example (env : ExprEnv) (e : Expr) :
    evalExprC23Full true false env (embedExprToFull e) = .ok (evalExpr env e) ∧
    evalExprC23Full true false env (embedExprToFull e) ≠ .ub :=
  evalExprC23Full_embedExpr_wrapv_refines env e

example (env : ExprEnv) (e : C23FullExpr) :
    evalExprC23Full true false env e =
      match evalExprC23FullGuarded env e with
      | some v => .ok v
      | none => .ub :=
  evalExprC23Full_wrapv_eq_guarded env e

example (env : ExprEnv) (e : C23FullExpr) (v : Word)
    (hg : evalExprC23FullGuarded env e = some v) :
    evalExprC23Full true false env e = .ok v ∧
    evalExprC23Full true false env e ≠ .ub ∧
    evalExprC23Full true true env e = .ok v :=
  evalExprC23Full_wrapv_guarded_refines env e v hg

example (env : ExprEnv) (e : C23FullExpr) (hsh : allShiftsGuarded env e) :
    evalExprC23Full true true env e ≠ .ub :=
  evalExprC23Full_wrapv_wrapped_shifts_ub_free env e hsh

example :
    let env : ExprEnv := fun _ => 0#64
    let eDiv : C23FullExpr := .trapBinop .sdiv (.const 42#64) (.const 0#64)
    let eMod : C23FullExpr := .trapBinop .smod (.const 42#64) (.const 0#64)
    let eNested : C23FullExpr := .binop .add (.const 1#64) eDiv
    evalExprC23Full true false env eDiv = .ub ∧
    evalExprC23Full true false env eMod = .ub ∧
    evalExprC23Full true false env eNested = .ub ∧
    evalExprC23Full true true env eDiv = .trap ∧
    evalExprC23Full true true env eMod = .trap ∧
    evalExprC23Full true true env eNested = .trap :=
  full_expr_div_by_zero_ub_witness

example :
    let env : ExprEnv := fun _ => 0#64
    let eDiv : C23FullExpr := .trapBinop .sdiv (.const i64MinWord) (.const i64NegOneWord)
    let eMod : C23FullExpr := .trapBinop .smod (.const i64MinWord) (.const i64NegOneWord)
    evalExprC23Full true false env eDiv = .ub ∧
    evalExprC23Full true false env eMod = .ub ∧
    evalExprC23Full true true env eDiv = .ok i64MinWord ∧
    evalExprC23Full true true env eMod = .ok 0#64 :=
  full_expr_int64_min_neg1_ub_witness

example :
    let env : ExprEnv := fun _ => 0#64
    let i32Min64 : Word := i32MinBv.signExtend 64
    let eDivOv : C23FullExpr := .trapBinop32 .sdiv (.const i32Min64) (.const i64NegOneWord)
    let eModOv : C23FullExpr := .trapBinop32 .smod (.const i32Min64) (.const i64NegOneWord)
    let eDiv0 : C23FullExpr := .trapBinop32 .sdiv (.const 42#64) (.const 0#64)
    let eMod0 : C23FullExpr := .trapBinop32 .smod (.const 42#64) (.const 0#64)
    evalExprC23Full true false env eDivOv = .ub ∧
    evalExprC23Full true false env eModOv = .ub ∧
    evalExprC23Full true false env eDiv0 = .ub ∧
    evalExprC23Full true false env eMod0 = .ub ∧
    evalExprC23Full true true env eDivOv = .ok i32Min64 ∧
    evalExprC23Full true true env eModOv = .ok 0#64 ∧
    evalExprC23Full true true env eDiv0 = .trap ∧
    evalExprC23Full true true env eMod0 = .trap :=
  full_expr_int32_min_neg1_ub_witness

example :
    let env : ExprEnv := fun _ => 0#64
    let neg64 : Word := BitVec.ofInt 64 (-64)
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shr (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const neg64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 64#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shr (.const 1#64) (.const 64#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 65#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 0#64)) = .ok 1#64 ∧
    evalExprC23Full true false env (.trapBinop .shl (.const 1#64) (.const 63#64)) = .ok i64MinWord :=
  full_expr_shift64_ub_witness

example :
    let env : ExprEnv := fun _ => 0#64
    let neg32 : Word := BitVec.ofInt 64 (-32)
    let i32Min64 : Word := i32MinBv.signExtend 64
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shr (.const 1#64) (.const i64NegOneWord)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const neg32)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 32#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shr (.const 1#64) (.const 32#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 33#64)) = .ub ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 0#64)) = .ok 1#64 ∧
    evalExprC23Full true false env (.trapBinop32 .shl (.const 1#64) (.const 31#64)) = .ok i32Min64 :=
  full_expr_shift32_ub_witness

end SpecCheck.FCoreV2TrappingAndShortCircuit

/-! ## `FermixFormal.NativeX86Lowering` -/

namespace SpecCheck.NativeX86Lowering

open FermixFormal.FCoreV2 (Expr BinOp Word ExprEnv evalExpr)
open FermixFormal.NativeX86Lowering

example (addr : Nat) : Aligned16 addr = (addr % 16 = 0) := rfl
example (n : Nat) : alignUp16 n = ((n + 15) / 16) * 16 := rfl
example (saved rawLocalBytes : Nat) : frameBytes saved rawLocalBytes =
    8 * (saved + 1) + alignUp16 rawLocalBytes + (if saved % 2 = 0 then 0 else 8) := rfl
example (a b : Word) : applyBinOp .add a b = a + b := rfl
example (a b : Word) : applyBinOp .sub a b = a - b := rfl

example (entryRsp savedCount rawLocalBytes : Nat) (hentry : AbiEntryRsp entryRsp)
    (hspace : frameBytes savedCount rawLocalBytes ≤ entryRsp) :
    Aligned16 (prologueRsp entryRsp savedCount rawLocalBytes) :=
  prologue_preserves_16b_alignment entryRsp savedCount rawLocalBytes hentry hspace

example (rf : Nat → Word) (ids : List Nat) (hnd : ids.Nodup) (clobbered : Nat → Word) :
    ∀ r ∈ ids, restoreCalleeSaved clobbered (saveCalleeSaved rf ids) r = rf r :=
  callee_saved_restore rf ids hnd clobbered

example (rf clobbered : Nat → Word) (ids : List Nat) :
    ∀ r ∉ ids, restoreCalleeSaved clobbered (saveCalleeSaved rf ids) r = clobbered r :=
  caller_saved_preserved rf clobbered ids

example (ivs : List LiveInterval) (alloc : Nat → Nat)
    (hconf : ConflictFreeAllocation ivs alloc)
    (pc i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length) (hne : i ≠ j)
    (hpc : LiveAt ivs[i] pc ∧ LiveAt ivs[j] pc) :
    alloc i ≠ alloc j :=
  live_interval_allocation_disjoint_at ivs alloc hconf pc i j hi hj hne hpc

example (env : ExprEnv) (e : Expr) (s : X64State) :
    execProg env s (compileExpr e) = { s with stack := evalExpr env e :: s.stack } :=
  compileExpr_preserves env e s

example (env : ExprEnv) (c : Cond) (s : X64State) :
    branchDecision c (execProg env s (compileCond c)).condFlag = evalCond env c :=
  compileCond_branch_equiv env c s

end SpecCheck.NativeX86Lowering

/-! ## `FermixFormal.SimdPow2TailEquiv` -/

namespace SpecCheck.SimdPow2TailEquiv

open FermixFormal.SimdVec
open FermixFormal.FCoreV2
open FermixFormal.SimdPow2TailEquiv

example : maxPow2BlockWidth 3 = 2 ∧ maxPow2BlockWidth 5 = 4 ∧
    maxPow2BlockWidth 7 = 4 ∧ maxPow2BlockWidth 13 = 8 ∧ maxPow2BlockWidth 31 = 16 := by
  decide

example (n : Nat) : isPow2BlockWidth (maxPow2BlockWidth n) = true :=
  maxPow2BlockWidth_legal n

example (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    0 < maxPow2BlockWidth n ∧ maxPow2BlockWidth n ≤ n :=
  maxPow2BlockWidth_pos_and_le n h1 h2

example (n k : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (hk : isPow2BlockWidth k = true) (hkn : k ≤ n) :
    k ≤ maxPow2BlockWidth n :=
  maxPow2BlockWidth_greatest n k h1 h2 hk hkn

example (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    (n / maxPow2BlockWidth n) * maxPow2BlockWidth n +
      n % maxPow2BlockWidth n = n :=
  max_pow2_split_conserves_lanes n h1 h2

example {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (f : BitVec w → BitVec w) (v : SimdVec w n) :
    reassembleFromChunkTail (maxPow2BlockWidth_pos_and_le n h1 h2).1
      (chunkTailMapUnary f (lowerToChunkTail (k := maxPow2BlockWidth n)
        (maxPow2BlockWidth_pos_and_le n h1 h2).1 v)) =
      scalarLoopUnary f v :=
  max_pow2_chunk_tail_unary_equiv h1 h2 f v

example {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (f : BitVec w → BitVec w → BitVec w) (a b : SimdVec w n) :
    reassembleFromChunkTail (maxPow2BlockWidth_pos_and_le n h1 h2).1
      (chunkTailMapBinary f
        (lowerToChunkTail (k := maxPow2BlockWidth n)
          (maxPow2BlockWidth_pos_and_le n h1 h2).1 a)
        (lowerToChunkTail (k := maxPow2BlockWidth n)
          (maxPow2BlockWidth_pos_and_le n h1 h2).1 b)) =
      scalarLoopBinary f a b :=
  max_pow2_chunk_tail_binary_equiv h1 h2 f a b

example (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry) :
    checkFnSimdAbi types params sig = .err e6002Code ↔
      FnSimdAbiViolation types params sig :=
  e6002_fn_abi_iff_violation types params sig

example (types : List TypeEntry) (parentFlags : TyFlags) (fieldTypeId : Nat) :
    checkResilientFieldSimdAbi types parentFlags fieldTypeId = .err e6002Code ↔
      ResilientFieldSimdViolation types parentFlags fieldTypeId :=
  e6002_resilient_field_iff_violation types parentFlags fieldTypeId

example (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry)
    (hok : checkFnSimdAbi types params sig = .ok) :
    ¬ FnSimdAbiViolation types params sig :=
  e6002_ok_implies_no_violation types params sig hok

end SpecCheck.SimdPow2TailEquiv

/-! ## `FermixFormal.WheelInvariants` -/

namespace SpecCheck.WheelInvariants

open FermixFormal.WheelInvariants

example (w : Nat) : bitMask w false = 0#w := rfl
example (w : Nat) : bitMask w true = BitVec.allOnes w := rfl
example (a b : Interval) : Interval.overlaps a b = (a.lo < b.hi ∧ b.lo < a.hi) := rfl

example (w : Nat) (a b : BitVec w) : cswap w false a b = (a, b) :=
  cswap_zero_identity w a b

example (w : Nat) (a b : BitVec w) : cswap w true a b = (b, a) :=
  cswap_one_swap w a b

example (w : Nat) (bit : Bool) (a b : BitVec w) :
    let r := cswap w bit a b
    cswap w bit r.1 r.2 = (a, b) :=
  cswap_involution w bit a b

example (pool : NodePool) (fuel idx : Nat) (node : PoolNode)
    (hvalid : MaxEndValid pool fuel idx)
    (hreach : Reachable pool fuel idx node) :
    node.iv.hi ≤ pool.rootMax idx :=
  subtree_max_end_upper_bound pool fuel idx node hvalid hreach

example (pool : NodePool) (fuel idx : Nat) (node : PoolNode)
    (hvalid : MaxEndValid pool fuel idx)
    (hreach : Reachable pool fuel idx node) :
    node.iv.hi ≤ node.maxEnd :=
  reachable_interval_hi_le_maxEnd pool fuel idx node hvalid hreach

example (pool : NodePool) (fuel idx : Nat) (node : PoolNode) (q : Interval)
    (hvalid : MaxEndValid pool fuel idx) (hreach : Reachable pool fuel idx node)
    (hprune : node.maxEnd ≤ q.lo) :
    ¬ node.iv.overlaps q :=
  pruned_subtree_no_overlap pool fuel idx node q hvalid hreach hprune

example (pool : NodePool) :
    ∀ (fuel idx : Nat) (q iv : Interval),
      iv ∈ query pool fuel idx q → iv.overlaps q :=
  query_sound pool

example (pool : NodePool) :
    ∀ (fuel idx : Nat), MaxEndValid pool fuel idx →
      ∀ (node : PoolNode) (q : Interval),
        Reachable pool fuel idx node →
        node.iv.overlaps q →
        node.iv ∈ query pool fuel idx q :=
  query_complete pool

example (pool : NodePool) (fuel idx : Nat)
    (hvalid : MaxEndValid pool fuel idx) (q : Interval) :
    (∀ iv ∈ query pool fuel idx q, iv.overlaps q) ∧
    (∀ node : PoolNode, Reachable pool fuel idx node →
      node.iv.overlaps q → node.iv ∈ query pool fuel idx q) :=
  query_sound_and_complete pool fuel idx hvalid q

end SpecCheck.WheelInvariants

/-! ## `FermixFormal.SimdVec` and `FermixFormal.SimdPow2TailEquiv` (splat / reduce_add) -/

namespace SpecCheck.SimdBroadcastReduce

open FermixFormal.SimdVec
open FermixFormal.SimdPow2TailEquiv

example {w n : Nat} (x : BitVec w) : splat (n := n) x = fun _ => x := rfl
example {w n : Nat} (x : BitVec w) (v : SimdVec w n) :
    splatMul x v = fun i => x * v i := rfl
example {w n : Nat} (v : SimdVec w n) :
    reduceAdd v = sumRange (fun i => if h : i < n then v ⟨i, h⟩ else 0) n := rfl
example {w n k : Nat} (hk : 0 < k) (x : BitVec w) :
    reassembleFromChunkTail hk (chunkTailSplat (w := w) (n := n) (k := k) x) = splat x :=
  reassemble_chunkTailSplat hk x
example {w n k : Nat} (hk : 0 < k) (x : BitVec w) (v : SimdVec w n) :
    reassembleFromChunkTail hk
      (chunkTailMapBinary (fun a b => a * b)
        (chunkTailSplat x) (lowerToChunkTail hk v)) = splatMul x v :=
  chunk_tail_splat_mul_equiv hk x v
example {w n k : Nat} (hk : 0 < k) (v : SimdVec w n) :
    chunkTailReduceAdd (lowerToChunkTail hk v) = reduceAdd v :=
  chunkTailReduceAdd_lower hk v
example {w n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 64) (x : BitVec w) (v : SimdVec w n) :
    let hk := (maxPow2BlockWidth_pos_and_le n h1 h2).1
    let k := maxPow2BlockWidth n
    (reassembleFromChunkTail hk
      (chunkTailMapBinary (fun a b => a * b)
        (chunkTailSplat x) (lowerToChunkTail (k := k) hk v)) = splatMul x v) ∧
    (chunkTailReduceAdd (lowerToChunkTail (k := k) hk v) = reduceAdd v) :=
  max_pow2_broadcast_reduce_pipeline_equiv h1 h2 x v
example :
    chunkTailReduceAdd
      (lowerToChunkTail (k := maxPow2BlockWidth 7) (by decide)
        (fun i : Fin 7 => BitVec.ofNat 32 (i.val + 1))) =
      BitVec.ofNat 32 28 :=
  max_pow2_reduce_add_vec7_witness

end SpecCheck.SimdBroadcastReduce

/-! ## `FermixFormal.E2AnfExclusivity` -/

namespace SpecCheck.E2AnfExclusivity

open FermixFormal
open FermixFormal.MVS
open FermixFormal.E2AnfExclusivity

example (a : SuffixArg) : a.resolve = a.toPrefix.resolve :=
  suffix_resolve_eq_prefix_toPrefix a
example (args : List SuffixArg) :
    desugarSuffixArgs args = desugarPrefixArgs (args.map SuffixArg.toPrefix) :=
  desugar_suffix_args_eq_prefix args
example (args : List SuffixArg) :
    desugarSuffixCall args = desugarPrefixCall (args.map SuffixArg.toPrefix) :=
  suffix_anf_equiv_prefix_anf args
example (resolved : List (ParamMode × Place)) :
    BindingsLeftToRight (anfDesugar resolved).bindings :=
  anfDesugar_bindings_left_to_right resolved
example (args : List SuffixArg) :
    (desugarSuffixCall args).exclusive ↔
      (desugarPrefixCall (args.map SuffixArg.toPrefix)).exclusive :=
  suffix_exclusive_iff_prefix args
example (args : List SuffixArg)
    (hex : (desugarSuffixCall args).exclusive)
    {i j : Nat} (hi : i < (desugarSuffixCall args).args.length)
    (hj : j < (desugarSuffixCall args).args.length) (hne : i ≠ j)
    (hov : Place.overlaps ((desugarSuffixCall args).args[i]).place
      ((desugarSuffixCall args).args[j]).place = true) :
    (desugarSuffixCall args).args[i].mode ≠ .inoutMode ∧
      (desugarSuffixCall args).args[j].mode ≠ .inoutMode :=
  suffix_inout_no_alias_conflict args hex hi hj hne hov
example (args : List SuffixArg) :
    desugarSuffixSinkRoots args =
      anfSinkRoots (desugarPrefixCall (args.map SuffixArg.toPrefix)) :=
  suffix_sink_move_sequence_eq_prefix args
example (args : List SuffixArg) (σ : Store)
    (hnd : (desugarSuffixSinkRoots args).Nodup)
    (hlive : ∀ x ∈ desugarSuffixSinkRoots args, σ x ≠ none) :
    ∃ σ', execMoves σ (desugarSuffixSinkRoots args) = some σ' ∧
      (∀ x ∈ desugarSuffixSinkRoots args, σ' x = none) ∧
      (∀ y ∉ desugarSuffixSinkRoots args, σ' y = σ y) :=
  suffix_sink_no_double_free args σ hnd hlive
example (args : List SuffixArg) (σ : Store) (x : VarId)
    (hx : x ∈ desugarSuffixSinkRoots args) (hlive : σ x ≠ none) :
    execMoves σ (desugarSuffixSinkRoots args ++ [x]) = none :=
  suffix_sink_repeated_move_rejected args σ x hx hlive
example :
    ¬ (desugarSuffixCall
      [.annotated ⟨0, []⟩ .inout, .annotated ⟨0, []⟩ .inout]).exclusive :=
  suffix_inout_alias_rejected_witness

end SpecCheck.E2AnfExclusivity

/-! ## `FermixFormal.Elf64Wx` -/

namespace SpecCheck.Elf64Wx

open FermixFormal.Elf64Wx

example : pageAlignedBool 0x1000 = true := by decide
example : pageAlignedBool 0x1001 = false := by decide
example (vaddr memsz : Nat) : WxSafe (mkRx vaddr memsz) := mkRx_wx_safe vaddr memsz
example (vaddr memsz : Nat) : WxSafe (mkRo vaddr memsz) := mkRo_wx_safe vaddr memsz
example (vaddr memsz : Nat) : WxSafe (mkRw vaddr memsz) := mkRw_wx_safe vaddr memsz
example (vaddr memsz : Nat) : ¬ WxSafe (mkRwx vaddr memsz) := mkRwx_violates_wx vaddr memsz
example (segs : List PtLoadSeg) (h : checkWxAll segs = true) : WxAll segs :=
  checkWxAll_sound segs h
example (segs : List PtLoadSeg) (h : checkSegments segs = true) :
    AllPageAligned segs ∧ WxAll segs ∧ NonOverlapping segs :=
  checkSegments_sound segs h
example (img : Elf64Image) : ∀ s ∈ img.segments, WxSafe s :=
  elf64_wx_invariant img
example (img : Elf64Image) {i j : Nat} (hi : i < img.segments.length)
    (hj : j < img.segments.length) (hne : i ≠ j) :
    DisjointIntervals img.segments[i] img.segments[j] :=
  elf64_segments_disjoint img hi hj hne
example (img : Elf64Image) {s : PtLoadSeg} (hs : s ∈ img.segments) :
    pageAligned s.vaddr ∧ pageAligned s.memsz :=
  elf64_segments_page_aligned img hs
example :
    AllPageAligned exampleSegments ∧ WxAll exampleSegments ∧
      NonOverlapping exampleSegments :=
  exampleSegments_wx_and_disjoint

end SpecCheck.Elf64Wx

/-! ## `FermixFormal.CapAttenuation` (`fermix#209`) -/

namespace SpecCheck.CapAttenuation

open FermixFormal.CapAttenuation

example : SigAlgClass.coreHybrid.isCoreKernelEligible = true := by decide
example : SigAlgClass.corePq.isCoreKernelEligible = true := by decide
example : SigAlgClass.coreRootHash.isCoreKernelEligible = true := by decide
example : SigAlgClass.legacyClassical.isCoreKernelEligible = false := by decide
example : SigAlgClass.extensionNonCore.isCoreKernelEligible = false := by decide
example : SigAlgClass.rejectedOrUnsigned.isCoreKernelEligible = false := by decide
example (p : Cap) (ev : TrustEvidence) (r : Cap) :
    attenuate p ev r = Cap.inter (Cap.inter p (ceiling ev)) r := rfl
example (p : Cap) (ev : TrustEvidence) (r : Cap) :
    Cap.le (attenuate p ev r) p :=
  attenuate_le_parent p ev r
example (p : Cap) (hops : List (TrustEvidence × Cap)) :
    Cap.le (attenuateChain p hops) p :=
  attenuateChain_le_parent p hops
example (p : Cap) (hops : List (TrustEvidence × Cap))
    (htaint : ∃ h ∈ hops, h.1.hasUntrustedAsm = true) :
    Cap.le (attenuateChain p hops) untrustedAsmCeiling :=
  attenuateChain_untrusted_asm_collapse p hops htaint
example {a b : Nat} (hne : a ≠ b) :
    Scope.inter (.guest a) (.guest b) = .none :=
  scope_inter_cross_guest hne
example (p : Cap) (ev : TrustEvidence) (r : Cap) {a b : Nat}
    (hp : p.scope = .guest a) (hr : r.scope = .guest b) (hne : a ≠ b) :
    (attenuate p ev r).scope = .none :=
  attenuate_cross_guest_request_none p ev r hp hr hne
example (p : Cap) (ev : TrustEvidence) (r : Cap)
    (h : (!ev.isCoreSigned || ev.hasUntrustedAsm) = true) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 :=
  attenuate_ring0_bridge_isolated p ev r h
example (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .extensionNonCore) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 :=
  attenuate_extension_non_core_no_ring0_bridge p ev r halg
example (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .legacyClassical) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 :=
  attenuate_legacy_classical_no_ring0_bridge p ev r halg
example (p : Cap) (ev : TrustEvidence) (r : Cap)
    (halg : ev.sigAlg = .rejectedOrUnsigned) :
    ((attenuate p ev r).perm &&& Perm.RING0_EXEC) = 0#64 ∧
    ((attenuate p ev r).perm &&& Perm.BRIDGE_CTL) = 0#64 :=
  attenuate_rejected_or_unsigned_no_ring0_bridge p ev r halg
example (ev : TrustEvidence) (hinv : ev.sigValid = false) :
    ceiling ev = Cap.bot :=
  ceiling_invalid_sig_bot ev hinv
example (ev : TrustEvidence) (halg : ev.sigAlg = .rejectedOrUnsigned) :
    ceiling ev = Cap.bot :=
  ceiling_rejected_or_unsigned_bot ev halg
example (p : Cap) (ev : TrustEvidence) (r : Cap) :
    ((attenuate p ev r).perm &&& Perm.reservedMask) = 0#64 :=
  attenuate_perm_reserved_clear p ev r
example : classifySigAlg 0x0103 = .legacyClassical := by decide
example : classifySigAlg 0x0103 = .legacyClassical ∧
    (classifySigAlg 0x0103).isCoreKernelEligible = false := by decide
example : classifyHashAlg 0x01 = .sha256 := by decide
example : classifyHashAlg 0x02 = .sm3 := by decide
example : classifyHashAlg 0x00 = .rejectedOrUnsigned := by decide
example (id : UInt16) (h : 0x8000 ≤ id.toNat) :
    classifySigAlg id = .extensionNonCore :=
  classifySigAlg_extensionBand id h
example (id : UInt8) (h : id.toNat < 0x01 ∨ 0x02 < id.toNat) :
    classifyHashAlg id = .rejectedOrUnsigned :=
  classifyHashAlg_reserved_fail_closed id h
example : algHashCompatible 0x0005 0x01 = false :=
  algHashCompatible_0005_01
example : algHashCompatible 0x0004 0x02 = false :=
  algHashCompatible_0004_02
example : classifySigAlg 0x0007 = .corePq := classifySigAlg_0007
example : classifySigAlg 0x0008 = .coreHybrid := classifySigAlg_0008
example : classifySigAlg 0x0009 = .coreHybrid := classifySigAlg_0009
example : algHashCompatible 0x0007 0x01 = true ∧ algHashCompatible 0x0007 0x02 = true :=
  ⟨algHashCompatible_0007_01, algHashCompatible_0007_02⟩
example : algHashCompatible 0x0008 0x01 = true ∧ algHashCompatible 0x0008 0x02 = false :=
  ⟨algHashCompatible_0008_01, algHashCompatible_0008_02⟩
example : algHashCompatible 0x0009 0x01 = true ∧ algHashCompatible 0x0009 0x02 = false :=
  ⟨algHashCompatible_0009_01, algHashCompatible_0009_02⟩
example (ev : TrustEvidence) (h : algHashCompatible ev.algId ev.hashId = false) :
    ceiling ev = Cap.bot :=
  ceiling_incompatible_alg_hash_bot ev h
example (p : Cap) (ev : TrustEvidence) (r : Cap)
    (h : algHashCompatible ev.algId ev.hashId = false) :
    attenuate p ev r = Cap.bot :=
  attenuate_incompatible_alg_hash_eq_bot p ev r h

end SpecCheck.CapAttenuation

/-! ## `FermixFormal.DagArena` -/

namespace SpecCheck.DagArena

open FermixFormal.DagArena

example : DagArena.empty.TopoOrdered := empty_topoOrdered
example : DagArena.empty.Canonical := empty_canonical
example : DagArena.empty.WellFormed := empty_wellFormed
example {a : DagArena} (htopo : a.TopoOrdered) {p c : Handle} (he : a.HasEdge p c) : c < p :=
  edge_lt_of_topoOrdered htopo he
example {a : DagArena} (htopo : a.TopoOrdered) {p c : Handle} (hr : a.Reaches p c) : c < p :=
  reaches_lt_of_topoOrdered htopo hr
example {a : DagArena} (htopo : a.TopoOrdered) : a.Acyclic :=
  acyclic_of_topoOrdered htopo
example {a : DagArena} (htopo : a.TopoOrdered) (h : Handle) : ¬ a.HasEdge h h :=
  no_self_loop_of_topoOrdered htopo h
example {a : DagArena} (htopo : a.TopoOrdered) (u v : Handle) :
    ¬ (a.HasEdge u v ∧ a.HasEdge v u) :=
  no_two_cycle_of_topoOrdered htopo u v
example {a : DagArena} (htopo : a.TopoOrdered) {u v : Handle} (huv : a.Reaches u v) :
    ¬ a.Reaches v u :=
  reaches_asymm_of_topoOrdered htopo huv
example {a : DagArena} (htopo : a.TopoOrdered) {p c : Handle} (he : a.HasEdge p c) :
    a.validHandle c :=
  edge_target_valid htopo he
example {a : DagArena} {target : DagNode} {h : Handle} (hf : a.find? target = some h) :
    a.get? h = some target :=
  find?_sound hf
example {a : DagArena} {target : DagNode} (hf : a.find? target = none) (h : Handle) :
    a.get? h ≠ some target :=
  find?_complete hf h
example {a : DagArena} (hcan : a.Canonical) {target : DagNode} {h : Handle}
    (hget : a.get? h = some target) : a.find? target = some h :=
  find?_unique_of_canonical hcan hget
example {a : DagArena} {node : DagNode} {h : Handle} (hf : a.find? node = some h) :
    a.intern node = (a, h) :=
  intern_hit_unchanged hf
example (a : DagArena) (node : DagNode) :
    (a.intern node).1.get? (a.intern node).2 = some node :=
  intern_get_self a node
example (a : DagArena) (node : DagNode) :
    (a.intern node).1.validHandle (a.intern node).2 :=
  intern_valid_handle a node
example (a : DagArena) (node : DagNode) :
    a.size ≤ (a.intern node).1.size :=
  intern_size_mono a node
example {a : DagArena} {node old : DagNode} {h : Handle} (hget : a.get? h = some old) :
    (a.intern node).1.get? h = some old :=
  intern_preserves_get? hget
example {a : DagArena} (hcan : a.Canonical) (node : DagNode) :
    (a.intern node).1.Canonical :=
  intern_preserves_canonical hcan node
example {a : DagArena} (hcan : a.Canonical) (node : DagNode) :
    let res := a.intern node
    res.1.intern node = res :=
  intern_idempotent hcan node
example {a : DagArena} (hcan : a.Canonical) {n1 n2 : DagNode} (heq : n1 = n2) :
    let r1 := a.intern n1
    let r2 := r1.1.intern n2
    r2.2 = r1.2 ∧ r2.1 = r1.1 :=
  intern_canonical_unique hcan heq
example {a : DagArena} (htopo : a.TopoOrdered) {node : DagNode}
    (hchildren : ∀ c ∈ node.children, a.validHandle c) :
    (a.intern node).1.TopoOrdered :=
  intern_preserves_topoOrdered htopo hchildren
example {a : DagArena} (hwf : a.WellFormed) {node : DagNode}
    (hchildren : ∀ c ∈ node.children, a.validHandle c) :
    (a.intern node).1.WellFormed :=
  intern_preserves_wellFormed hwf hchildren
example {a : DagArena} (htopo : a.TopoOrdered) {node : DagNode}
    (hchildren : ∀ c ∈ node.children, a.validHandle c) :
    (a.intern node).1.Acyclic :=
  intern_preserves_acyclic htopo hchildren
example :
    let nodeA : DagNode := ⟨1, 10, []⟩
    let nodeB : DagNode := ⟨1, 20, []⟩
    let nodeP : DagNode := ⟨2, 0, [0, 1]⟩
    let r1 := DagArena.empty.intern nodeA
    let r2 := r1.1.intern nodeB
    let r3 := r2.1.intern nodeA
    let r4 := r3.1.intern nodeP
    r1.2 = 0 ∧ r2.2 = 1 ∧ r3.2 = 0 ∧ r3.1.size = 2 ∧ r4.2 = 2 ∧ r4.1.size = 3 :=
  dagArena_concrete_witness

end SpecCheck.DagArena

namespace SpecCheck.UnsignedShrInterval
open FermixFormal.Interval

example (x : U64) (k : Nat) :
    (x >>> k).toNat = x.toNat >>> k :=
  u64_ushiftRight_toNat x k

example (iv : UIntInterval) (x : U64) (k : Nat) (hx : iv.contains x) :
    (iv.shrConstUnsigned k).contains (x >>> k) :=
  unsigned_shr_const_sound iv x k hx

example (lo hi k : Nat) (hk : k < 64) (hle : lo ≤ hi) (hmax : hi ≤ U64_MAX) :
    (UIntInterval.range lo hi).shrConstUnsigned k =
      UIntInterval.range (lo >>> k) (hi >>> k) :=
  unsigned_shr_const_exact_of_lt64 lo hi k hk hle hmax

example (lo hi k : Nat) (hge : 64 ≤ k) :
    (UIntInterval.range lo hi).shrConstUnsigned k = UIntInterval.top :=
  unsigned_shr_const_top_of_ge64 lo hi k hge

example (lo hi k len : Nat) (x : U64)
    (hk : k < 64) (hle : lo ≤ hi) (hmax : hi ≤ U64_MAX)
    (hx : (UIntInterval.range lo hi).contains x) (hhi : hi >>> k < len) :
    (x >>> k).toNat < len :=
  unsigned_shr_pow2_bounds_elim lo hi k len x hk hle hmax hx hhi

example :
    let iv := UIntInterval.range 0 255
    iv.shrConstUnsigned 64 = UIntInterval.top ∧
    (BitVec.ofNat 64 255 >>> 64).toNat = 0 :=
  unsigned_shr_overshift_top_witness

end SpecCheck.UnsignedShrInterval

/-! ## `FermixFormal.CapGraph` (`Quiver.Monotone` / `Quiver.StrictMono` Capability DAGs, `mathlib4#44885`) -/

namespace SpecCheck.CapGraph

open FermixFormal.CapAttenuation
open FermixFormal.CapGraph

universe u v w

example {V : Type u} [Quiver.{u, v} V] {α : Type w} {le lt : α → α → Prop} {f : V → α}
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (hf : StrictMono lt f) : Monotone le f :=
  StrictMono.monotone h_le_of_lt hf

example {V : Type u} [Quiver.{u, v} V] {α : Type w} {le : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hf : Monotone le f) {a b : V} (p : Path a b) :
    le (f a) (f b) :=
  Monotone.le_of_path h_refl h_trans hf p

example {V : Type u} [Quiver.{u, v} V] {α : Type w} {le lt : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (h_lt_of_le_of_lt : ∀ {x y z : α}, le x y → lt y z → lt x z)
    (hf : StrictMono lt f) {a b : V} (p : Path a b) (hp : 0 < p.length) :
    lt (f a) (f b) :=
  StrictMono.lt_of_path h_refl h_trans h_le_of_lt h_lt_of_le_of_lt hf p hp

example {V : Type u} [Quiver.{u, v} V] {α : Type w} {le lt : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (h_lt_of_le_of_lt : ∀ {x y z : α}, le x y → lt y z → lt x z)
    (h_irrefl : ∀ x : α, ¬ lt x x)
    (hf : StrictMono lt f) {a : V} (p : Path a a) :
    p = .nil :=
  StrictMono.path_eq_nil h_refl h_trans h_le_of_lt h_lt_of_le_of_lt h_irrefl hf p

example {V : Type u} [Quiver.{u, v} V] {α : Type w} {le : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hf : Monotone le f) {a b : V} (h : Reachable a b) :
    le (f a) (f b) :=
  Monotone.le_of_reachable h_refl h_trans hf h

example {V : Type u} [Quiver.{u, v} V] {α : Type w} {le lt : α → α → Prop} {f : V → α}
    (h_refl : ∀ x : α, le x x)
    (h_trans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h_le_of_lt : ∀ {x y : α}, lt x y → le x y)
    (h_lt_of_le_of_lt : ∀ {x y z : α}, le x y → lt y z → lt x z)
    (h_irrefl : ∀ x : α, ¬ lt x x)
    (hf : StrictMono lt f) {a b : V}
    (hab : Reachable a b) (hba : Reachable b a) :
    a = b :=
  StrictMono.antisymm_reachable h_refl h_trans h_le_of_lt h_lt_of_le_of_lt h_irrefl hf hab hba

example {V : Type u} [Quiver V] (cap : V → Cap)
    (h_mono : ∀ {a b : V}, (a ⟶ b) → Cap.le (cap b) (cap a))
    {a b : V} (h : Reachable a b) :
    Cap.le (cap b) (cap a) :=
  cap_le_of_reachable cap h_mono h

example {V : Type u} [Quiver V] (cap : V → Cap)
    (h_strict : ∀ {a b : V}, (a ⟶ b) → capLt (cap b) (cap a))
    {a : V} (p : Path a a) :
    p = .nil :=
  strict_attenuation_path_eq_nil cap h_strict p

example {V : Type u} [Quiver V] (cap : V → Cap)
    (h_strict : ∀ {a b : V}, (a ⟶ b) → capLt (cap b) (cap a))
    {a b : V} (hab : Reachable a b) (hba : Reachable b a) :
    a = b :=
  strict_attenuation_antisymm cap h_strict hab hba

example {V : Type u} [Quiver V] (epoch : V → Nat) (cap : V → Cap)
    (h_edge : ∀ {a b : V}, (a ⟶ b) → epoch a < epoch b ∧ Cap.le (cap b) (cap a))
    {a : V} (p : Path a a) :
    p = .nil :=
  epoch_spawn_path_eq_nil epoch cap h_edge p

example {V : Type u} [Quiver V] (epoch : V → Nat) (cap : V → Cap)
    (h_edge : ∀ {a b : V}, (a ⟶ b) → epoch a < epoch b ∧ Cap.le (cap b) (cap a))
    {a b : V} (hab : Reachable a b) (hba : Reachable b a) :
    a = b :=
  epoch_spawn_antisymm epoch cap h_edge hab hba

example :
    (∀ (v : DiamondNode) (p : Path v v), p = .nil) ∧
    (∀ {a b : DiamondNode}, Reachable a b → Reachable b a → a = b) ∧
    Cap.le (diamondCap .sharedParser) (diamondCap .root) :=
  diamond_parser_dag_witness

example :
    (∀ (v : RingNode) (p : Path v v), p = .nil) ∧
    (∀ {a b : RingNode}, Reachable a b → Reachable b a → a = b) ∧
    Cap.le (ringCap .ring3B) (ringCap .ring0) :=
  ring_hierarchy_dag_witness

end SpecCheck.CapGraph

/-! ## `FermixFormal.AbiClassifier` (`fermix#631` Phase 1 SysV AMD64 & Win64/MSVC Calling Convention Lock) -/

namespace SpecCheck.AbiClassifier

open FermixFormal.AbiClassifier
open FermixFormal.NativeX86Lowering

example (sz : Nat) :
    win64AggByValueSize sz = true ↔ (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8) :=
  FermixFormal.AbiClassifier.win64AggByValueSize_iff sz

example (isVariadic : Bool) (st : AbiState) (sz align : Nat) (eb0 eb1 : EightbyteClass)
    (hsz : sz > 16) :
    classifyArg .sysvAmd64 .externC isVariadic st (.structAgg sz align eb0 eb1) =
      (.byValStack st.outStackBytes (stackSlotSize sz),
        { st with outStackBytes := st.outStackBytes + stackSlotSize sz }) :=
  FermixFormal.AbiClassifier.sysv_externC_large_struct_is_memory isVariadic st sz align eb0 eb1 hsz

example (isVariadic : Bool) (st : AbiState) (sz align : Nat) (eb0 eb1 : EightbyteClass)
    (hsz : sz > 16) :
    (st.nextInt < 6 →
      (classifyArg .sysvAmd64 .internalStatic isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrInReg (sysvGpr st.nextInt)) ∧
    (¬ st.nextInt < 6 →
      (classifyArg .sysvAmd64 .internalStatic isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrOnStack st.outStackBytes) :=
  FermixFormal.AbiClassifier.sysv_internal_large_struct_by_ptr isVariadic st sz align eb0 eb1 hsz

example (sz align : Nat) (eb0 eb1 : EightbyteClass) :
    classifyReturn .win64Msvc (.structAgg sz align eb0 eb1) = .retSret .rcx ↔
      ¬ (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8) :=
  FermixFormal.AbiClassifier.win64_struct_return_sret_iff sz align eb0 eb1

example (linkage : LinkageKind) (isVariadic : Bool) (st : AbiState)
    (sz align : Nat) (eb0 eb1 : EightbyteClass)
    (hnot : ¬ (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)) :
    (st.nextSlot < 4 →
      (classifyArg .win64Msvc linkage isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrInReg (win64Gpr st.nextSlot)) ∧
    (¬ st.nextSlot < 4 →
      (classifyArg .win64Msvc linkage isVariadic st (.structAgg sz align eb0 eb1)).1 =
        .byPtrOnStack st.outStackBytes) :=
  FermixFormal.AbiClassifier.win64_non_pow2_struct_by_ptr linkage isVariadic st sz align eb0 eb1 hnot

example (target : TargetAbi) (g : GprReg) :
    (initState target (.retSret g)).nextInt = 1 ∧
    (initState target (.retSret g)).nextSlot = 1 :=
  FermixFormal.AbiClassifier.sret_reserves_first_slot target g

example (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall target linkage isVariadic retTy argTys
    plan.outStackBytes % 8 = 0 ∧
    (∀ a ∈ plan.args, ∀ off sz, argStackSpan a = some (off, sz) →
      plan.shadowSpaceBytes ≤ off ∧ off % 8 = 0 ∧ 0 < sz ∧ off + sz ≤ plan.outStackBytes) :=
  FermixFormal.AbiClassifier.classifyCall_stack_aligned8 target linkage isVariadic retTy argTys

example (linkage : LinkageKind) (isVariadic : Bool)
    (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall .win64Msvc linkage isVariadic retTy argTys
    plan.shadowSpaceBytes = 32 ∧
    32 ≤ plan.outStackBytes ∧
    plan.win64NeedsUnwindInfo = true ∧
    (∀ a ∈ plan.args, ∀ off sz, argStackSpan a = some (off, sz) → 32 ≤ off) :=
  FermixFormal.AbiClassifier.win64_shadow_space_preserved linkage isVariadic retTy argTys

example (linkage : LinkageKind) (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall .sysvAmd64 linkage true retTy argTys
    ∃ k, plan.sysvAlSseCount = some k ∧ k ≤ 8 ∧ k = argsXmmCount plan.args :=
  FermixFormal.AbiClassifier.sysv_vararg_al_exact_and_bounded linkage retTy argTys

example (linkage : LinkageKind) (st : AbiState) (sz : Nat) (hlt : st.nextSlot < 4) :
    classifyArg .win64Msvc linkage true st (.floatScalar sz) =
      (.inRegAndMirrorGpr (xmmByIdx st.nextSlot) (win64Gpr st.nextSlot),
        { st with nextSlot := st.nextSlot + 1 }) :=
  FermixFormal.AbiClassifier.win64_vararg_float_mirrored linkage st sz hlt

example (plan : CallPlan) :
    Aligned16 (callSiteFrameBytes plan) ∧ plan.outStackBytes ≤ callSiteFrameBytes plan :=
  FermixFormal.AbiClassifier.callSiteFrameBytes_aligned16 plan

example (linkage : LinkageKind) (isVariadic : Bool)
    (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall .win64Msvc linkage isVariadic retTy argTys
    Aligned16 (callSiteFrameBytes plan) ∧ 32 ≤ callSiteFrameBytes plan :=
  FermixFormal.AbiClassifier.win64_unwind_frame_aligned16 linkage isVariadic retTy argTys

example (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (retTy : TypeLayout) (argTys : List TypeLayout) :
    let plan := classifyCall target linkage isVariadic retTy argTys
    (retSretRegs plan.ret ++ plan.args.flatMap argRegs).Nodup :=
  FermixFormal.AbiClassifier.classifyCall_regs_nodup target linkage isVariadic retTy argTys

example :
    (classifyCall .sysvAmd64 .externC false (.intScalar 8) [tyWideTriple]).args =
      [.byValStack 0 24] :=
  FermixFormal.AbiClassifier.witness_sysv_externC_c_sum24

example :
    (classifyCall .sysvAmd64 .internalStatic false (.intScalar 8) [tyWideTriple]).args =
      [.byPtrInReg .rdi] :=
  FermixFormal.AbiClassifier.witness_sysv_internal_c_sum24

example :
    let plan := classifyCall .sysvAmd64 .externC false tyWideTriple
      [.intScalar 8, .intScalar 8, .intScalar 8]
    plan.ret = .retSret .rdi ∧
    plan.args = [.inReg (.gpr .rsi), .inReg (.gpr .rdx), .inReg (.gpr .rcx)] :=
  FermixFormal.AbiClassifier.witness_sysv_c_mk24_sret_shift

example :
    let sysv := classifyCall .sysvAmd64 .externC false tyPairVal [tyPairVal]
    let win64 := classifyCall .win64Msvc .externC false tyPairVal [tyPairVal]
    sysv.ret = .retInTwoRegs (.gpr .rax) (.gpr .rdx) ∧
    sysv.args = [.inTwoRegs (.gpr .rdi) (.gpr .rsi)] ∧
    win64.ret = .retSret .rcx ∧
    win64.args = [.byPtrInReg .rdx] :=
  FermixFormal.AbiClassifier.witness_pairVal_sysv_vs_win64

example :
    let sysv := classifyCall .sysvAmd64 .externC true (.intScalar 4) [.intScalar 8, .floatScalar 8]
    let win64 := classifyCall .win64Msvc .externC true (.intScalar 4) [.intScalar 8, .floatScalar 8]
    sysv.sysvAlSseCount = some 1 ∧
    sysv.args = [.inReg (.gpr .rdi), .inReg (.xmm .xmm0)] ∧
    win64.shadowSpaceBytes = 32 ∧
    win64.args = [.inReg (.gpr .rcx), .inRegAndMirrorGpr .xmm1 .rdx] :=
  FermixFormal.AbiClassifier.witness_variadic_printf_f64

example :
    (classifyCall .sysvAmd64 .externC false tyBitSetU32 [tyBitSetU32]).args = [.inReg (.gpr .rdi)] ∧
    (classifyCall .win64Msvc .externC false tyBitSetU32 [tyBitSetU32]).args = [.inReg (.gpr .rcx)] :=
  FermixFormal.AbiClassifier.witness_bitset_u32

example (target : TargetAbi) (linkage : LinkageKind)
    (isVariadic : Bool) (retTy : TypeLayout) (argTys : List TypeLayout) :
    (classifyCall target linkage isVariadic retTy argTys).toX86AbstractCallPlan.allRegsUsed.Nodup :=
  FermixFormal.AbiClassifier.classifyCall_x86_abstract_plan_nodup target linkage isVariadic retTy argTys

example (linkage : LinkageKind) (isVariadic : Bool)
    {ret1 ret2 : TypeLayout} {args1 args2 : List TypeLayout}
    (hret : AbiLayoutEquiv ret1 ret2) (hargs : ListRel AbiLayoutEquiv args1 args2) :
    classifyCall .sysvAmd64 linkage isVariadic ret1 args1 =
      classifyCall .sysvAmd64 linkage isVariadic ret2 args2 :=
  FermixFormal.AbiClassifier.classifyCall_sysv_layoutEquiv linkage isVariadic hret hargs

example (linkage : LinkageKind) (isVariadic : Bool)
    {ret1 ret2 : TypeLayout} {args1 args2 : List TypeLayout}
    (hret : AbiLayoutEquiv ret1 ret2) (hargs : ListRel AbiLayoutEquiv args1 args2) :
    classifyCall .win64Msvc linkage isVariadic ret1 args1 =
      classifyCall .win64Msvc linkage isVariadic ret2 args2 :=
  FermixFormal.AbiClassifier.classifyCall_win64_layoutEquiv linkage isVariadic hret hargs

example :
    AbiLayoutEquiv tyI128 tyPairVal ∧
    AbiLayoutEquiv tyU128 tyPairVal ∧
    classifyCall .sysvAmd64 .externC false tyI128 [tyU128] =
      classifyCall .sysvAmd64 .externC false tyPairVal [tyPairVal] ∧
    classifyCall .win64Msvc .externC false tyI128 [tyU128] =
      classifyCall .win64Msvc .externC false tyPairVal [tyPairVal] :=
  FermixFormal.AbiClassifier.i128_u128_layoutEquiv_pairVal

end SpecCheck.AbiClassifier

/-! ## `FermixFormal.AbiLayoutCore` (ISA-agnostic ABI layout & call-plan core lock) -/

namespace SpecCheck.AbiLayoutCore

open FermixFormal.AbiLayoutCore

example (size align : Nat) (h : 0 < align) :
    size ≤ alignedStride size align ∧
    alignedStride size align < size + align ∧
    align ∣ alignedStride size align :=
  FermixFormal.AbiLayoutCore.alignedStride_spec size align h

example (a : TypeLayout) : LayoutEquiv a a :=
  FermixFormal.AbiLayoutCore.layoutEquiv_refl a

example {a b : TypeLayout} (h : LayoutEquiv a b) : LayoutEquiv b a :=
  FermixFormal.AbiLayoutCore.layoutEquiv_symm h

example {a b c : TypeLayout} (hab : LayoutEquiv a b) (hbc : LayoutEquiv b c) : LayoutEquiv a c :=
  FermixFormal.AbiLayoutCore.layoutEquiv_trans hab hbc

example {a b : TypeLayout} (h : LayoutEquiv a b) : a.byteSize = b.byteSize :=
  FermixFormal.AbiLayoutCore.byteSize_eq_of_layoutEquiv h

end SpecCheck.AbiLayoutCore

-- =============================================================================
-- FermixFormal.X86IsaSubset (fermix#631 Phase 2 minimal x86-64 ISA subset)
-- =============================================================================

namespace SpecCheck.X86IsaSubset
open FermixFormal.X86IsaSubset

example (ins : X64Instr) (rest : List UInt8) :
    decodeInstr (encodeInstr ins ++ rest) = some (ins, rest) :=
  FermixFormal.X86IsaSubset.decodeInstr_encodeInstr ins rest

example {ins1 ins2 : X64Instr} (h : encodeInstr ins1 = encodeInstr ins2) :
    ins1 = ins2 :=
  FermixFormal.X86IsaSubset.encodeInstr_injective h

example (w r x b : Bool) :
    let byte := mkRex w r x b
    isRex byte = true ∧ rexW byte = w ∧ rexR byte = r ∧ rexX byte = x ∧ rexB byte = b :=
  FermixFormal.X86IsaSubset.rex_roundtrip w r x b

example (s : CpuState) (r : Reg64) :
    (stepInstr s (.xorRR r r)).regs r = 0 ∧ (stepInstr s (.xorRR r r)).zf = true :=
  FermixFormal.X86IsaSubset.xor_self_zeroes_reg s r

example (s : CpuState) (r : Reg64) :
    let s1 := stepInstr s (.pushR r)
    let s2 := stepInstr s1 (.popR r)
    s2.regs .rsp = s.regs .rsp ∧ s2.regs r = s.regs r :=
  FermixFormal.X86IsaSubset.push_pop_roundtrip s r

example (s : CpuState) (n : UInt32) :
    (stepInstr (stepInstr s (.subRspImm32 n)) (.addRspImm32 n)).regs .rsp = s.regs .rsp :=
  FermixFormal.X86IsaSubset.sub_add_rsp_roundtrip s n

example (s : CpuState) (n : UInt32)
    (hs : (s.regs .rsp).toNat % 16 = 0) (hn : n.toNat % 16 = 0) :
    ((stepInstr s (.subRspImm32 n)).regs .rsp).toNat % 16 = 0 :=
  FermixFormal.X86IsaSubset.sub_rsp_preserves_align16 s n hs hn

example : encodeInstr .ret = [0xC3] := FermixFormal.X86IsaSubset.enc_ret_anchor
example : encodeInstr .ud2 = [0x0F, 0x0B] := FermixFormal.X86IsaSubset.enc_ud2_anchor
example : encodeInstr .syscall = [0x0F, 0x05] := FermixFormal.X86IsaSubset.enc_syscall_anchor
example : encodeInstr (.movRR .rbp .rsp) = [0x48, 0x89, 0xE5] :=
  FermixFormal.X86IsaSubset.enc_mov_rbp_rsp_anchor

end SpecCheck.X86IsaSubset

-- =============================================================================
-- FermixFormal.VlaSimd (fermix#639 ADR-16 VLA SIMD active-lane bounds & equiv)
-- =============================================================================

namespace SpecCheck.VlaSimd
open FermixFormal.VlaSimd

example (vlenMax rem : Nat) : vsetvl vlenMax rem = min vlenMax rem := rfl

example (vlenMax : Nat) : vsetvl vlenMax 0 = 0 :=
  FermixFormal.VlaSimd.vsetvl_zero_right vlenMax

example {vlenMax rem : Nat} (hv : 0 < vlenMax) (hr : 0 < rem) :
    1 ≤ vsetvl vlenMax rem ∧ vsetvl vlenMax rem ≤ rem :=
  FermixFormal.VlaSimd.vsetvl_active_lane_bound hv hr

example {vlenMax n off rem i : Nat}
    (hslice : off + rem ≤ n) (hi : i < vsetvl vlenMax rem) :
    off + i < n :=
  FermixFormal.VlaSimd.vsetvl_active_lane_in_bounds hslice hi

example {vlenMax n off rem : Nat}
    (hv : 0 < vlenMax) (hslice : off + rem ≤ n) :
    (rem = 0 → vsetvl vlenMax rem = 0) ∧
    (0 < rem →
      1 ≤ vsetvl vlenMax rem ∧
      vsetvl vlenMax rem ≤ rem ∧
      (∀ i, i < vsetvl vlenMax rem → off + i < n) ∧
      (off + vsetvl vlenMax rem) + (rem - vsetvl vlenMax rem) ≤ n) :=
  FermixFormal.VlaSimd.vsetvl_zero_tail_invariant hv hslice

example {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax) (f : α → β) (xs : List α) :
    vlaMapLoop vlenMax hv f xs = xs.map f :=
  FermixFormal.VlaSimd.vlaMapLoop_eq_scalar vlenMax hv f xs

example {α β : Type} (w1 w2 : Nat) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (f : α → β) (xs : List α) :
    vlaMapLoop w1 hw1 f xs = vlaMapLoop w2 hw2 f xs :=
  FermixFormal.VlaSimd.vlaMapLoop_width_independent w1 w2 hw1 hw2 f xs

example {α β γ : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : α → β → γ) (xs : List α) (ys : List β) :
    vlaZipWithLoop vlenMax hv f xs ys = List.zipWith f xs ys :=
  FermixFormal.VlaSimd.vlaZipWithLoop_eq_scalar vlenMax hv f xs ys

example {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : β → α → β) (acc : β) (xs : List α) :
    vlaFoldLoop vlenMax hv f acc xs = xs.foldl f acc :=
  FermixFormal.VlaSimd.vlaFoldLoop_eq_scalar vlenMax hv f acc xs

example {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : α → β) (xs : List α) (off rem : Nat) (hslice : off + rem ≤ xs.length) :
    vlaSliceMap vlenMax hv f xs off rem hslice = ((xs.drop off).take rem).map f :=
  FermixFormal.VlaSimd.vlaSliceMap_eq_scalar vlenMax hv f xs off rem hslice

example :
    let xs : List (BitVec 32) := [1, 2, 3, 4, 5, 6, 7].map (BitVec.ofNat 32)
    let f : BitVec 32 → BitVec 32 := fun x => x * 3 + 1
    let expected := xs.map f
    vlaMapExec 1 f 7 xs = expected ∧
    vlaMapExec 3 f 7 xs = expected ∧
    vlaMapExec 4 f 7 xs = expected ∧
    vlaMapExec 8 f 7 xs = expected ∧
    vlaMapExec 16 f 7 xs = expected :=
  FermixFormal.VlaSimd.vla_map_width_equiv_witness

end SpecCheck.VlaSimd

-- =============================================================================
-- FermixFormal.VerifiedPipeline (connected E2E PipelineUnit & #139 upgrades)
-- =============================================================================

namespace SpecCheck.VerifiedPipeline

open FermixFormal
open FermixFormal.Interval
open FermixFormal.EmitLean
open FermixFormal.ResilientABI
open FermixFormal.MVS
open FermixFormal.Projection
open FermixFormal.FCoreV2
open FermixFormal.FCoreV2Lowering
open FermixFormal.C23Refinement
open FermixFormal.FCoreV2C23Bridge
open FermixFormal.FCoreV2TrappingAndShortCircuit
open FermixFormal.VerifiedPipeline

example (u : PipelineUnit) (fe : C23FullExpr) (v : Word) :
    UnitWellWired u →
    evalExprC23FullGuarded u.st.env fe = some v →
    ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
    ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
    evalExprC23Full true true u.st.env fe = .ok v ∧
    evalExprC23Full true true u.st.env fe ≠ .ub ∧
    (∃ ts', evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
      ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk) :=
  @FermixFormal.VerifiedPipeline.stmt_fcore_v2_pipeline_full_arith_e2e_sound u fe v

example :
    ∃ (u : PipelineUnit) (fe : C23FullExpr) (v : Word),
      UnitWellWired u ∧
      evalExprC23FullGuarded u.st.env fe = some v ∧
      ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
      ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
      evalExprC23Full true true u.st.env fe = .ok v ∧
      evalExprC23Full true true u.st.env fe ≠ .ub ∧
      (∃ ts', evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
        ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk) :=
  FermixFormal.VerifiedPipeline.stmt_fcore_v2_pipeline_full_arith_e2e_positive_witness

example :
    let env : ExprEnv := fun _ => 0#64
    let fe : C23FullExpr :=
      .trapBinop .sdiv (.const 0x8000000000000000#64) (.const 0xFFFFFFFFFFFFFFFF#64)
    evalExprC23FullGuarded env fe = none ∧
    evalExprC23Full true false env fe = .ub ∧
    evalExprC23Full true true env fe = .ok 0x8000000000000000#64 :=
  FermixFormal.VerifiedPipeline.stmt_fcore_v2_pipeline_full_arith_unguarded_div_ub_witness

example (u : PipelineUnit) (hw : UnitWellWired u) (val : Word) :
    (∃ ts',
      evalTargetProg u.proven (liftState u.st u.stk) (lowerV2Stmt u.body) = some ts' ∧
      ts'.lastBytes = u.payload ∧
      ts'.evalStack = u.stk) ∧
    (∃ v : Word,
      evalTargetProg u.proven (liftState u.st u.stk) (lowerExpr u.expr) =
        some { liftState u.st u.stk with evalStack := v :: u.stk } ∧
      evalExprC23 true u.st.env u.expr = .ok v ∧
      evalExprC23 true u.st.env u.expr ≠ .ub) ∧
    (evalC23MemcpyFixed u.src u.srcOff u.dst u.dstOff u.stOp.width u.ptrAddr
        (!u.stOp.flags.unalignedOk) (v2MemBoundsGuarded u.proven u.stOp.proofId u.stOp.flags)
        u.stOp.flags.overlapSafe ≠ .ub ∧
      (∀ op ∈ u.c23Fn.ops, C23StepSafe u.c23Fn.stackFrames op) ∧
      evalC23MemcpyFixed u.src u.srcOff u.dst u.dstOff u.ldOp.width u.ptrAddr
        (!u.ldOp.flags.unalignedOk) (v2MemBoundsGuarded u.proven u.ldOp.proofId u.ldOp.flags)
        u.ldOp.flags.overlapSafe ≠ .ub ∧
      ∀ op ∈ v2MemFlagsToC23Ops u.proven u.ldOp.width u.ldOp.proofId u.ldOp.flags u.oobTraps,
        C23StepSafe u.c23Fn.stackFrames op) ∧
    (∀ v2 : ResilientStructDef, v2.vwtMagic = fmx1Magic →
      lowerResilientToC23 u.resilientDef u.frame = lowerResilientToC23 v2 u.frame ∧
      u.frame ∈ u.c23Fn.stackFrames ∧
      evalC23StackRead u.frame true val = .ok val ∧
      evalC23StackRead u.frame true val ≠ .ub) ∧
    ("-std=c23" ∈ u.c23Witness.compilerFlags ∧
      "-fwrapv" ∈ u.c23Witness.compilerFlags ∧
      c23FunctionValid u.c23Fn ∧
      u.fnSig ∈ u.mod.fnSigs ∧
      u.fnSig.retTypeId < u.mod.types.length ∧
      u.fnSig.paramStart + u.fnSig.paramCount ≤ u.mod.params.length ∧
      ∀ t ∈ u.mod.types,
        t.flags.resilient = true →
        ∃ lay, u.mod.layouts[t.countOrLayoutId]? = some lay ∧ lay.kind = .opaqueVwt fmx1Magic) :=
  FermixFormal.VerifiedPipeline.fcore_v2_pipeline_e2e_sound u hw val

example : ∃ u : PipelineUnit, UnitWellWired u :=
  FermixFormal.VerifiedPipeline.pipeline_well_wired_concrete_witness

example :
    let e : Expr := .binop .add (.const 0x7FFFFFFFFFFFFFFF#64) (.const 1#64)
    let env : ExprEnv := fun _ => 0#64
    evalExprC23 false env e = .ub ∧
    evalExprC23 true env e = .ok (evalExpr env e) ∧
    evalExpr env e = 0x8000000000000000#64 :=
  FermixFormal.VerifiedPipeline.pipeline_missing_wrapv_ub_witness

example :
    let flags : MemFlags :=
      { checked := false, elidedExact := false, volatile := false,
        unalignedOk := true, overlapSafe := true }
    let proven : Nat → Bool := fun _ => false
    v2MemBoundsGuarded proven none flags = false ∧
    evalC23MemcpyFixed [1, 2, 3, 4] 0 [0, 0, 0, 0] 0 4 0
      (!flags.unalignedOk) (v2MemBoundsGuarded proven none flags) flags.overlapSafe = .ub :=
  FermixFormal.VerifiedPipeline.pipeline_missing_bounds_guard_rejected_witness

example :
    let flags : MemFlags :=
      { checked := true, elidedExact := false, volatile := false,
        unalignedOk := false, overlapSafe := true }
    (!flags.unalignedOk) = true ∧
    evalC23MemcpyFixed [1, 2, 3, 4] 0 [0, 0, 0, 0] 0 4 3
      (!flags.unalignedOk) true flags.overlapSafe = .ub :=
  FermixFormal.VerifiedPipeline.pipeline_unaligned_raw_deref_ub_witness

example {cert : CheckerCert} (hcert : CheckerCertValid cert)
    {ρ : VarId → I64} (henv : EnvSatisfies cert.ob.hyps ρ) :
    cert.ob.op.evalConcrete (ρ cert.ob.lhs) (ρ cert.ob.rhs) = true :=
  FermixFormal.VerifiedPipeline.emit_lean_interval_cert_sound hcert henv

example :
    let ob : ProofObligation :=
      { id := 1
      , schemaVersion := OBLIGATION_SCHEMA_VERSION
      , hyps := [⟨0, Interval.Interval.range 0 10⟩]
      , op := .lt
      , lhs := 0
      , rhs := 1 }
    let ρ : VarId → I64 := fun v => if v = 0 then BitVec.ofInt 64 5 else BitVec.ofInt 64 0
    EnvSatisfies ob.hyps ρ ∧
    ob.op.evalConcrete (ρ ob.lhs) (ρ ob.rhs) = false ∧
    ¬ ObligationHolds ob :=
  FermixFormal.VerifiedPipeline.emit_lean_missing_hyp_counterexample

example {v1 v2 : VWT} {clientFields : List FieldId}
    (hevo : ABICompatibleEvolution v1 v2 clientFields)
    {fid : FieldId} {off1 sz : Nat} {base : ByteBuf} {bs : List UInt8}
    (hmem : fid ∈ clientFields)
    (hoff1 : v1.fieldOffset fid = some off1)
    (hsz1 : v1.fieldSize fid = some sz)
    (hbsLen : bs.length = sz)
    (buf2 : ByteBuf)
    (hReloc : ∀ off2, v2.fieldOffset fid = some off2 →
      ∀ k < sz, buf2 (off2 + k) = writeBufBytes base off1 bs (off1 + k)) :
    ∃ off2,
      v2.fieldOffset fid = some off2 ∧
      off2 + sz ≤ v2.size ∧
      execVwtFieldRead v1 (writeBufBytes base off1 bs) fid = some bs ∧
      execVwtFieldRead v2 buf2 fid = some bs ∧
      (∀ fid' off2' sz',
        fid' ≠ fid →
        v2.fieldOffset fid' = some off2' →
        v2.fieldSize fid' = some sz' →
        off2 + sz ≤ off2' ∨ off2' + sz' ≤ off2) :=
  FermixFormal.VerifiedPipeline.vwt_evolution_byte_read_safe hevo hmem hoff1 hsz1 hbsLen buf2 hReloc

example {v : VWT} (hv : VWTValid v) (hd : v.hasDestructor = true) :
    ∃ sym,
      v.destroySymbol = some sym ∧
      execVwtDestroy v = .called sym ∧
      execVwtDestroy v ≠ .missingTrap :=
  FermixFormal.VerifiedPipeline.vwt_evolution_destroy_calls_sym hv hd

example :
    let badVwt : VWT := { exampleVWTv2 with hasDestructor := true, destroySymbol := none }
    execVwtDestroy badVwt = .missingTrap ∧ ¬ VWTValid badVwt :=
  FermixFormal.VerifiedPipeline.vwt_missing_destructor_fails_closed

example {p q : Place} {m : FermixFormal.ParamMode} (hex : CallArgsExclusive [⟨.inoutMode, p⟩, ⟨m, q⟩])
    (mem : PlaceMem) (val : Int) :
    Place.overlaps p q = false ∧
    writePlace mem p val q = mem q ∧
    writePlace mem p val p = val :=
  FermixFormal.VerifiedPipeline.mvs_exclusive_write_non_interference hex mem val

example :
    let x : Place := ⟨0, []⟩
    let mem : PlaceMem := fun _ => 1
    (¬ CallArgsExclusive [⟨.inoutMode, x⟩, ⟨.letMode, x⟩]) ∧
    writePlace mem x 99 x = 99 ∧
    writePlace mem x 99 x ≠ mem x :=
  FermixFormal.VerifiedPipeline.mvs_overlapping_write_interferes_witness

example {fs fs' : FullScopeState} {ops : List ScopeOp}
    (hlive : FullProjectionsLive fs)
    (htrace : execScopeTrace fs ops = some fs') :
    FullProjectionsLive fs' ∧
    ∀ owner ∈ fs'.scope.activeProjections,
      ∃ val, derefProjection fs' owner = .ok val ∧ derefProjection fs' owner ≠ .dangling :=
  FermixFormal.VerifiedPipeline.projection_trace_deref_live hlive htrace

example :
    let fs : FullScopeState :=
      { scope := { liveOwners := fun v => v == 0, activeProjections := [0] }
      , ownerMem := fun v => if v = 0 then some 42 else none }
    let badFs : FullScopeState :=
      { scope := { liveOwners := fun _ => false, activeProjections := [0] }
      , ownerMem := fun _ => none }
    stepFullScope fs (.dropOwner 0) = none ∧
    0 ∈ badFs.scope.activeProjections ∧
    derefProjection badFs 0 = .dangling :=
  FermixFormal.VerifiedPipeline.projection_drop_while_active_fails_witness

end SpecCheck.VerifiedPipeline

/-! ## Batch-2 `#139` & ADR-10 Proof-Queue Locks (`P0-7`, `P0-8`, `P1-5`) -/

namespace SpecCheck.Batch2Queue

open FermixFormal

example (args : List MVS.CallArg) (layout : MVS.PlaceLayout)
    (h : MVS.ConcreteHeap) (v : MVS.HeapVal)
    (i j : Nat) (hi : i < args.length) (hj : j < args.length) :
    MVS.CallArgsExclusive args →
    MVS.LayoutSeparatesDisjoint layout →
    i ≠ j →
    (args[i].mode = .inoutMode ∨ args[j].mode = .inoutMode) →
    let ai := layout args[i].place
    let aj := layout args[j].place
    ai ≠ aj ∧
    MVS.writeHeapAddr h ai v aj = h aj ∧
    MVS.writeHeapAddr h ai v ai = v :=
  @MVS.stmt_mvs_exclusivity_heap_semantics_sound args layout h v i j hi hj

example :
    ∃ (args : List MVS.CallArg) (layout : MVS.PlaceLayout)
      (h : MVS.ConcreteHeap) (v : MVS.HeapVal),
      MVS.CallArgsExclusive args ∧
      MVS.LayoutSeparatesDisjoint layout ∧
      args.length = 2 ∧
      (∃ (h0 : 0 < args.length) (h1 : 1 < args.length),
        layout args[0].place ≠ layout args[1].place ∧
        MVS.writeHeapAddr h (layout args[0].place) v (layout args[1].place) =
          h (layout args[1].place)) :=
  MVS.stmt_mvs_exclusivity_heap_semantics_pos_witness

example :
    ∃ (p : MVS.Place) (layout : MVS.PlaceLayout)
      (h : MVS.ConcreteHeap) (v1 v2 : MVS.HeapVal),
      let args : List MVS.CallArg := [⟨.inoutMode, p⟩, ⟨.inoutMode, p⟩]
      ¬ MVS.CallArgsExclusive args ∧
      v1 ≠ v2 ∧
      MVS.writeHeapAddr (MVS.writeHeapAddr h (layout p) v1) (layout p) v2 (layout p) ≠ v1 :=
  MVS.stmt_mvs_exclusivity_heap_semantics_neg_witness

example (st st' : Projection.HeapProjState) (trace : List Projection.HeapProjOp) :
    Projection.HeapProjLive st →
    Projection.execHeapProjTrace st trace = some st' →
    Projection.HeapProjLive st' ∧
    (∀ owner ∈ st'.scope.activeProjections,
      ∃ blk : Projection.AllocBlock, st'.heap owner = some blk ∧ blk.live = true ∧
        Projection.accessHeapProj st' owner 0 = .ok blk.base ∧
        Projection.accessHeapProj st' owner 0 ≠ .danglingFault) :=
  @Projection.stmt_projection_heap_liveness_sound st st' trace

example :
    let st0 : Projection.HeapProjState :=
      { scope := { liveOwners := fun _ => false, activeProjections := [] }, heap := fun _ => none }
    ∃ st1 st2 : Projection.HeapProjState,
      Projection.execHeapProjTrace st0 [.alloc 0 1024 16, .enterProj 0, .readProj 0 8] = some st1 ∧
      Projection.accessHeapProj st1 0 8 = .ok 1032 ∧
      Projection.execHeapProjTrace st1 [.exitProj 0, .freeOwner 0] = some st2 :=
  Projection.stmt_projection_heap_liveness_pos_witness

example :
    let stLive : Projection.HeapProjState :=
      { scope := { liveOwners := fun v => v == 0, activeProjections := [0] }
      , heap := fun v => if v = 0 then some ⟨1024, 16, true⟩ else none }
    let stFreed : Projection.HeapProjState :=
      { scope := stLive.scope, heap := fun _ => none }
    Projection.stepHeapProj stLive (.freeOwner 0) = none ∧
    Projection.stepHeapProj stLive (.reallocOwner 0 2048 32) = none ∧
    Projection.accessHeapProj stFreed 0 0 = .danglingFault :=
  Projection.stmt_projection_heap_liveness_neg_witness

example (nodes : List DagArena.DagNode) (a' : DagArena.DagArena) :
    DagArena.execMonotoneAppends DagArena.DagArena.empty nodes = some a' →
    a'.TopoOrdered ∧
    a'.Acyclic ∧
    (∀ h node c, a'.get? h = some node → c ∈ node.children → c < a'.nodes.length) :=
  @DagArena.stmt_adr10_flat_arena_dag_acyclic_and_bounds_sound nodes a'

example :
    let raw : List DagArena.Flat4I64Node := [
      ⟨1, 10, -1, -1⟩,
      ⟨1, 20, -1, -1⟩,
      ⟨2, 0, 0, 1⟩,
      ⟨3, 0, 2, 0⟩
    ]
    ∃ a' : DagArena.DagArena,
      DagArena.execMonotoneAppends DagArena.DagArena.empty (raw.map DagArena.Flat4I64Node.toDagNode) = some a' ∧
      a'.nodes.length = 4 ∧
      a'.TopoOrdered ∧
      a'.Acyclic :=
  DagArena.stmt_adr10_flat_arena_dag_acyclic_and_bounds_pos_witness

example :
    let selfLoopNode : DagArena.DagNode := { tag := 1, payload := 0, children := [0] }
    let fwdEdgeNode : DagArena.DagNode := { tag := 1, payload := 0, children := [1] }
    let badSelfLoopArena : DagArena.DagArena := ⟨[selfLoopNode]⟩
    let badFwdArena : DagArena.DagArena := ⟨[fwdEdgeNode]⟩
    DagArena.monotoneAppendStep DagArena.DagArena.empty selfLoopNode = none ∧
    DagArena.monotoneAppendStep DagArena.DagArena.empty fwdEdgeNode = none ∧
    ¬ badSelfLoopArena.TopoOrdered ∧
    ¬ badSelfLoopArena.Acyclic ∧
    ¬ badFwdArena.TopoOrdered :=
  DagArena.stmt_adr10_flat_arena_dag_acyclic_and_bounds_neg_witness

end SpecCheck.Batch2Queue

/-! ## Batch-2 Proof-Queue Locks (`P0-5`, `P0-6`, `P1-4`) -/

namespace SpecCheck.Batch2QueueRest

open FermixFormal

example (u : VerifiedPipeline.PipelineUnit) (s : FCoreBCE.Slice Interval.I64)
    (prog : VerifiedPipeline.PipeCtrlStmt) :
    VerifiedPipeline.UnitWellWired u →
    VerifiedPipeline.WhereRequiresBounded s.slen prog →
    ("-std=c23" ∈ u.c23Witness.compilerFlags) ∧
    ("-fwrapv" ∈ u.c23Witness.compilerFlags) ∧
    VerifiedPipeline.evalPipeCtrlChecked s prog = .ok (VerifiedPipeline.evalPipeCtrlBce s prog) ∧
    VerifiedPipeline.evalPipeCtrlChecked s prog ≠ .oobTrap ∧
    (∃ ts', FCoreV2Lowering.evalTargetProg u.proven
        (FCoreV2Lowering.liftState u.st u.stk) (FCoreV2Lowering.lowerV2Stmt u.body) = some ts' ∧
      ts'.lastBytes = u.payload ∧ ts'.evalStack = u.stk) :=
  @VerifiedPipeline.stmt_fcore_v2_pipeline_stmt_bce_e2e_sound u s prog

example :
    ∃ (u : VerifiedPipeline.PipelineUnit) (s : FCoreBCE.Slice Interval.I64)
      (prog : VerifiedPipeline.PipeCtrlStmt),
      (∃ c t e, prog = .ite c t e ∨ ∃ k b, prog = .whileLoop k b ∨
        prog = .seq (.ite c t e) (.whileLoop k b)) ∧
      VerifiedPipeline.UnitWellWired u ∧
      VerifiedPipeline.WhereRequiresBounded s.slen prog ∧
      VerifiedPipeline.evalPipeCtrlChecked s prog = .ok (VerifiedPipeline.evalPipeCtrlBce s prog) ∧
      VerifiedPipeline.evalPipeCtrlChecked s prog ≠ .oobTrap :=
  VerifiedPipeline.stmt_fcore_v2_pipeline_stmt_bce_e2e_pos_witness

example :
    ∃ (s : FCoreBCE.Slice Interval.I64) (prog : VerifiedPipeline.PipeCtrlStmt),
      ¬ VerifiedPipeline.WhereRequiresBounded s.slen prog ∧
      VerifiedPipeline.evalPipeCtrlChecked s prog = .oobTrap :=
  VerifiedPipeline.stmt_fcore_v2_pipeline_stmt_bce_e2e_neg_witness

example (ops : List VerifiedDropBceLowering.ErrDeferOp)
    (exit : VerifiedDropBceLowering.ScopeExitKind) :
    let stk := VerifiedDropBceLowering.buildUnwindStack ops []
    let trace := VerifiedDropBceLowering.unwindErrDeferStack exit stk
    (stk.map VerifiedDropBceLowering.StackEntry.id).Nodup →
    (exit = .failExit ∨ exit = .cancelExit) →
    trace.map VerifiedDropBceLowering.CleanupEvent.id =
      VerifiedDropBceLowering.expectedLifoIds exit stk ∧
    VerifiedDropBceLowering.ZeroLeaks stk trace ∧
    VerifiedDropBceLowering.ZeroDoubleDrops trace :=
  @VerifiedDropBceLowering.stmt_fcore_v2_errdefer_lifo_cancel_e2e_sound ops exit

example :
    let ops : List VerifiedDropBceLowering.ErrDeferOp := [.acquire 0, .regErrDefer 1, .acquire 2]
    let stk := VerifiedDropBceLowering.buildUnwindStack ops []
    (stk.map VerifiedDropBceLowering.StackEntry.id).Nodup ∧
    (VerifiedDropBceLowering.unwindErrDeferStack .failExit stk = [.evDrop 2, .evErrDefer 1, .evDrop 0]) ∧
    (VerifiedDropBceLowering.unwindErrDeferStack .cancelExit stk = [.evDrop 2, .evErrDefer 1, .evDrop 0]) ∧
    VerifiedDropBceLowering.ZeroLeaks stk (VerifiedDropBceLowering.unwindErrDeferStack .failExit stk) ∧
    VerifiedDropBceLowering.ZeroDoubleDrops (VerifiedDropBceLowering.unwindErrDeferStack .failExit stk) :=
  VerifiedDropBceLowering.stmt_fcore_v2_errdefer_lifo_cancel_e2e_pos_witness

example :
    let ops : List VerifiedDropBceLowering.ErrDeferOp := [.acquire 0, .regErrDefer 1, .acquire 2]
    let stk := VerifiedDropBceLowering.buildUnwindStack ops []
    let leakedTrace : List VerifiedDropBceLowering.CleanupEvent := [.evDrop 2, .evErrDefer 1]
    let doubleDropTrace : List VerifiedDropBceLowering.CleanupEvent :=
      [.evDrop 2, .evErrDefer 1, .evDrop 0, .evDrop 0]
    ¬ VerifiedDropBceLowering.ZeroLeaks stk leakedTrace ∧
    ¬ VerifiedDropBceLowering.ZeroDoubleDrops doubleDropTrace :=
  VerifiedDropBceLowering.stmt_fcore_v2_errdefer_lifo_cancel_e2e_neg_witness

example (v1 v2 : ResilientABI.VWT) (clientFields : List FieldId)
    (buf : VerifiedPipeline.ByteBuf) (fid : FieldId) (sz : Nat) :
    ResilientABI.ABICompatibleEvolution v1 v2 clientFields →
    VerifiedPipeline.VwtFieldsAligned v2 →
    fid ∈ clientFields →
    v1.fieldSize fid = some sz →
    (∃ off2 bs,
      v2.fieldOffset fid = some off2 ∧
      v2.fieldSize fid = some sz ∧
      off2 + sz ≤ v2.size ∧
      (0 < sz → off2 % (Nat.min v2.align sz) = 0) ∧
      VerifiedPipeline.execVwtFieldRead v2 buf fid = some bs ∧
      bs.length = sz) ∧
    (v2.hasDestructor = true →
      ∃ sym, v2.destroySymbol = some sym ∧ VerifiedPipeline.execVwtDestroy v2 = .called sym) :=
  @VerifiedPipeline.stmt_resilient_vwt_layout_dispatch_sound v1 v2 clientFields buf fid sz

example :
    ResilientABI.ABICompatibleEvolution ResilientABI.exampleVWTv1 ResilientABI.exampleVWTv2 [0, 1] ∧
    VerifiedPipeline.VwtFieldsAligned ResilientABI.exampleVWTv2 ∧
    ResilientABI.exampleVWTv1.fieldOffset 0 = some 0 ∧
    ResilientABI.exampleVWTv2.fieldOffset 0 = some 16 ∧
    VerifiedPipeline.execVwtDestroy ResilientABI.exampleVWTv2 = .called 1001 :=
  VerifiedPipeline.stmt_resilient_vwt_layout_dispatch_pos_witness

example :
    ResilientABI.exampleVWTv1.fieldOffset 0 = some 0 ∧
    ResilientABI.exampleVWTv2.fieldOffset 1 = some 0 ∧
    ResilientABI.exampleVWTv2.fieldOffset 0 ≠ ResilientABI.exampleVWTv1.fieldOffset 0 ∧
    (21 : Nat) + 8 > ResilientABI.exampleVWTv2.size ∧
    (5 : Nat) % Nat.min ResilientABI.exampleVWTv2.align 8 ≠ 0 :=
  VerifiedPipeline.stmt_resilient_vwt_layout_dispatch_neg_witness

end SpecCheck.Batch2QueueRest
