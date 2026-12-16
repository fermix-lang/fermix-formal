/-!
# `FermixFormal.FCoreV2` — F-Core v2 Four-Table Schema & Operational Semantics (`fermix#167`)

Pure-kernel Lean 4 formalization of the F-Core v2 canonical four-table IR schema
(`types`/`layouts`, `fn_sigs`/`params`, explicit `Expr`/`Load`/`Store`, and `globals`/`data_blob`)
aligned with `docs/specs/FCORE_V2_SIMD_DESIGN_DRAFT.md`:

1. **Table 1 — Types & Layouts (`TypeEntry`, `LayoutKind`, `FieldLayout`)**:
   - Concrete `frozen` struct layouts with deterministic `alignUp` offset computation and
     `stride = alignUp size maxAlign`.
   - Opaque VWT layouts (`LayoutKind.opaqueVwt fmx1Magic`) for `resilient struct` types governed
     by the `"FMX1"` (`0x464D5831`) runtime Value Witness Table.
2. **Table 2 — Function Signatures (`FnSigEntry`, `ParamEntry`, `EffMask`, `AbiFlags`)**:
   - Dense arena slice parameters, explicit effect bitmask (including `avx2`), and C/resilient ABI
     flags.
3. **Table 3 — Explicit `Expr` / `Load` / `Store` Operational Semantics**:
   - Deterministic pure `BitVec 64` expression evaluation (`evalExpr`) independent of memory.
   - Explicit byte-addressed `ByteMem := Nat → BitVec 8` with `LoadOp` and `StoreOp` carrying
     explicit BCE `proofId` and `MemFlags`, proving load-store round-trip and disjoint-interval
     non-interference.
4. **Table 4 — Global Data (`GlobalEntry`, `FCoreV2Module`)**:
   - Flat byte arena `dataBlob` with structural validity checking (`ModuleValid`).
5. **`E6002` SIMD ABI Boundary Prohibition (`simd_byval_abi_rejected_e6002`)**:
   - Formal witness that passing or returning `Simd[T, N]` (`TyKind.vector`) by value across
     `@export("C")` / `extern "C"` or inside a `resilient struct` violates the `"FMX1"` ABI
     boundary with diagnostic code `E6002`.
-/

namespace FermixFormal.FCoreV2

/-! ## 1. Table 1 — Types & Layouts (`types`, `layouts`) -/

/-- Exact 64-bit two's-complement scalar value for F-Core v2 expressions. -/
abbrev Word := BitVec 64

/-- Exact 8-bit byte value for F-Core v2 memory and `data_blob`. -/
abbrev Byte := BitVec 8

/-- `"FMX1"` ABI magic constant (`0x464D5831`). -/
def fmx1Magic : Nat := 0x464D5831

/-- Diagnostic code `E6002` (SIMD by-value ABI boundary violation). -/
def e6002Code : Nat := 6002

/-- F-Core v2 type kind vocabulary (`TY_PRIM` .. `TY_VECTOR`). -/
inductive TyKind where
  | prim
  | array
  | slice
  | ptr
  | enum
  | struct
  | vector
  deriving DecidableEq, Repr

/-- F-Core v2 type flag bits (`TY_FLAG_*`). -/
structure TyFlags where
  frozen : Bool := false
  resilient : Bool := false
  packed : Bool := false
  fallibleErr : Bool := false
  deriving DecidableEq, Repr

/-- Entry in Table 1 (`types[id]`). -/
structure TypeEntry where
  kind : TyKind
  elemOrFieldStart : Nat
  countOrLayoutId : Nat
  flags : TyFlags
  deriving DecidableEq, Repr

/-- Input specification for a struct field prior to layout computation. -/
structure FieldSpec where
  fieldId : Nat
  size : Nat
  align : Nat
  deriving DecidableEq, Repr

/-- Computed concrete layout record for a single struct field. -/
structure FieldLayout where
  fieldId : Nat
  offset : Nat
  size : Nat
  align : Nat
  deriving DecidableEq, Repr

/-- Layout representation in Table 1 (`layouts[layout_id]`):
either a statically known `concrete` layout (for `frozen`/primitive types) or
`opaqueVwt` (`LAYOUT_OPAQUE_VWT = -1`) governed by the runtime `"FMX1"` VWT. -/
inductive LayoutKind where
  | concrete (size align stride : Nat) (fields : List FieldLayout)
  | opaqueVwt (vwtMagic : Nat)
  deriving DecidableEq, Repr

/-- Entry in Table 1 (`layouts[layout_id]`). -/
structure LayoutEntry where
  kind : LayoutKind
  deriving DecidableEq, Repr

/-- Round `n` up to the next multiple of `a` (identity when `a = 0`). -/
def alignUp (n a : Nat) : Nat :=
  if a = 0 then n else ((n + a - 1) / a) * a

theorem alignUp_dvd (n a : Nat) (ha : 0 < a) : a ∣ alignUp n a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [alignUp, hne]
  exact Nat.dvd_mul_left a ((n + a - 1) / a)

theorem alignUp_ge (n a : Nat) (ha : 0 < a) : n ≤ alignUp n a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [alignUp, hne]
  have hmod : (n + a - 1) % a < a := Nat.mod_lt (n + a - 1) ha
  have hdiv : a * ((n + a - 1) / a) + (n + a - 1) % a = n + a - 1 := Nat.div_add_mod (n + a - 1) a
  have hmul : ((n + a - 1) / a) * a = a * ((n + a - 1) / a) := Nat.mul_comm _ _
  omega

theorem alignUp_lt (n a : Nat) (ha : 0 < a) : alignUp n a < n + a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [alignUp, hne]
  have hdiv : a * ((n + a - 1) / a) + (n + a - 1) % a = n + a - 1 := Nat.div_add_mod (n + a - 1) a
  have hmul : ((n + a - 1) / a) * a = a * ((n + a - 1) / a) := Nat.mul_comm _ _
  omega

/-- Compute the maximum alignment over a list of field specs (floor 1). -/
def maxFieldAlign : List FieldSpec → Nat
  | [] => 1
  | f :: fs => Nat.max f.align (maxFieldAlign fs)

theorem maxFieldAlign_pos (specs : List FieldSpec) : 0 < maxFieldAlign specs := by
  induction specs with
  | nil => simp [maxFieldAlign]
  | cons f fs ih =>
    simp only [maxFieldAlign]
    exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)

/-- Sequentially place concrete `frozen` struct fields starting at byte cursor `cur`. -/
def placeFrozenFields (cur : Nat) : List FieldSpec → List FieldLayout × Nat
  | [] => ([], cur)
  | f :: fs =>
    let off := alignUp cur f.align
    let nextCur := off + f.size
    let (rest, finalSize) := placeFrozenFields nextCur fs
    (⟨f.fieldId, off, f.size, f.align⟩ :: rest, finalSize)

/-- Construct the canonical concrete `LayoutKind` for a `frozen` struct. -/
def buildFrozenLayout (specs : List FieldSpec) : LayoutKind :=
  let (fields, rawSize) := placeFrozenFields 0 specs
  let maxA := maxFieldAlign specs
  let stride := alignUp rawSize maxA
  .concrete rawSize maxA stride fields

/-- Two half-open byte intervals `[o1, o1 + s1)` and `[o2, o2 + s2)` are disjoint. -/
def ByteIntervalsDisjoint (o1 s1 o2 s2 : Nat) : Prop :=
  o1 + s1 ≤ o2 ∨ o2 + s2 ≤ o1

/-- Every field specification has a strictly positive alignment. -/
def AllAlignPos (specs : List FieldSpec) : Prop :=
  ∀ f ∈ specs, 0 < f.align

private theorem placeFrozenFields_mono (cur : Nat) (specs : List FieldSpec)
    (hpos : AllAlignPos specs) :
    cur ≤ (placeFrozenFields cur specs).2 := by
  induction specs generalizing cur with
  | nil => simp [placeFrozenFields]
  | cons f fs ih =>
    have hf : 0 < f.align := hpos f (by simp)
    have hfs : AllAlignPos fs := fun g hg => hpos g (by simp [hg])
    simp only [placeFrozenFields]
    have h1 : cur ≤ alignUp cur f.align := alignUp_ge cur f.align hf
    have h2 : alignUp cur f.align + f.size ≤ (placeFrozenFields (alignUp cur f.align + f.size) fs).2 :=
      ih (alignUp cur f.align + f.size) hfs
    omega

private theorem placeFrozenFields_bounds_and_aligned (cur : Nat) (specs : List FieldSpec)
    (hpos : AllAlignPos specs) :
    ∀ fl ∈ (placeFrozenFields cur specs).1,
      0 < fl.align ∧ fl.align ∣ fl.offset ∧
      cur ≤ fl.offset ∧ fl.offset + fl.size ≤ (placeFrozenFields cur specs).2 := by
  induction specs generalizing cur with
  | nil =>
    intro fl hmem
    simp [placeFrozenFields] at hmem
  | cons f fs ih =>
    have hf : 0 < f.align := hpos f (by simp)
    have hfs : AllAlignPos fs := fun g hg => hpos g (by simp [hg])
    intro fl hmem
    simp only [placeFrozenFields, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | hrest
    · refine ⟨hf, alignUp_dvd cur f.align hf, alignUp_ge cur f.align hf, ?_⟩
      exact placeFrozenFields_mono (alignUp cur f.align + f.size) fs hfs
    · have hih := ih (alignUp cur f.align + f.size) hfs fl hrest
      have hge := alignUp_ge cur f.align hf
      refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2⟩
      omega

private theorem placeFrozenFields_ordered_disjoint (cur : Nat) (specs : List FieldSpec)
    (hpos : AllAlignPos specs) :
    ∀ (i j : Nat) (hi : i < (placeFrozenFields cur specs).1.length)
      (hj : j < (placeFrozenFields cur specs).1.length),
      i < j →
      (placeFrozenFields cur specs).1[i].offset + (placeFrozenFields cur specs).1[i].size ≤
        (placeFrozenFields cur specs).1[j].offset := by
  induction specs generalizing cur with
  | nil =>
    intro i j hi _ _
    simp [placeFrozenFields] at hi
  | cons f fs ih =>
    have hfs : AllAlignPos fs := fun g hg => hpos g (by simp [hg])
    intro i j hi hj hij
    simp only [placeFrozenFields] at hi hj ⊢
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < (placeFrozenFields (alignUp cur f.align + f.size) fs).1.length :=
          Nat.lt_of_succ_lt_succ hj
        have hmem : (placeFrozenFields (alignUp cur f.align + f.size) fs).1[j'] ∈
            (placeFrozenFields (alignUp cur f.align + f.size) fs).1 :=
          List.getElem_mem hj'
        have hbd := placeFrozenFields_bounds_and_aligned (alignUp cur f.align + f.size) fs hfs _ hmem
        exact hbd.2.2.1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hi' : i' < (placeFrozenFields (alignUp cur f.align + f.size) fs).1.length :=
          Nat.lt_of_succ_lt_succ hi
        have hj' : j' < (placeFrozenFields (alignUp cur f.align + f.size) fs).1.length :=
          Nat.lt_of_succ_lt_succ hj
        exact ih (alignUp cur f.align + f.size) hfs i' j' hi' hj' (by omega)

/-- **Frozen Layout Soundness**: For any `frozen` struct with positive field alignments,
`buildFrozenLayout` produces concrete fields that are aligned (`fl.align ∣ fl.offset`),
pairwise disjoint, and contained within `[0, size)`, with `size ≤ stride < size + align`
and `align ∣ stride`. -/
theorem frozen_layout_fields_disjoint_and_aligned (specs : List FieldSpec)
    (hpos : AllAlignPos specs) :
    let raw := placeFrozenFields 0 specs
    let fields := raw.1
    let size := raw.2
    let align := maxFieldAlign specs
    let stride := alignUp size align
    buildFrozenLayout specs = .concrete size align stride fields ∧
    (0 < align ∧ align ∣ stride ∧ size ≤ stride ∧ stride < size + align) ∧
    (∀ fl ∈ fields, 0 < fl.align ∧ fl.align ∣ fl.offset ∧ fl.offset + fl.size ≤ size) ∧
    (∀ (i j : Nat) (hi : i < fields.length) (hj : j < fields.length),
      i ≠ j → ByteIntervalsDisjoint fields[i].offset fields[i].size fields[j].offset fields[j].size) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have ha : 0 < maxFieldAlign specs := maxFieldAlign_pos specs
    exact ⟨ha, alignUp_dvd _ _ ha, alignUp_ge _ _ ha, alignUp_lt _ _ ha⟩
  · intro fl hfl
    have hb := placeFrozenFields_bounds_and_aligned 0 specs hpos fl hfl
    exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
  · intro i j hi hj hne
    by_cases hlt : i < j
    · left
      exact placeFrozenFields_ordered_disjoint 0 specs hpos i j hi hj hlt
    · right
      have hgt : j < i := by omega
      exact placeFrozenFields_ordered_disjoint 0 specs hpos j i hj hi hgt

/-! ## 2. Resilient Struct `LAYOUT_OPAQUE_VWT` Invariance -/

/-- Definition-side representation of a `resilient struct` with private internal fields. -/
structure ResilientStructDef where
  vwtMagic : Nat
  privateFields : List FieldSpec
  deriving DecidableEq, Repr

/-- Caller-visible ABI handle contract for a `resilient struct` (fixed opaque pointer + VWT). -/
structure ResilientHandleContract where
  vwtMagic : Nat
  handleSize : Nat
  handleAlign : Nat
  layout : LayoutKind
  deriving DecidableEq, Repr

/-- Caller-visible F-Core v2 layout for a `resilient struct`: always `LAYOUT_OPAQUE_VWT`. -/
def resilientCallerLayout (d : ResilientStructDef) : LayoutKind :=
  .opaqueVwt d.vwtMagic

/-- Whether a `LayoutKind` exposes static concrete field offsets to callers. -/
def exposesInternalOffsets : LayoutKind → Bool
  | .concrete _ _ _ _ => true
  | .opaqueVwt _ => false

/-- Caller-visible handle contract for a `resilient struct` on LP64 (pointer + VWT pointer = 16B, align 8B). -/
def resilientHandleContract (d : ResilientStructDef) : ResilientHandleContract :=
  { vwtMagic := d.vwtMagic
  , handleSize := 16
  , handleAlign := 8
  , layout := resilientCallerLayout d }

/-- **Opaque VWT Hides Internal Offsets**: Under `LAYOUT_OPAQUE_VWT`, caller-visible layout
never exposes static internal field offsets and is completely invariant to changing, adding,
or reordering `privateFields`. -/
theorem opaque_vwt_hides_internal_offsets (d1 d2 : ResilientStructDef)
    (hmagic : d1.vwtMagic = d2.vwtMagic) :
    exposesInternalOffsets (resilientCallerLayout d1) = false ∧
    resilientCallerLayout d1 = resilientCallerLayout d2 := by
  simp [resilientCallerLayout, exposesInternalOffsets, hmagic]

/-- **Resilient Layout Evolution Preserves Handle**: Evolving a `resilient struct` across
versions (reordering fields, appending private fields, changing internal alignments) while
preserving the `"FMX1"` VWT magic leaves the caller-visible handle contract bit-for-bit identical. -/
theorem resilient_layout_evolution_preserves_handle (v1 v2 : ResilientStructDef)
    (hm1 : v1.vwtMagic = fmx1Magic) (hm2 : v2.vwtMagic = fmx1Magic) :
    resilientHandleContract v1 = resilientHandleContract v2 ∧
    (resilientHandleContract v1).layout = .opaqueVwt fmx1Magic := by
  simp [resilientHandleContract, resilientCallerLayout, hm1, hm2]

/-! ## 3. Table 2 — Function Signatures & `E6002` SIMD ABI Prohibition -/

/-- Parameter passing mode matching `SPEC.md` `ParamMode`. -/
inductive ParamMode where
  | letMode
  | inMode
  | inoutMode
  | sinkMode
  | comptimeMode
  deriving DecidableEq, Repr

/-- Entry in Table 2 (`params[i]`). -/
structure ParamEntry where
  typeId : Nat
  mode : ParamMode
  nameId : Nat
  deriving DecidableEq, Repr

/-- Effect bitmask vocabulary (v1 + v2 `EFF_AVX2`). -/
structure EffMask where
  mem : Bool := false
  asm : Bool := false
  ffi : Bool := false
  io : Bool := false
  alloc : Bool := false
  spawn : Bool := false
  avx2 : Bool := false
  deriving DecidableEq, Repr

/-- Function ABI flags (`FN_FLAG_*`). -/
structure AbiFlags where
  exportC : Bool := false
  isPub : Bool := false
  externC : Bool := false
  resilientVwt : Bool := false
  deriving DecidableEq, Repr

/-- Entry in Table 2 (`fn_sigs[fn_id]`). -/
structure FnSigEntry where
  nameId : Nat
  retTypeId : Nat
  paramStart : Nat
  paramCount : Nat
  errTypeId : Option Nat
  effMask : EffMask
  abiFlags : AbiFlags
  deriving DecidableEq, Repr

/-- ABI boundary validation outcome. -/
inductive AbiCheckResult where
  | ok
  | err (code : Nat)
  deriving DecidableEq, Repr

/-- Whether a type ID in `types` is a `Simd[T, N]` (`TY_VECTOR`). -/
def isSimdType (types : List TypeEntry) (tid : Nat) : Bool :=
  match types[tid]? with
  | some t => t.kind == .vector
  | none => false

/-- Whether a parameter mode passes the value by value across the ABI boundary. -/
def isByValParamMode : ParamMode → Bool
  | .letMode => true
  | .sinkMode => true
  | .inMode => false
  | .inoutMode => false
  | .comptimeMode => false

/-- Slice `params[start .. start + count)`. -/
def sliceParams (params : List ParamEntry) (start count : Nat) : List ParamEntry :=
  (params.drop start).take count

/-- Check whether any parameter in `ps` is a by-value `Simd[T, N]`. -/
def hasByValSimdParam (types : List TypeEntry) (ps : List ParamEntry) : Bool :=
  ps.any (fun p => isByValParamMode p.mode && isSimdType types p.typeId)

/-- Check `@export("C")` / `extern "C"` function signature against `E6002`. -/
def checkFnSimdAbi (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry) :
    AbiCheckResult :=
  if sig.abiFlags.exportC || sig.abiFlags.externC then
    let ps := sliceParams params sig.paramStart sig.paramCount
    if isSimdType types sig.retTypeId || hasByValSimdParam types ps then
      .err e6002Code
    else
      .ok
  else
    .ok

/-- Check whether a `resilient struct` field violates `E6002` by embedding `Simd[T, N]` by value. -/
def checkResilientFieldSimdAbi (types : List TypeEntry) (parentFlags : TyFlags)
    (fieldTypeId : Nat) : AbiCheckResult :=
  if parentFlags.resilient && isSimdType types fieldTypeId then
    .err e6002Code
  else
    .ok

/-- Returning `Simd[T, N]` by value from `@export("C")` or `extern "C"` is rejected with `E6002`. -/
theorem simd_byval_ret_export_c_rejected_e6002
    (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry)
    (hc : sig.abiFlags.exportC = true ∨ sig.abiFlags.externC = true)
    (hret : isSimdType types sig.retTypeId = true) :
    checkFnSimdAbi types params sig = .err e6002Code := by
  have hce : (sig.abiFlags.exportC || sig.abiFlags.externC) = true := by
    cases hc with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [checkFnSimdAbi, hce, hret]

/-- Passing `Simd[T, N]` by value to `@export("C")` or `extern "C"` is rejected with `E6002`. -/
theorem simd_byval_param_export_c_rejected_e6002
    (types : List TypeEntry) (params : List ParamEntry) (sig : FnSigEntry)
    (hc : sig.abiFlags.exportC = true ∨ sig.abiFlags.externC = true)
    (hp : hasByValSimdParam types (sliceParams params sig.paramStart sig.paramCount) = true) :
    checkFnSimdAbi types params sig = .err e6002Code := by
  have hce : (sig.abiFlags.exportC || sig.abiFlags.externC) = true := by
    cases hc with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [checkFnSimdAbi, hce, hp]

/-- Embedding `Simd[T, N]` by value inside a `resilient struct` is rejected with `E6002`. -/
theorem simd_in_resilient_struct_rejected_e6002
    (types : List TypeEntry) (parentFlags : TyFlags) (fieldTypeId : Nat)
    (hres : parentFlags.resilient = true)
    (hsimd : isSimdType types fieldTypeId = true) :
    checkResilientFieldSimdAbi types parentFlags fieldTypeId = .err e6002Code := by
  simp [checkResilientFieldSimdAbi, hres, hsimd]

/-- **Combined `E6002` Rejection Witness**: Concrete kernel-checked witnesses demonstrating that
(1) `@export("C")` taking `Simd[i32, 4]` by value (`letMode`) is rejected with `E6002`,
(2) `resilient struct` embedding `Simd[i32, 4]` is rejected with `E6002`, and
(3) `@export("C")` borrowing `Simd[i32, 4]` via `inMode` / `inoutMode` is permitted (`.ok`). -/
theorem simd_byval_abi_rejected_e6002 :
    let types : List TypeEntry :=
      [ ⟨.prim, 0, 0, { frozen := true }⟩
      , ⟨.vector, 0, 4, { frozen := true }⟩ ]
    let paramsByVal : List ParamEntry := [⟨1, .letMode, 10⟩]
    let paramsByRef : List ParamEntry := [⟨1, .inMode, 10⟩]
    let exportSig : FnSigEntry :=
      ⟨1, 0, 0, 1, none, {}, { exportC := true, isPub := true }⟩
    checkFnSimdAbi types paramsByVal exportSig = .err e6002Code ∧
    checkResilientFieldSimdAbi types { resilient := true } 1 = .err e6002Code ∧
    checkFnSimdAbi types paramsByRef exportSig = .ok := by
  decide

/-! ## 4. Table 3 — Explicit `Expr` / `Load` / `Store` Operational Semantics -/

/-- Memory operation flags (`MEM_*`). -/
structure MemFlags where
  checked : Bool := true
  elidedExact : Bool := false
  volatile : Bool := false
  unalignedOk : Bool := false
  overlapSafe : Bool := false
  deriving DecidableEq, Repr

/-- Pure unary expression operators. -/
inductive UnOp where
  | neg
  | bitNot
  deriving DecidableEq, Repr

/-- Pure binary expression operators over exact `BitVec 64` words. -/
inductive BinOp where
  | add
  | sub
  | mul
  | bitAnd
  | bitOr
  | bitXor
  deriving DecidableEq, Repr

/-- Table 3 pure value expression (`exprs[id]`), carrying zero memory side effects. -/
inductive Expr where
  | const (v : Word)
  | var (id : Nat)
  | unop (op : UnOp) (e : Expr)
  | binop (op : BinOp) (lhs rhs : Expr)
  deriving DecidableEq, Repr

/-- Variable valuation environment for pure expression evaluation. -/
abbrev ExprEnv := Nat → Word

/-- Pure deterministic evaluator for F-Core v2 `Expr`. -/
def evalExpr (env : ExprEnv) : Expr → Word
  | .const v => v
  | .var id => env id
  | .unop .neg e => -evalExpr env e
  | .unop .bitNot e => ~~~(evalExpr env e)
  | .binop .add l r => evalExpr env l + evalExpr env r
  | .binop .sub l r => evalExpr env l - evalExpr env r
  | .binop .mul l r => evalExpr env l * evalExpr env r
  | .binop .bitAnd l r => evalExpr env l &&& evalExpr env r
  | .binop .bitOr l r => evalExpr env l ||| evalExpr env r
  | .binop .bitXor l r => evalExpr env l ^^^ evalExpr env r

/-- Big-step evaluation relation for `Expr` (used to state determinism explicitly). -/
inductive EvalExprRel (env : ExprEnv) : Expr → Word → Prop where
  | const (v : Word) : EvalExprRel env (.const v) v
  | var (id : Nat) : EvalExprRel env (.var id) (env id)
  | unop_neg {e : Expr} {v : Word} :
      EvalExprRel env e v → EvalExprRel env (.unop .neg e) (-v)
  | unop_bitNot {e : Expr} {v : Word} :
      EvalExprRel env e v → EvalExprRel env (.unop .bitNot e) (~~~v)
  | binop_add {l r : Expr} {vl vr : Word} :
      EvalExprRel env l vl → EvalExprRel env r vr →
      EvalExprRel env (.binop .add l r) (vl + vr)
  | binop_sub {l r : Expr} {vl vr : Word} :
      EvalExprRel env l vl → EvalExprRel env r vr →
      EvalExprRel env (.binop .sub l r) (vl - vr)
  | binop_mul {l r : Expr} {vl vr : Word} :
      EvalExprRel env l vl → EvalExprRel env r vr →
      EvalExprRel env (.binop .mul l r) (vl * vr)
  | binop_bitAnd {l r : Expr} {vl vr : Word} :
      EvalExprRel env l vl → EvalExprRel env r vr →
      EvalExprRel env (.binop .bitAnd l r) (vl &&& vr)
  | binop_bitOr {l r : Expr} {vl vr : Word} :
      EvalExprRel env l vl → EvalExprRel env r vr →
      EvalExprRel env (.binop .bitOr l r) (vl ||| vr)
  | binop_bitXor {l r : Expr} {vl vr : Word} :
      EvalExprRel env l vl → EvalExprRel env r vr →
      EvalExprRel env (.binop .bitXor l r) (vl ^^^ vr)

theorem evalExprRel_eq_evalExpr (env : ExprEnv) (e : Expr) (v : Word)
    (h : EvalExprRel env e v) : v = evalExpr env e := by
  induction h with
  | const _ => rfl
  | var _ => rfl
  | unop_neg _ ih => simp [evalExpr, ih]
  | unop_bitNot _ ih => simp [evalExpr, ih]
  | binop_add _ _ ihl ihr => simp [evalExpr, ihl, ihr]
  | binop_sub _ _ ihl ihr => simp [evalExpr, ihl, ihr]
  | binop_mul _ _ ihl ihr => simp [evalExpr, ihl, ihr]
  | binop_bitAnd _ _ ihl ihr => simp [evalExpr, ihl, ihr]
  | binop_bitOr _ _ ihl ihr => simp [evalExpr, ihl, ihr]
  | binop_bitXor _ _ ihl ihr => simp [evalExpr, ihl, ihr]

/-- **Expression Evaluation Determinism**: Any two derivations of `EvalExprRel env e` yield
the exact same 64-bit word (and agree with `evalExpr env e`). -/
theorem fcore_v2_expr_eval_deterministic (env : ExprEnv) (e : Expr) (v1 v2 : Word)
    (h1 : EvalExprRel env e v1) (h2 : EvalExprRel env e v2) :
    v1 = v2 := by
  rw [evalExprRel_eq_evalExpr env e v1 h1, evalExprRel_eq_evalExpr env e v2 h2]

/-- Byte-addressed flat memory model. -/
abbrev ByteMem := Nat → Byte

/-- Update a single byte at address `a`. -/
def writeByte (m : ByteMem) (a : Nat) (b : Byte) : ByteMem :=
  fun x => if x = a then b else m x

/-- Write a contiguous byte slice `bs` starting at address `addr`. -/
def writeBytes (m : ByteMem) (addr : Nat) : List Byte → ByteMem
  | [] => m
  | b :: bs => writeBytes (writeByte m addr b) (addr + 1) bs

/-- Read `len` contiguous bytes starting at address `addr`. -/
def readBytes (m : ByteMem) (addr : Nat) : Nat → List Byte
  | 0 => []
  | n + 1 => m addr :: readBytes m (addr + 1) n

private theorem writeBytes_outside (m : ByteMem) (addr : Nat) (bs : List Byte) (x : Nat)
    (h : x < addr ∨ addr + bs.length ≤ x) :
    writeBytes m addr bs x = m x := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBytes, List.length_cons] at h ⊢
    have hrest : x < addr + 1 ∨ addr + 1 + bs.length ≤ x := by omega
    rw [ih (writeByte m addr b) (addr + 1) hrest]
    have hne : x ≠ addr := by omega
    simp [writeByte, hne]

private theorem readBytes_writeBytes_self (m : ByteMem) (addr : Nat) (bs : List Byte) :
    readBytes (writeBytes m addr bs) addr bs.length = bs := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBytes, List.length_cons, readBytes]
    have hhead : writeBytes (writeByte m addr b) (addr + 1) bs addr = b := by
      rw [writeBytes_outside _ (addr + 1) bs addr (by omega)]
      simp [writeByte]
    rw [hhead, ih (writeByte m addr b) (addr + 1)]

private theorem readBytes_writeBytes_disjoint (m : ByteMem)
    (a1 len1 a2 : Nat) (bs : List Byte)
    (hdisj : ByteIntervalsDisjoint a1 len1 a2 bs.length) :
    readBytes (writeBytes m a2 bs) a1 len1 = readBytes m a1 len1 := by
  induction len1 generalizing a1 with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes]
    have hout : a1 < a2 ∨ a2 + bs.length ≤ a1 := by
      unfold ByteIntervalsDisjoint at hdisj
      omega
    have hhead : writeBytes m a2 bs a1 = m a1 := writeBytes_outside m a2 bs a1 hout
    have hdisj' : ByteIntervalsDisjoint (a1 + 1) k a2 bs.length := by
      unfold ByteIntervalsDisjoint at hdisj ⊢
      omega
    rw [hhead, ih (a1 + 1) hdisj']

/-- Table 3 explicit memory load (`loads[id]`). -/
structure LoadOp where
  base : Nat
  offset : Expr
  width : Nat
  proofId : Option Nat
  flags : MemFlags
  deriving DecidableEq, Repr

/-- Table 3 explicit memory store (`stores[id]`). -/
structure StoreOp where
  base : Nat
  offset : Expr
  width : Nat
  proofId : Option Nat
  flags : MemFlags
  deriving DecidableEq, Repr

/-- Proof-elision legality predicate: an elided load/store (`MEM_ELIDED_EXACT`) is legal only when
`proofId` is present and the referenced BCE proof is `proven`. -/
def memProofLegal (proven : Nat → Bool) (proofId : Option Nat) (flags : MemFlags) : Bool :=
  if flags.elidedExact then
    match proofId with
    | some pid => proven pid
    | none => false
  else
    true

/-- Effective byte address of a `LoadOp` given `env`. -/
def loadAddr (env : ExprEnv) (op : LoadOp) : Nat :=
  op.base + (evalExpr env op.offset).toNat

/-- Effective byte address of a `StoreOp` given `env`. -/
def storeAddr (env : ExprEnv) (op : StoreOp) : Nat :=
  op.base + (evalExpr env op.offset).toNat

/-- Execute an explicit `LoadOp` over `ByteMem` (returning `none` if elided without a valid proof). -/
def execLoad (proven : Nat → Bool) (env : ExprEnv) (m : ByteMem) (op : LoadOp) :
    Option (List Byte) :=
  if memProofLegal proven op.proofId op.flags then
    some (readBytes m (loadAddr env op) op.width)
  else
    none

/-- Execute an explicit `StoreOp` over `ByteMem` (returning `none` if width mismatches or
elided without a valid proof). -/
def execStore (proven : Nat → Bool) (env : ExprEnv) (m : ByteMem) (op : StoreOp)
    (payload : List Byte) : Option ByteMem :=
  if memProofLegal proven op.proofId op.flags && payload.length == op.width then
    some (writeBytes m (storeAddr env op) payload)
  else
    none

/-- **Explicit Load/Store Soundness**:
1. Storing `payload` via a legal `StoreOp` and reading back via a legal `LoadOp` at the same
   effective address and width yields `some payload`.
2. Storing via a legal `StoreOp` preserves any legal `LoadOp` whose byte interval is disjoint
   from the stored slot. -/
theorem fcore_v2_load_store_sound (proven : Nat → Bool) (env : ExprEnv) (m : ByteMem)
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
      execLoad proven env m' ldOther = execLoad proven env m ldOther := by
  refine ⟨writeBytes m (storeAddr env st) payload, ?_, ?_, ?_⟩
  · simp [execStore, hstProof, hlen]
  · simp only [execLoad, hldSameProof, ↓reduceIte, haddrSame, hwidthSame]
    rw [← hlen, readBytes_writeBytes_self]
  · simp only [execLoad]
    by_cases hother : memProofLegal proven ldOther.proofId ldOther.flags = true
    · simp only [hother, ↓reduceIte]
      have hdisj' : ByteIntervalsDisjoint (loadAddr env ldOther) ldOther.width
          (storeAddr env st) payload.length := by
        rw [hlen]; exact hdisj
      rw [readBytes_writeBytes_disjoint m (loadAddr env ldOther) ldOther.width
        (storeAddr env st) payload hdisj']
    · simp [hother]

/-! ## 5. Table 4 — Global Data & Module Structural Validity -/

/-- Global initializer kind (`GLOBAL_*`). -/
inductive GlobalInitKind where
  | zero
  | constInt
  | bytes
  | vwt
  | pwt
  deriving DecidableEq, Repr

/-- Global linkage/flag bits (`GLOBAL_*`). -/
structure GlobalFlags where
  isPub : Bool := false
  isConst : Bool := false
  isExport : Bool := false
  tlsForbidden : Bool := true
  deriving DecidableEq, Repr

/-- Entry in Table 4 (`globals[id]`). -/
structure GlobalEntry where
  typeId : Nat
  initKind : GlobalInitKind
  initOffset : Nat
  initLen : Nat
  flags : GlobalFlags
  deriving DecidableEq, Repr

/-- Complete F-Core v2 canonical four-table module. -/
structure FCoreV2Module where
  types : List TypeEntry
  layouts : List LayoutEntry
  fnSigs : List FnSigEntry
  params : List ParamEntry
  globals : List GlobalEntry
  dataBlob : List Byte
  deriving DecidableEq, Repr

/-- Structural `O(N)` table-reference invariant for an `FCoreV2Module`. -/
def ModuleValid (mod : FCoreV2Module) : Prop :=
  (∀ t ∈ mod.types,
    t.flags.resilient = true →
    ∃ lay, mod.layouts[t.countOrLayoutId]? = some lay ∧ lay.kind = .opaqueVwt fmx1Magic) ∧
  (∀ sig ∈ mod.fnSigs,
    sig.retTypeId < mod.types.length ∧
    sig.paramStart + sig.paramCount ≤ mod.params.length) ∧
  (∀ g ∈ mod.globals,
    g.typeId < mod.types.length ∧
    g.flags.tlsForbidden = true ∧
    (g.initKind = .bytes → g.initOffset + g.initLen ≤ mod.dataBlob.length))

/-- Concrete witness of a structurally valid F-Core v2 four-table module containing a
`frozen` struct, a `resilient` struct under `LAYOUT_OPAQUE_VWT`, a function signature,
and a `GLOBAL_BYTES` constant. -/
theorem fcore_v2_module_valid_witness :
    let frozenLay : LayoutEntry := ⟨buildFrozenLayout [⟨0, 4, 4⟩, ⟨1, 8, 8⟩]⟩
    let opaqueLay : LayoutEntry := ⟨.opaqueVwt fmx1Magic⟩
    let mod : FCoreV2Module :=
      { types :=
          [ ⟨.struct, 0, 0, { frozen := true }⟩
          , ⟨.struct, 0, 1, { resilient := true }⟩ ]
      , layouts := [frozenLay, opaqueLay]
      , fnSigs := [⟨100, 0, 0, 1, none, { mem := true }, { isPub := true }⟩]
      , params := [⟨1, .inMode, 200⟩]
      , globals := [⟨0, .bytes, 0, 4, { isConst := true, tlsForbidden := true }⟩]
      , dataBlob := [0x46#8, 0x4D#8, 0x58#8, 0x31#8] }
    ModuleValid mod := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hres
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp at hres
    · exact ⟨⟨.opaqueVwt fmx1Magic⟩, rfl, rfl⟩
  · intro sig hsig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsig
    rcases hsig with rfl
    decide
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl
    refine ⟨by decide, rfl, ?_⟩
    intro _
    decide

end FermixFormal.FCoreV2
