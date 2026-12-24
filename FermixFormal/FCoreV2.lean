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

/-! ## 6. Seam 1 — Versioned Checksummed `FcoreV2`/`HirCfg` Wire Envelope (`FMX-ENV-V1`, `fermix#433`)

Mirrors `backends/native/native_core.fmx` (`fermix` PR `#499` / `#433`) verbatim:
- Header line starting at byte 0 (no un-checksummed leading comments permitted):
  `; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=<hex8> hir_cfg_lowered=1 payload_len=<dec> checksum=<hex8>\n`
- Exact payload bytes of length `payload_len` immediately following `\n`.
- 32-bit FNV-1a checksum (`offset = 0x811C9DC5`, `prime = 0x01000193`) computed over the exact
  payload byte slice.
- Fail-closed error codes matching `native_core.fmx` (`5` = bad schema/version, `6` = bypass,
  `7` = bad envelope/magic/length/hex, `8` = bad checksum, plus `9` = malformed table/handle ref).
-/

/-- `NATIVE_IR_SCHEMA_V1` constant from `backends/native/native_core.fmx`. -/
def nativeIrSchemaV1 : Nat := 1

/-- `NATIVE_IR_SCHEMA_V2` constant from `backends/native/native_core.fmx`. -/
def nativeIrSchemaV2 : Nat := 2

/-- `NATIVE_IR_BOUNDARY_OK` constant from `backends/native/native_core.fmx`. -/
def nativeIrBoundaryOk : Nat := 0

/-- `NATIVE_IR_ERR_BAD_SCHEMA` constant (`5`) from `backends/native/native_core.fmx`. -/
def nativeIrErrBadSchema : Nat := 5

/-- `NATIVE_IR_ERR_BYPASS` constant (`6`) from `backends/native/native_core.fmx`. -/
def nativeIrErrBypass : Nat := 6

/-- `NATIVE_IR_ERR_BAD_ENVELOPE` constant (`7`) from `backends/native/native_core.fmx`. -/
def nativeIrErrBadEnvelope : Nat := 7

/-- `NATIVE_IR_ERR_BAD_CHECKSUM` constant (`8`) from `backends/native/native_core.fmx`. -/
def nativeIrErrBadChecksum : Nat := 8

/-- Error code (`9`) for malformed section/handle references inside an `FCoreV2Module`. -/
def nativeIrErrBadSectionRef : Nat := 9

/-- FNV-1a 32-bit offset basis (`2166136261 = 0x811C9DC5`). -/
def fnv1a32Offset : BitVec 32 := 0x811C9DC5#32

/-- FNV-1a 32-bit prime (`16777619 = 0x01000193`). -/
def fnv1a32Prime : BitVec 32 := 0x01000193#32

/-- Canonical Seam 1 wire envelope prefix (`; FMX-ENV-V1 `). -/
def envelopeMagicPrefix : String := "; FMX-ENV-V1 "

/-- Canonical Seam 1 schema identifier (`fcore_v2_hir_cfg`). -/
def envelopeSchemaName : String := "fcore_v2_hir_cfg"

/-- Canonical Seam 1 IR version (`2`). -/
def envelopeIrVer : Nat := 2

/-- Fail-closed error classification for Seam 1 wire envelope and module validation. -/
inductive WireEnvelopeError where
  | badSchema
  | bypass
  | badEnvelope
  | badChecksum
  | badSectionRef
  deriving DecidableEq, Repr

/-- Numeric error code aligned with `backends/native/native_core.fmx`. -/
def WireEnvelopeError.code : WireEnvelopeError → Nat
  | .badSchema => nativeIrErrBadSchema
  | .bypass => nativeIrErrBypass
  | .badEnvelope => nativeIrErrBadEnvelope
  | .badChecksum => nativeIrErrBadChecksum
  | .badSectionRef => nativeIrErrBadSectionRef

/-- Parsed Seam 1 `FMX-ENV-V1` wire envelope header. -/
structure WireEnvelopeHeader where
  schema : String
  irVer : Nat
  abiHash : BitVec 32
  hirCfgLowered : Bool
  payloadLen : Nat
  checksum : BitVec 32
  deriving DecidableEq, Repr

/-- Successfully validated Seam 1 wire envelope paired with its exact payload bytes. -/
structure ValidatedWireEnvelope where
  header : WireEnvelopeHeader
  payload : List Byte
  deriving DecidableEq, Repr

/-- Convert an ASCII string to raw bytes (`BitVec 8`). -/
def bytesOfAscii (s : String) : List Byte :=
  s.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- Single FNV-1a 32-bit mixing step matching `fcore_fnv1a_32_slice`. -/
def fnv1a32Step (h : BitVec 32) (b : Byte) : BitVec 32 :=
  (h ^^^ b.zeroExtend 32) * fnv1a32Prime

/-- Compute the 32-bit FNV-1a checksum over a byte list. -/
def fnv1a32Bytes (bs : List Byte) : BitVec 32 :=
  bs.foldl fnv1a32Step fnv1a32Offset

theorem fnv1a32Bytes_empty : fnv1a32Bytes [] = fnv1a32Offset := rfl

/-- Encode a 4-bit nibble (`0..15`) as its canonical lowercase ASCII hex byte. -/
def hexNibbleLowerByte (nib : Nat) : Byte :=
  let n := nib &&& 0xF
  if n < 10 then BitVec.ofNat 8 (48 + n) else BitVec.ofNat 8 (87 + n)

/-- Decode a canonical lowercase ASCII hex byte (`'0'..'9'`, `'a'..'f'`). Rejects uppercase. -/
def parseHexNibbleLower (b : Byte) : Option Nat :=
  let v := b.toNat
  if 48 ≤ v && v ≤ 57 then some (v - 48)
  else if 97 ≤ v && v ≤ 102 then some (v - 87)
  else none

/-- Encode a 32-bit word as 8 canonical lowercase ASCII hex bytes. -/
def encodeHex8 (val : BitVec 32) : List Byte :=
  [ hexNibbleLowerByte ((val.toNat >>> 28) &&& 0xF)
  , hexNibbleLowerByte ((val.toNat >>> 24) &&& 0xF)
  , hexNibbleLowerByte ((val.toNat >>> 20) &&& 0xF)
  , hexNibbleLowerByte ((val.toNat >>> 16) &&& 0xF)
  , hexNibbleLowerByte ((val.toNat >>> 12) &&& 0xF)
  , hexNibbleLowerByte ((val.toNat >>> 8) &&& 0xF)
  , hexNibbleLowerByte ((val.toNat >>> 4) &&& 0xF)
  , hexNibbleLowerByte (val.toNat &&& 0xF) ]

/-- Parse exactly 8 canonical lowercase hex bytes from the front of `bs`. -/
def parseHex8 (bs : List Byte) : Option (BitVec 32 × List Byte) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    match parseHexNibbleLower b0, parseHexNibbleLower b1,
          parseHexNibbleLower b2, parseHexNibbleLower b3,
          parseHexNibbleLower b4, parseHexNibbleLower b5,
          parseHexNibbleLower b6, parseHexNibbleLower b7 with
    | some n0, some n1, some n2, some n3, some n4, some n5, some n6, some n7 =>
      let v :=
        (n0 <<< 28) ||| (n1 <<< 24) ||| (n2 <<< 20) ||| (n3 <<< 16) |||
        (n4 <<< 12) ||| (n5 <<< 8) ||| (n6 <<< 4) ||| n7
      some (BitVec.ofNat 32 v, rest)
    | _, _, _, _, _, _, _, _ => none
  | _ => none

private theorem parseHexNibbleLower_encode (n : Nat) (hn : n < 16) :
    parseHexNibbleLower (hexNibbleLowerByte n) = some n := by
  have hall : ∀ k : Fin 16, parseHexNibbleLower (hexNibbleLowerByte k.val) = some k.val := by
    decide
  exact hall ⟨n, hn⟩

private theorem nibble_reassemble (v : BitVec 32) :
    BitVec.ofNat 32
      ((((v.toNat >>> 28) &&& 0xF) <<< 28) ||| (((v.toNat >>> 24) &&& 0xF) <<< 24) |||
       (((v.toNat >>> 20) &&& 0xF) <<< 20) ||| (((v.toNat >>> 16) &&& 0xF) <<< 16) |||
       (((v.toNat >>> 12) &&& 0xF) <<< 12) ||| (((v.toNat >>> 8) &&& 0xF) <<< 8) |||
       (((v.toNat >>> 4) &&& 0xF) <<< 4) ||| (v.toNat &&& 0xF)) = v := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_shiftRight]
    have h4 : ∀ j : Nat, Nat.testBit 0xF j = decide (j < 4) := by
      intro j
      match j with
      | 0 | 1 | 2 | 3 => decide
      | j + 4 =>
        have hlt : 0xF < 2 ^ (j + 4) := by
          have : 16 ≤ 2 ^ (j + 4) := by
            rw [Nat.pow_add]
            have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
            omega
          omega
        simp [Nat.testBit_lt_two_pow hlt]
    simp only [h4]
    have hcases :
        i < 4 ∨ (4 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 12) ∨ (12 ≤ i ∧ i < 16) ∨
        (16 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 28) ∨ (28 ≤ i ∧ i < 32) := by
      omega
    rcases hcases with h | h | h | h | h | h | h | h
    · simp [show i < 4 by omega, show ¬ 4 ≤ i by omega, show ¬ 8 ≤ i by omega,
        show ¬ 12 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 20 ≤ i by omega,
        show ¬ 24 ≤ i by omega, show ¬ 28 ≤ i by omega]
    · simp [show ¬ i < 4 by omega, show 4 ≤ i by omega, show i - 4 < 4 by omega,
        show 4 + (i - 4) = i by omega, show ¬ 8 ≤ i by omega, show ¬ 12 ≤ i by omega,
        show ¬ 16 ≤ i by omega, show ¬ 20 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 28 ≤ i by omega]
    · simp [show ¬ i < 4 by omega, show 4 ≤ i by omega, show ¬ i - 4 < 4 by omega,
        show 8 ≤ i by omega, show i - 8 < 4 by omega, show 8 + (i - 8) = i by omega,
        show ¬ 12 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 20 ≤ i by omega,
        show ¬ 24 ≤ i by omega, show ¬ 28 ≤ i by omega]
    · simp [show ¬ i < 4 by omega, show 4 ≤ i by omega, show ¬ i - 4 < 4 by omega,
        show 8 ≤ i by omega, show ¬ i - 8 < 4 by omega, show 12 ≤ i by omega,
        show i - 12 < 4 by omega, show 12 + (i - 12) = i by omega,
        show ¬ 16 ≤ i by omega, show ¬ 20 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 28 ≤ i by omega]
    · simp [show ¬ i < 4 by omega, show 4 ≤ i by omega, show ¬ i - 4 < 4 by omega,
        show 8 ≤ i by omega, show ¬ i - 8 < 4 by omega, show 12 ≤ i by omega,
        show ¬ i - 12 < 4 by omega, show 16 ≤ i by omega, show i - 16 < 4 by omega,
        show 16 + (i - 16) = i by omega, show ¬ 20 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 28 ≤ i by omega]
    · simp [show ¬ i < 4 by omega, show 4 ≤ i by omega, show ¬ i - 4 < 4 by omega,
        show 8 ≤ i by omega, show ¬ i - 8 < 4 by omega, show 12 ≤ i by omega,
        show ¬ i - 12 < 4 by omega, show 16 ≤ i by omega, show ¬ i - 16 < 4 by omega,
        show 20 ≤ i by omega, show i - 20 < 4 by omega, show 20 + (i - 20) = i by omega,
        show ¬ 24 ≤ i by omega, show ¬ 28 ≤ i by omega]
    · simp [show ¬ i < 4 by omega, show 4 ≤ i by omega, show ¬ i - 4 < 4 by omega,
        show 8 ≤ i by omega, show ¬ i - 8 < 4 by omega, show 12 ≤ i by omega,
        show ¬ i - 12 < 4 by omega, show 16 ≤ i by omega, show ¬ i - 16 < 4 by omega,
        show 20 ≤ i by omega, show ¬ i - 20 < 4 by omega, show 24 ≤ i by omega,
        show i - 24 < 4 by omega, show 24 + (i - 24) = i by omega, show ¬ 28 ≤ i by omega]
    · simp [show ¬ i < 4 by omega, show 4 ≤ i by omega, show ¬ i - 4 < 4 by omega,
        show 8 ≤ i by omega, show ¬ i - 8 < 4 by omega, show 12 ≤ i by omega,
        show ¬ i - 12 < 4 by omega, show 16 ≤ i by omega, show ¬ i - 16 < 4 by omega,
        show 20 ≤ i by omega, show ¬ i - 20 < 4 by omega, show 24 ≤ i by omega,
        show ¬ i - 24 < 4 by omega, show 28 ≤ i by omega, show i - 28 < 4 by omega,
        show 28 + (i - 28) = i by omega]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))

theorem parseHex8_encodeHex8_append (val : BitVec 32) (rest : List Byte) :
    parseHex8 (encodeHex8 val ++ rest) = some (val, rest) := by
  simp only [encodeHex8, List.cons_append, List.nil_append, parseHex8]
  have hlt : ∀ k : Nat, (val.toNat >>> k) &&& 0xF < 16 := by
    intro k
    exact Nat.lt_succ_of_le (Nat.and_le_right)
  have hlt0 : val.toNat &&& 0xF < 16 := Nat.lt_succ_of_le Nat.and_le_right
  simp only [parseHexNibbleLower_encode _ (hlt 28), parseHexNibbleLower_encode _ (hlt 24),
    parseHexNibbleLower_encode _ (hlt 20), parseHexNibbleLower_encode _ (hlt 16),
    parseHexNibbleLower_encode _ (hlt 12), parseHexNibbleLower_encode _ (hlt 8),
    parseHexNibbleLower_encode _ (hlt 4), parseHexNibbleLower_encode _ hlt0,
    nibble_reassemble]

/-- Structurally recursive base-10 digit accumulator (kernel-reducible for `decide`). -/
private def encodeDecDigitsAux : Nat → List Byte → Nat → List Byte
  | 0, acc, _ => acc
  | _ + 1, acc, 0 => acc
  | fuel + 1, acc, n + 1 =>
    encodeDecDigitsAux fuel (BitVec.ofNat 8 (48 + (n + 1) % 10) :: acc) ((n + 1) / 10)

/-- Encode a natural number as canonical ASCII decimal bytes. -/
def encodeDecNat (n : Nat) : List Byte :=
  if n = 0 then [BitVec.ofNat 8 48] else encodeDecDigitsAux (n + 1) [] n

/-- Parse one or more ASCII decimal digits up to `limit`, returning `(value, remaining)`. -/
private def parseDecNatAux (limit acc : Nat) (seen : Bool) : List Byte → Option (Nat × List Byte)
  | [] => if seen then some (acc, []) else none
  | b :: rest =>
    let v := b.toNat
    if 48 ≤ v && v ≤ 57 then
      if acc > limit then none
      else parseDecNatAux limit (acc * 10 + (v - 48)) true rest
    else
      if seen then some (acc, b :: rest) else none

/-- Parse a non-empty decimal natural number from the front of `bs`, guarding against overflow. -/
def parseDecNat (limit : Nat) (bs : List Byte) : Option (Nat × List Byte) :=
  parseDecNatAux limit 0 false bs

/-- Consume an exact byte prefix `pre` from `bs`, returning the remaining bytes on match. -/
def stripBytePrefix : List Byte → List Byte → Option (List Byte)
  | [], bs => some bs
  | p :: ps, b :: bs => if p == b then stripBytePrefix ps bs else none
  | _ :: _, [] => none

private theorem stripBytePrefix_append (pre rest : List Byte) :
    stripBytePrefix pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons p ps ih => simp [stripBytePrefix, ih]

private theorem parseDecNatAux_digits_append (limit : Nat) (digits : List Byte)
    (sep : Byte) (rest : List Byte)
    (hsep : ¬ (48 ≤ sep.toNat ∧ sep.toNat ≤ 57))
    (hdig : ∀ d ∈ digits, 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    ∀ (acc : Nat) (seen : Bool),
      acc * 10 ^ digits.length + digits.foldl (fun s d => s * 10 + (d.toNat - 48)) 0 ≤ limit →
      (seen || !digits.isEmpty) = true →
      parseDecNatAux limit acc seen (digits ++ sep :: rest) =
        some (acc * 10 ^ digits.length +
          digits.foldl (fun s d => s * 10 + (d.toNat - 48)) 0, sep :: rest) := by
  induction digits with
  | nil =>
    intro acc seen _ hseen
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, List.foldl_nil, Nat.add_zero,
      List.nil_append, List.isEmpty_nil, Bool.not_true, Bool.or_false] at hseen ⊢
    simp only [hseen, parseDecNatAux]
    have hfalse : (decide (48 ≤ sep.toNat) && decide (sep.toNat ≤ 57)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [hfalse]
  | cons d ds ih =>
    intro acc seen hle _
    have hd := hdig d (by simp)
    have hds : ∀ x ∈ ds, 48 ≤ x.toNat ∧ x.toNat ≤ 57 := fun x hx => hdig x (by simp [hx])
    have hfold_shift : ∀ (xs : List Byte) (s : Nat),
        xs.foldl (fun a x => a * 10 + (x.toNat - 48)) s =
          s * 10 ^ xs.length + xs.foldl (fun a x => a * 10 + (x.toNat - 48)) 0 := by
      intro xs
      induction xs with
      | nil => intro s; simp
      | cons y ys ihy =>
        intro s
        simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
        rw [ihy (s * 10 + (y.toNat - 48)), ihy (0 * 10 + (y.toNat - 48))]
        have hmul : (s * 10 + (y.toNat - 48)) * 10 ^ ys.length =
            s * (10 ^ ys.length * 10) + (y.toNat - 48) * 10 ^ ys.length := by
          simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ys.length)]
        simp only [Nat.zero_mul, Nat.zero_add]
        omega
    have hval_eq :
        (acc * 10 + (d.toNat - 48)) * 10 ^ ds.length +
          ds.foldl (fun s x => s * 10 + (x.toNat - 48)) 0 =
        acc * 10 ^ (d :: ds).length +
          (d :: ds).foldl (fun s x => s * 10 + (x.toNat - 48)) 0 := by
      simp only [List.length_cons, Nat.pow_succ, List.foldl_cons]
      rw [hfold_shift ds (0 * 10 + (d.toNat - 48))]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm 10 (10 ^ ds.length)]
      omega
    have hacc_le : acc ≤ limit := by
      have hp : 1 ≤ 10 ^ (d :: ds).length := Nat.one_le_pow _ 10 (by omega)
      have hm : acc ≤ acc * 10 ^ (d :: ds).length := Nat.le_mul_of_pos_right acc hp
      omega
    simp only [List.cons_append, parseDecNatAux, hd.1, hd.2, decide_true, Bool.and_self,
      ↓reduceIte, Nat.not_lt.mpr hacc_le]
    rw [← hval_eq]
    exact ih hds (acc * 10 + (d.toNat - 48)) true (by rwa [hval_eq]) (by simp)

private theorem encodeDecDigitsAux_spec :
    ∀ (fuel : Nat) (n : Nat) (acc : List Byte),
      n < fuel →
      (∀ d ∈ acc, 48 ≤ d.toNat ∧ d.toNat ≤ 57) →
      (∀ d ∈ encodeDecDigitsAux fuel acc n, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (encodeDecDigitsAux fuel acc n).foldl (fun s d => s * 10 + (d.toNat - 48)) 0 =
        n * 10 ^ acc.length + acc.foldl (fun s d => s * 10 + (d.toNat - 48)) 0
  | 0, n, _, hlt, _ => by omega
  | fuel + 1, 0, acc, _, hacc => by
    unfold encodeDecDigitsAux
    exact ⟨hacc, by simp⟩
  | fuel + 1, m + 1, acc, hlt, hacc => by
    unfold encodeDecDigitsAux
    have hq_lt : (m + 1) / 10 < fuel := by
      have : (m + 1) / 10 < m + 1 := Nat.div_lt_self (by omega) (by omega)
      omega
    have hd_lt : (m + 1) % 10 < 10 := Nat.mod_lt (m + 1) (by omega)
    have hd_byte : (BitVec.ofNat 8 (48 + (m + 1) % 10)).toNat = 48 + (m + 1) % 10 := by
      simp only [BitVec.toNat_ofNat]
      omega
    have hacc' : ∀ d ∈ BitVec.ofNat 8 (48 + (m + 1) % 10) :: acc,
        48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hrest
      · rw [hd_byte]; omega
      · exact hacc d hrest
    obtain ⟨hd_all, hfold⟩ := encodeDecDigitsAux_spec fuel ((m + 1) / 10)
      (BitVec.ofNat 8 (48 + (m + 1) % 10) :: acc) hq_lt hacc'
    refine ⟨hd_all, ?_⟩
    have hfold_shift : ∀ (xs : List Byte) (s : Nat),
        xs.foldl (fun a x => a * 10 + (x.toNat - 48)) s =
          s * 10 ^ xs.length + xs.foldl (fun a x => a * 10 + (x.toNat - 48)) 0 := by
      intro xs
      induction xs with
      | nil => intro s; simp
      | cons y ys ihy =>
        intro s
        simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
        rw [ihy (s * 10 + (y.toNat - 48)), ihy (0 * 10 + (y.toNat - 48))]
        have hmul : (s * 10 + (y.toNat - 48)) * 10 ^ ys.length =
            s * (10 ^ ys.length * 10) + (y.toNat - 48) * 10 ^ ys.length := by
          simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ys.length)]
        simp only [Nat.zero_mul, Nat.zero_add]
        omega
    rw [hfold]
    simp only [List.length_cons, Nat.pow_succ, List.foldl_cons]
    rw [hfold_shift acc (0 * 10 + ((BitVec.ofNat 8 (48 + (m + 1) % 10)).toNat - 48))]
    rw [hd_byte, Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel_left]
    have hdm : ((m + 1) / 10) * 10 + (m + 1) % 10 = m + 1 := Nat.div_add_mod' (m + 1) 10
    have hmul : ((m + 1) / 10) * (10 ^ acc.length * 10) + ((m + 1) % 10) * 10 ^ acc.length =
        (m + 1) * 10 ^ acc.length := by
      calc ((m + 1) / 10) * (10 ^ acc.length * 10) + ((m + 1) % 10) * 10 ^ acc.length
        _ = (((m + 1) / 10) * 10 + (m + 1) % 10) * 10 ^ acc.length := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ acc.length)]
        _ = (m + 1) * 10 ^ acc.length := by rw [hdm]
    omega

private theorem encodeDecNat_nonempty (n : Nat) : (encodeDecNat n).isEmpty = false := by
  by_cases h0 : n = 0
  · simp [encodeDecNat, h0]
  · simp only [encodeDecNat, h0, ↓reduceIte]
    have hne : ∀ fuel k acc, k < fuel → (k ≠ 0 ∨ acc ≠ []) →
        encodeDecDigitsAux fuel acc k ≠ [] := by
      intro fuel
      induction fuel with
      | zero => intro k _ hlt; omega
      | succ f ih =>
        intro k acc hlt hcond
        cases k with
        | zero =>
          unfold encodeDecDigitsAux
          exact hcond.resolve_left (by simp)
        | succ r =>
          unfold encodeDecDigitsAux
          have hq : (r + 1) / 10 < f := by
            have : (r + 1) / 10 < r + 1 := Nat.div_lt_self (by omega) (by omega)
            omega
          exact ih ((r + 1) / 10) _ hq (Or.inr (by simp))
    cases h : encodeDecDigitsAux (n + 1) [] n with
    | nil => exact absurd h (hne (n + 1) n [] (by omega) (Or.inl h0))
    | cons _ _ => rfl

theorem parseDecNat_encodeDecNat_append (limit n : Nat) (sep : Byte) (rest : List Byte)
    (hlim : n ≤ limit) (hsep : ¬ (48 ≤ sep.toNat ∧ sep.toNat ≤ 57)) :
    parseDecNat limit (encodeDecNat n ++ sep :: rest) = some (n, sep :: rest) := by
  unfold parseDecNat
  by_cases h0 : n = 0
  · subst h0
    simp only [encodeDecNat, ↓reduceIte, List.cons_append, List.nil_append, parseDecNatAux]
    have h48 : (BitVec.ofNat 8 48).toNat = 48 := by decide
    have hfalse : (decide (48 ≤ sep.toNat) && decide (sep.toNat ≤ 57)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [h48, hfalse]
  · have hspec := encodeDecDigitsAux_spec (n + 1) n [] (by omega) (by simp)
    have hdig : ∀ d ∈ encodeDecNat n, 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
      simpa [encodeDecNat, h0] using hspec.1
    have hfold : (encodeDecNat n).foldl (fun s d => s * 10 + (d.toNat - 48)) 0 = n := by
      simpa [encodeDecNat, h0] using hspec.2
    have hne : (false || !(encodeDecNat n).isEmpty) = true := by
      simp [encodeDecNat_nonempty n]
    have hres := parseDecNatAux_digits_append limit (encodeDecNat n) sep rest hsep hdig 0 false
      (by simp [hfold, hlim]) hne
    simpa [hfold] using hres

/-- Emit the canonical `FMX-ENV-V1` header line bytes followed by exact `payload` bytes. -/
def emitWireEnvelope (abiHash : BitVec 32) (payload : List Byte) : List Byte :=
  bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=" ++
  encodeHex8 abiHash ++
  bytesOfAscii " hir_cfg_lowered=1 payload_len=" ++
  encodeDecNat payload.length ++
  bytesOfAscii " checksum=" ++
  encodeHex8 (fnv1a32Bytes payload) ++
  [BitVec.ofNat 8 10] ++
  payload

/-- Mirror `native_core.fmx` payload header comment bypass scan:
returns `true` iff any leading `; ...` comment line (before the first non-comment non-whitespace
byte) starts with `; hir_cfg_bypass=1` or `; lowering_boundary=bypass`. -/
private def hasPayloadBypassLoop : Nat → Bool → List Byte → Bool
  | 0, _, _ => false
  | _, _, [] => false
  | fuel + 1, true, bs =>
    match bs with
    | [] => false
    | b :: rest =>
      let ch := b.toNat
      if ch == 59 then
        if (stripBytePrefix (bytesOfAscii "; hir_cfg_bypass=1") bs).isSome ||
           (stripBytePrefix (bytesOfAscii "; lowering_boundary=bypass") bs).isSome then
          true
        else
          hasPayloadBypassLoop fuel false rest
      else if ch == 10 then
        hasPayloadBypassLoop fuel true rest
      else if ch == 32 || ch == 9 || ch == 13 then
        hasPayloadBypassLoop fuel true rest
      else
        false
  | fuel + 1, false, b :: rest =>
    if b.toNat == 10 then
      hasPayloadBypassLoop fuel true rest
    else
      hasPayloadBypassLoop fuel false rest

/-- True iff the payload's leading comment header contains a forbidden bypass marker. -/
def hasPayloadBypassMarker (payload : List Byte) : Bool :=
  hasPayloadBypassLoop (payload.length + 1) true payload

/-- Check a single leading byte equals ASCII `ch`. -/
private def expectByte (ch : Nat) (bs : List Byte) : Option (List Byte) :=
  match bs with
  | b :: rest => if b.toNat == ch then some rest else none
  | [] => none

/-- Validate a Seam 1 `FMX-ENV-V1` wire envelope fail-closed, mirroring
`native_ir_validate_header_contract` / `native_ir_validate_wire_envelope` in
`backends/native/native_core.fmx`. -/
def validateWireEnvelope (buf : List Byte) : Except WireEnvelopeError ValidatedWireEnvelope :=
  match stripBytePrefix (bytesOfAscii envelopeMagicPrefix) buf with
  | none => .error .badEnvelope
  | some r0 =>
    match stripBytePrefix (bytesOfAscii "schema=") r0 with
    | none => .error .badEnvelope
    | some r1 =>
      match stripBytePrefix (bytesOfAscii (envelopeSchemaName ++ " ")) r1 with
      | none => .error .badSchema
      | some r2 =>
        match stripBytePrefix (bytesOfAscii "ir_ver=") r2 with
        | none => .error .badEnvelope
        | some r3 =>
          match stripBytePrefix (bytesOfAscii "2 ") r3 with
          | none => .error .badSchema
          | some r4 =>
            match stripBytePrefix (bytesOfAscii "abi_hash=") r4 with
            | none => .error .badEnvelope
            | some r5 =>
              match parseHex8 r5 with
              | none => .error .badEnvelope
              | some (abiHash, r6) =>
                match expectByte 32 r6 with
                | none => .error .badEnvelope
                | some r7 =>
                  match stripBytePrefix (bytesOfAscii "hir_cfg_lowered=") r7 with
                  | none => .error .badEnvelope
                  | some r8 =>
                    match stripBytePrefix (bytesOfAscii "1 ") r8 with
                    | some r9 =>
                      match stripBytePrefix (bytesOfAscii "payload_len=") r9 with
                      | none => .error .badEnvelope
                      | some r10 =>
                        match parseDecNat buf.length r10 with
                        | none => .error .badEnvelope
                        | some (payloadLen, r11) =>
                          match expectByte 32 r11 with
                          | none => .error .badEnvelope
                          | some r12 =>
                            match stripBytePrefix (bytesOfAscii "checksum=") r12 with
                            | none => .error .badEnvelope
                            | some r13 =>
                              match parseHex8 r13 with
                              | none => .error .badEnvelope
                              | some (expectedCsum, r14) =>
                                match expectByte 10 r14 with
                                | none => .error .badEnvelope
                                | some payload =>
                                  if payload.length != payloadLen then
                                    .error .badEnvelope
                                  else
                                    let actualCsum := fnv1a32Bytes payload
                                    if actualCsum != expectedCsum then
                                      .error .badChecksum
                                    else if hasPayloadBypassMarker payload then
                                      .error .bypass
                                    else
                                      .ok
                                        { header :=
                                            { schema := envelopeSchemaName
                                            , irVer := envelopeIrVer
                                            , abiHash := abiHash
                                            , hirCfgLowered := true
                                            , payloadLen := payloadLen
                                            , checksum := actualCsum }
                                        , payload := payload }
                    | none =>
                      if (stripBytePrefix (bytesOfAscii "0 ") r8).isSome then
                        .error .bypass
                      else
                        .error .badEnvelope

/-- Declarative Seam 1 envelope validity predicate. -/
def WireEnvelopeValid (ve : ValidatedWireEnvelope) : Prop :=
  ve.header.schema = envelopeSchemaName ∧
  ve.header.irVer = envelopeIrVer ∧
  ve.header.hirCfgLowered = true ∧
  ve.header.payloadLen = ve.payload.length ∧
  fnv1a32Bytes ve.payload = ve.header.checksum ∧
  hasPayloadBypassMarker ve.payload = false

/-- **Wire Envelope Validation Soundness**: Any envelope accepted by `validateWireEnvelope`
satisfies exact schema, version `2`, `hir_cfg_lowered = true`, exact `payload_len`, matching
FNV-1a 32-bit checksum, and absence of payload header bypass markers. -/
theorem validateWireEnvelope_sound (buf : List Byte) (ve : ValidatedWireEnvelope)
    (h : validateWireEnvelope buf = .ok ve) :
    WireEnvelopeValid ve := by
  unfold validateWireEnvelope at h
  cases h0 : stripBytePrefix (bytesOfAscii envelopeMagicPrefix) buf with
  | none => simp [h0] at h
  | some r0 =>
    simp only [h0] at h
    cases h1 : stripBytePrefix (bytesOfAscii "schema=") r0 with
    | none => simp [h1] at h
    | some r1 =>
      simp only [h1] at h
      cases h2 : stripBytePrefix (bytesOfAscii (envelopeSchemaName ++ " ")) r1 with
      | none => simp [h2] at h
      | some r2 =>
        simp only [h2] at h
        cases h3 : stripBytePrefix (bytesOfAscii "ir_ver=") r2 with
        | none => simp [h3] at h
        | some r3 =>
          simp only [h3] at h
          cases h4 : stripBytePrefix (bytesOfAscii "2 ") r3 with
          | none => simp [h4] at h
          | some r4 =>
            simp only [h4] at h
            cases h5 : stripBytePrefix (bytesOfAscii "abi_hash=") r4 with
            | none => simp [h5] at h
            | some r5 =>
              simp only [h5] at h
              cases h6 : parseHex8 r5 with
              | none => simp [h6] at h
              | some p6 =>
                obtain ⟨abiHash, r6⟩ := p6
                simp only [h6] at h
                cases h7 : expectByte 32 r6 with
                | none => simp [h7] at h
                | some r7 =>
                  simp only [h7] at h
                  cases h8 : stripBytePrefix (bytesOfAscii "hir_cfg_lowered=") r7 with
                  | none => simp [h8] at h
                  | some r8 =>
                    simp only [h8] at h
                    cases h9 : stripBytePrefix (bytesOfAscii "1 ") r8 with
                    | none =>
                      simp only [h9] at h
                      split at h <;> cases h
                    | some r9 =>
                      simp only [h9] at h
                      cases h10 : stripBytePrefix (bytesOfAscii "payload_len=") r9 with
                      | none => simp [h10] at h
                      | some r10 =>
                        simp only [h10] at h
                        cases h11 : parseDecNat buf.length r10 with
                        | none => simp [h11] at h
                        | some p11 =>
                          obtain ⟨payloadLen, r11⟩ := p11
                          simp only [h11] at h
                          cases h12 : expectByte 32 r11 with
                          | none => simp [h12] at h
                          | some r12 =>
                            simp only [h12] at h
                            cases h13 : stripBytePrefix (bytesOfAscii "checksum=") r12 with
                            | none => simp [h13] at h
                            | some r13 =>
                              simp only [h13] at h
                              cases h14 : parseHex8 r13 with
                              | none => simp [h14] at h
                              | some p14 =>
                                obtain ⟨expectedCsum, r14⟩ := p14
                                simp only [h14] at h
                                cases h15 : expectByte 10 r14 with
                                | none => simp [h15] at h
                                | some payload =>
                                  simp only [h15] at h
                                  by_cases hLen : (payload.length != payloadLen) = true
                                  · simp [hLen] at h
                                  · simp only [hLen] at h
                                    by_cases hCsum : (fnv1a32Bytes payload != expectedCsum) = true
                                    · simp [hCsum] at h
                                    · simp only [hCsum] at h
                                      by_cases hByp : hasPayloadBypassMarker payload = true
                                      · simp [hByp] at h
                                      · simp only [hByp, Bool.false_eq_true, ↓reduceIte,
                                          Except.ok.injEq] at h
                                        subst h
                                        have hLenEq : payloadLen = payload.length := by
                                          have : payload.length = payloadLen := by
                                            simpa [bne_iff_ne] using hLen
                                          exact this.symm
                                        have hNoByp : hasPayloadBypassMarker payload = false := by
                                          cases hb : hasPayloadBypassMarker payload <;> simp_all
                                        exact ⟨rfl, rfl, rfl, hLenEq, rfl, hNoByp⟩

/-- **Wire Envelope Round-Trip Theorem**: For any `abiHash : BitVec 32` and any `payload : List Byte`
free of leading header bypass comments, `validateWireEnvelope (emitWireEnvelope abiHash payload)`
succeeds and recovers the exact header and payload verbatim. -/
theorem emit_validate_wire_envelope_roundtrip (abiHash : BitVec 32) (payload : List Byte)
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
        , payload := payload } := by
  let expanded :=
    bytesOfAscii envelopeMagicPrefix ++
    (bytesOfAscii "schema=" ++
      (bytesOfAscii (envelopeSchemaName ++ " ") ++
        (bytesOfAscii "ir_ver=" ++
          (bytesOfAscii "2 " ++
            (bytesOfAscii "abi_hash=" ++
              (encodeHex8 abiHash ++
                (BitVec.ofNat 8 32 ::
                  (bytesOfAscii "hir_cfg_lowered=" ++
                    (bytesOfAscii "1 " ++
                      (bytesOfAscii "payload_len=" ++
                        (encodeDecNat payload.length ++
                          (BitVec.ofNat 8 32 ::
                            (bytesOfAscii "checksum=" ++
                              (encodeHex8 (fnv1a32Bytes payload) ++
                                (BitVec.ofNat 8 10 :: payload)))))))))))))))
  have hp1 : bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=" =
      bytesOfAscii envelopeMagicPrefix ++ bytesOfAscii "schema=" ++
      bytesOfAscii (envelopeSchemaName ++ " ") ++ bytesOfAscii "ir_ver=" ++
      bytesOfAscii "2 " ++ bytesOfAscii "abi_hash=" := rfl
  have hp2 : bytesOfAscii " hir_cfg_lowered=1 payload_len=" =
      BitVec.ofNat 8 32 :: (bytesOfAscii "hir_cfg_lowered=" ++ bytesOfAscii "1 " ++
        bytesOfAscii "payload_len=") := rfl
  have hp3 : bytesOfAscii " checksum=" =
      BitVec.ofNat 8 32 :: bytesOfAscii "checksum=" := rfl
  have hbuf : emitWireEnvelope abiHash payload = expanded := by
    simp only [expanded, emitWireEnvelope, hp1, hp2, hp3, List.append_assoc, List.cons_append,
      List.nil_append]
  have hlim : payload.length ≤ expanded.length := by
    rw [← hbuf]
    simp only [emitWireEnvelope, List.length_append, List.length_cons, List.length_nil]
    omega
  have hsep : ¬ (48 ≤ (BitVec.ofNat 8 32).toNat ∧ (BitVec.ofNat 8 32).toNat ≤ 57) := by decide
  have htail := parseDecNat_encodeDecNat_append expanded.length payload.length (BitVec.ofNat 8 32)
    (bytesOfAscii "checksum=" ++ (encodeHex8 (fnv1a32Bytes payload) ++ (BitVec.ofNat 8 10 :: payload)))
    hlim hsep
  rw [hbuf]
  unfold validateWireEnvelope
  dsimp only [expanded] at htail ⊢
  simp only [stripBytePrefix_append, parseHex8_encodeHex8_append, expectByte,
    show (BitVec.ofNat 8 32).toNat = 32 from rfl,
    show (BitVec.ofNat 8 10).toNat = 10 from rfl,
    htail, beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
    hNoByp, envelopeIrVer]

/-- Decidable structural section/handle reference validator for `FCoreV2Module`. -/
def checkModuleValid (mod : FCoreV2Module) : Bool :=
  let typesOk := mod.types.all fun t =>
    (!t.flags.resilient ||
      match mod.layouts[t.countOrLayoutId]? with
      | some lay => lay.kind == .opaqueVwt fmx1Magic
      | none => false) &&
    (t.kind != .struct || decide (t.countOrLayoutId < mod.layouts.length))
  let fnSigsOk := mod.fnSigs.all fun sig =>
    decide (sig.retTypeId < mod.types.length) &&
    decide (sig.paramStart + sig.paramCount ≤ mod.params.length) &&
    match sig.errTypeId with
    | some eid => decide (eid < mod.types.length)
    | none => true
  let paramsOk := mod.params.all fun p =>
    decide (p.typeId < mod.types.length)
  let globalsOk := mod.globals.all fun g =>
    decide (g.typeId < mod.types.length) &&
    g.flags.tlsForbidden &&
    (g.initKind != .bytes || decide (g.initOffset + g.initLen ≤ mod.dataBlob.length))
  typesOk && fnSigsOk && paramsOk && globalsOk

/-- Soundness of the decidable four-table validator: `checkModuleValid mod = true` implies
`ModuleValid mod`. -/
theorem checkModuleValid_sound (mod : FCoreV2Module) (h : checkModuleValid mod = true) :
    ModuleValid mod := by
  unfold checkModuleValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hTypes, hSigs⟩, _hParams⟩, hGlobals⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hres
    have htOk := (hTypes t ht).1
    simp only [hres, Bool.not_true, Bool.false_or] at htOk
    cases hlay : mod.layouts[t.countOrLayoutId]? with
    | none => simp [hlay] at htOk
    | some lay =>
      simp only [hlay, beq_iff_eq] at htOk
      exact ⟨lay, rfl, htOk⟩
  · intro sig hsig
    have hsOk := hSigs sig hsig
    simp only [decide_eq_true_eq] at hsOk
    exact ⟨hsOk.1.1, hsOk.1.2⟩
  · intro g hg
    have hgOk := hGlobals g hg
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hgOk
    refine ⟨hgOk.1.1, hgOk.1.2, ?_⟩
    intro hbytes
    cases hgOk.2 with
    | inl hne => exact absurd hbytes hne
    | inr hle => exact hle

/-- Fail-closed Seam 1 validator combining `FMX-ENV-V1` wire envelope checks with full
four-table `FCoreV2Module` handle/section reference validation. -/
def validateEnvelopedModule (envBuf : List Byte) (mod : FCoreV2Module) :
    Except WireEnvelopeError ValidatedWireEnvelope :=
  match validateWireEnvelope envBuf with
  | .error e => .error e
  | .ok ve =>
    if checkModuleValid mod then .ok ve else .error .badSectionRef

/-- **Enveloped Module Validation Soundness**: Passing `validateEnvelopedModule` guarantees
both `WireEnvelopeValid ve` and `ModuleValid mod`. -/
theorem validateEnvelopedModule_sound (envBuf : List Byte) (mod : FCoreV2Module)
    (ve : ValidatedWireEnvelope)
    (h : validateEnvelopedModule envBuf mod = .ok ve) :
    validateWireEnvelope envBuf = .ok ve ∧
    WireEnvelopeValid ve ∧
    ModuleValid mod := by
  unfold validateEnvelopedModule at h
  cases hEnv : validateWireEnvelope envBuf with
  | error e => simp [hEnv] at h
  | ok ve' =>
    simp only [hEnv] at h
    by_cases hMod : checkModuleValid mod = true
    · simp only [hMod, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, validateWireEnvelope_sound envBuf ve' hEnv, checkModuleValid_sound mod hMod⟩
    · simp [hMod] at h

private def decEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    (a b : Except ε α) → Decidable (a = b)
  | .ok x, .ok y =>
    match decEq x y with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .error x, .error y =>
    match decEq x y with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .ok _, .error _ => isFalse (by intro he; cases he)
  | .error _, .ok _ => isFalse (by intro he; cases he)

local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  decEqExcept

/-- Concrete valid sample ABI hash matching `backends/native/tests/test_fcore_v2_wire_envelope.py`. -/
def sampleWireAbiHash : BitVec 32 := 0x1A2B3C4D#32

/-- Concrete valid sample payload (`"type[0]\n"`). -/
def sampleWirePayload : List Byte := bytesOfAscii "type[0]\n"

section EnvelopeWitnesses
set_option maxRecDepth 8192

/-- Concrete positive witness: `emitWireEnvelope` produces a canonical `FMX-ENV-V1` envelope
that validates with exact `abiHash`, `payloadLen = 8`, and matching FNV-1a 32-bit checksum. -/
theorem wire_envelope_valid_roundtrip_witness :
    let buf := emitWireEnvelope sampleWireAbiHash sampleWirePayload
    let csum := fnv1a32Bytes sampleWirePayload
    validateWireEnvelope buf =
      .ok
        { header :=
            { schema := envelopeSchemaName
            , irVer := envelopeIrVer
            , abiHash := sampleWireAbiHash
            , hirCfgLowered := true
            , payloadLen := 8
            , checksum := csum }
        , payload := sampleWirePayload } := by
  decide

/-- Concrete negative witnesses mirroring `test_fcore_v2_wire_envelope.py`:
bad magic, leading un-checksummed comment, wrong schema, wrong `ir_ver`, uppercase checksum hex,
short `abi_hash`, truncated payload, trailing byte, flipped payload byte (bad checksum),
`hir_cfg_lowered=0` bypass, and re-signed `; hir_cfg_bypass=1` payload bypass ALL fail closed. -/
theorem wire_envelope_rejects_adversarial_cases_witness :
    let ok := emitWireEnvelope sampleWireAbiHash sampleWirePayload
    let badMagic := bytesOfAscii "; FMX-ENV-V0 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n"
    let leadingComment := bytesOfAscii "; leading\n" ++ ok
    let wrongSchema := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v1 ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n"
    let wrongVer := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=1 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n"
    let upperHex := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811C9DC5\n"
    let shortAbi := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1234 hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n"
    let truncated := ok.dropLast
    let trailing := ok ++ [BitVec.ofNat 8 10]
    let flippedPayload := ok.dropLast ++ [BitVec.ofNat 8 11]
    let badChecksum := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc4\n"
    let bypassFlag := bytesOfAscii "; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=0 payload_len=0 checksum=811c9dc5\n"
    let resignedBypass := emitWireEnvelope sampleWireAbiHash (bytesOfAscii "; hir_cfg_bypass=1\n" ++ sampleWirePayload)
    validateWireEnvelope badMagic = .error .badEnvelope ∧
    validateWireEnvelope leadingComment = .error .badEnvelope ∧
    validateWireEnvelope wrongSchema = .error .badSchema ∧
    validateWireEnvelope wrongVer = .error .badSchema ∧
    validateWireEnvelope upperHex = .error .badEnvelope ∧
    validateWireEnvelope shortAbi = .error .badEnvelope ∧
    validateWireEnvelope truncated = .error .badEnvelope ∧
    validateWireEnvelope trailing = .error .badEnvelope ∧
    validateWireEnvelope flippedPayload = .error .badChecksum ∧
    validateWireEnvelope badChecksum = .error .badChecksum ∧
    validateWireEnvelope bypassFlag = .error .bypass ∧
    validateWireEnvelope resignedBypass = .error .bypass := by
  decide

/-- Concrete negative witness: malformed table/handle references (`retTypeId`, `param.typeId`,
`dataBlob` slice out of bounds, missing resilient `LAYOUT_OPAQUE_VWT`) are rejected fail-closed
with `.error .badSectionRef`. -/
theorem validateEnvelopedModule_rejects_bad_refs_witness :
    let okEnv := emitWireEnvelope sampleWireAbiHash sampleWirePayload
    let okMod : FCoreV2Module :=
      { types := [⟨.struct, 0, 0, { resilient := true }⟩]
      , layouts := [⟨.opaqueVwt fmx1Magic⟩]
      , fnSigs := [⟨1, 0, 0, 1, none, {}, { isPub := true }⟩]
      , params := [⟨0, .inMode, 2⟩]
      , globals := [⟨0, .bytes, 0, 2, { isConst := true, tlsForbidden := true }⟩]
      , dataBlob := [0x46#8, 0x4D#8] }
    let badRet := { okMod with fnSigs := [⟨1, 9, 0, 1, none, {}, { isPub := true }⟩] }
    let badParam := { okMod with params := [⟨9, .inMode, 2⟩] }
    let badBlob := { okMod with globals := [⟨0, .bytes, 1, 2, { isConst := true, tlsForbidden := true }⟩] }
    let badLayout := { okMod with layouts := [⟨buildFrozenLayout [⟨0, 4, 4⟩]⟩] }
    (validateEnvelopedModule okEnv okMod).isOk = true ∧
    validateEnvelopedModule okEnv badRet = .error .badSectionRef ∧
    validateEnvelopedModule okEnv badParam = .error .badSectionRef ∧
    validateEnvelopedModule okEnv badBlob = .error .badSectionRef ∧
    validateEnvelopedModule okEnv badLayout = .error .badSectionRef := by
  decide

end EnvelopeWitnesses

end FermixFormal.FCoreV2
