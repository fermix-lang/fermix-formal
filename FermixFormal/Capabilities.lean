import FermixFormal.Types

/-!
# `FermixFormal.Capabilities` — Transitive `using(...)` confinement & zero-data-race `Send`

Proves:
1. Transitive capability confinement (`capability_confinement`, ADR-09, ADR-12):
   In a program where every call satisfies `callee.caps ⊆ caller.caps` and every `raw(c)`
   effect requires `c ∈ caller.caps`, no call chain starting from a capability set `C` can
   ever execute a `raw(c)` effect with `c ∉ C`.
2. `main` never implicitly grants `Mem`, `Asm`, or `Spawn` (`main_lacks_privileged_caps`).
3. Disjoint thread ownership & zero data races (`send_sink_preserves_disjoint_ownership`):
   Transferring `Send` values across threads via `sink` preserves single-thread exclusive
   ownership of every heap location, eliminating concurrent read-write and write-write races.
4. Multi-capability `raw(S)` confinement (`multi_cap_confinement`, `fermix#35` S2):
   Generalizes `raw(c)` to finite capability sets `raw(S)` (`S ⊆ fn.caps`), proving that
   every capability in any transitively reachable `raw(S)` block is declared in the caller.
5. Raw pointer & MMIO intrinsic confinement (`pure_safe_no_raw_ptr_or_mmio`, `fermix#35` E1/E1-bis):
   When raw pointer creation and MMIO are confined to `raw(Mem)` intrinsics (`@ptr_of`,
   `@ptr_mut`, `@int_to_ptr`, `@volatile_read`, `@volatile_write`, with no int↔ptr `as` casts),
   pure safe functions (and any function lacking `Mem`) can never forge raw pointers or perform MMIO.
-/

namespace FermixFormal.Capabilities

/-! ## Part 1: Transitive Capability Confinement (ADR-09, ADR-12) -/

/-- Abstract function descriptor with declared `using(...)` caps, direct `raw(c)` effects,
and direct callees. -/
structure FnDecl where
  caps : CapSet
  rawEffects : List Cap
  callees : List FnId
  deriving Repr

/-- Program call graph represented as a map from `FnId` to `FnDecl`. -/
abbrev Program := FnId → FnDecl

/--
  Transitive capability well-formedness (`E2001`, `E2004`, `E2007`, `E5002`):
  1. Every direct `raw(c)` inside `f` must be declared in `f.caps`.
  2. Every direct callee `g` of `f` must satisfy `g.caps ⊆ f.caps` (transitive propagation
     for ALL capabilities `FFI`, `Mem`, `Asm`, `Spawn` — matching `fermix-lang/fermix`
     `origin/main` Stage-1 `checker_caps.fmx:758-786`, which has closed the earlier Stage-1 gap
     where only `FFI` was propagated across user-defined helpers; see Doc Tavern Discussion `#430`).
-/
def CapsWellFormed (P : Program) : Prop :=
  ∀ f : FnId,
    (∀ c ∈ (P f).rawEffects, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).callees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

/-- Reflexive-transitive reachability in the program call graph. -/
inductive CallsReach (P : Program) : FnId → FnId → Prop where
  | refl (f : FnId) : CallsReach P f f
  | step {f g h : FnId} : g ∈ (P f).callees → CallsReach P g h → CallsReach P f h

/-- Main Theorem (Transitive Capability Confinement):
Any `raw(c)` effect reachable from `f` along arbitrarily deep call chains is in `(P f).caps`. -/
theorem capability_confinement {P : Program} (hwf : CapsWellFormed P)
    {f g : FnId} (hreach : CallsReach P f g) {c : Cap} (heff : c ∈ (P g).rawEffects) :
    c ∈ (P f).caps := by
  induction hreach with
  | refl f => exact (hwf f).1 c heff
  | step hg _ ih => exact (hwf _).2 _ hg c (ih heff)

/-- Default capabilities granted implicitly to `main` (SPEC §3.5, ADR-09, ADR-12). -/
def mainImplicitCaps : CapSet := [.ffi]

/-- `main` never implicitly holds `Mem`, `Asm`, or `Spawn`. -/
theorem main_lacks_privileged_caps :
    Cap.mem ∉ mainImplicitCaps ∧ Cap.asm ∉ mainImplicitCaps ∧ Cap.spawn ∉ mainImplicitCaps := by
  simp [mainImplicitCaps]

/-! ## Part 2: Disjoint Thread Ownership & Zero Data Races (ADR-12) -/

/-- A concurrent heap maps each memory location to its unique owning thread (or `none` if free). -/
abbrev ThreadHeap := Loc → Option ThreadId

/-- Ownership map for a single thread's local variables (`some (loc, ty)` = owned allocation). -/
abbrev ThreadLocals := ThreadId → VarId → Option (Loc × Ty)

/-- Global concurrent state: heap ownership table + per-thread local bindings. -/
structure ConcState where
  heap : ThreadHeap
  locals : ThreadLocals

/--
  Disjoint-Ownership Invariant:
  Every live local binding `(loc, ty)` held by thread `t` has `heap loc = some t`,
  and no two distinct `(t1, x1) ≠ (t2, x2)` hold the same heap location.
-/
def DisjointOwned (st : ConcState) : Prop :=
  (∀ t x loc ty, st.locals t x = some (loc, ty) → st.heap loc = some t) ∧
  (∀ t1 x1 t2 x2 loc ty1 ty2,
    st.locals t1 x1 = some (loc, ty1) →
    st.locals t2 x2 = some (loc, ty2) →
    t1 = t2 ∧ x1 = x2)

/-- Cross-thread `sink` transfer of a `Send` binding `(tSrc, xSrc)` to `(tDst, xDst)`. -/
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

/--
  Zero-Data-Race Ownership Preservation Theorem:
  A `sink` transfer of a `Send` value across threads preserves `DisjointOwned`, so no two
  threads can ever simultaneously own the same heap location (preventing unsynchronized races).
-/
theorem send_sink_preserves_disjoint_ownership
    {st st' : ConcState} {tSrc tDst : ThreadId} {xSrc xDst : VarId}
    (hinv : DisjointOwned st)
    (htr : sinkTransfer st tSrc xSrc tDst xDst = some st') :
    DisjointOwned st' := by
  unfold sinkTransfer at htr
  cases hsrc : st.locals tSrc xSrc with
  | none => simp [hsrc] at htr
  | some p =>
    obtain ⟨loc0, ty0⟩ := p
    cases hdst : st.locals tDst xDst with
    | some _ => simp [hsrc, hdst] at htr
    | none =>
      simp only [hsrc, hdst] at htr
      by_cases hsend : ty0.isSend = true
      · simp only [hsend, ↓reduceIte, Option.some.injEq] at htr
        subst htr
        refine ⟨?_, ?_⟩
        · intro t x loc ty hloc
          by_cases h1 : t = tSrc ∧ x = xSrc
          · simp [h1] at hloc
          · simp only [h1, ↓reduceIte] at hloc
            by_cases h2 : t = tDst ∧ x = xDst
            · simp only [h2] at hloc
              injection hloc with hpair
              cases hpair
              simp [h2.1]
            · simp only [h2, ↓reduceIte] at hloc
              by_cases hl : loc = loc0
              · subst hl
                have heq := hinv.2 t x tSrc xSrc loc ty ty0 hloc hsrc
                exact absurd heq h1
              · simp only [hl, ↓reduceIte]
                exact hinv.1 t x loc ty hloc
        · intro t1 x1 t2 x2 loc ty1 ty2 h1 h2
          by_cases hs1 : t1 = tSrc ∧ x1 = xSrc
          · simp [hs1] at h1
          · simp only [hs1, ↓reduceIte] at h1
            by_cases hs2 : t2 = tSrc ∧ x2 = xSrc
            · simp [hs2] at h2
            · simp only [hs2, ↓reduceIte] at h2
              by_cases hd1 : t1 = tDst ∧ x1 = xDst <;> by_cases hd2 : t2 = tDst ∧ x2 = xDst
              · grind
              · simp only [hd1, hd2, ↓reduceIte] at h1 h2
                injection h1 with hp1
                cases hp1
                have heq := hinv.2 t2 x2 tSrc xSrc loc0 ty2 ty0 h2 hsrc
                exact absurd heq hs2
              · simp only [hd1, hd2, ↓reduceIte] at h1 h2
                injection h2 with hp2
                cases hp2
                have heq := hinv.2 t1 x1 tSrc xSrc loc0 ty1 ty0 h1 hsrc
                exact absurd heq hs1
              · simp only [hd1, hd2, ↓reduceIte] at h1 h2
                exact hinv.2 t1 x1 t2 x2 loc ty1 ty2 h1 h2
      · simp [hsend] at htr

/-- Corollary: Under `DisjointOwned`, no two distinct threads can hold the same location. -/
theorem disjoint_owned_no_cross_thread_alias {st : ConcState} (hinv : DisjointOwned st)
    {t1 t2 : ThreadId} {x1 x2 : VarId} {loc : Loc} {ty1 ty2 : Ty}
    (h1 : st.locals t1 x1 = some (loc, ty1)) (h2 : st.locals t2 x2 = some (loc, ty2)) :
    t1 = t2 :=
  (hinv.2 t1 x1 t2 x2 loc ty1 ty2 h1 h2).1

/-! ## Part 3: Multi-Capability `raw(S)` Confinement (`fermix#35` S2) -/

/-- Function descriptor generalized to multi-capability `raw(S)` blocks (e.g. `raw(Mem, Asm)`). -/
structure MultiCapFnDecl where
  caps : CapSet
  rawBlocks : List CapSet
  callees : List FnId
  deriving Repr

abbrev MultiCapProgram := FnId → MultiCapFnDecl

/-- Every `raw(S)` block satisfies `S ⊆ f.caps` and every callee `g` satisfies `g.caps ⊆ f.caps`. -/
def MultiCapsWellFormed (P : MultiCapProgram) : Prop :=
  ∀ f : FnId,
    (∀ S ∈ (P f).rawBlocks, ∀ c ∈ S, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).callees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

inductive MultiCallsReach (P : MultiCapProgram) : FnId → FnId → Prop where
  | refl (f : FnId) : MultiCallsReach P f f
  | step {f g h : FnId} : g ∈ (P f).callees → MultiCallsReach P g h → MultiCallsReach P f h

/-- Generalized Transitive Capability Confinement:
For any transitively reachable `raw(S)` block in `g`, every capability `c ∈ S` is in `(P f).caps`. -/
theorem multi_cap_confinement {P : MultiCapProgram} (hwf : MultiCapsWellFormed P)
    {f g : FnId} (hreach : MultiCallsReach P f g) {S : CapSet}
    (hblk : S ∈ (P g).rawBlocks) :
    ∀ c ∈ S, c ∈ (P f).caps := by
  induction hreach with
  | refl f => exact (hwf f).1 S hblk
  | step hg _ ih =>
      intro c hc
      exact (hwf _).2 _ hg c (ih hblk c hc)

/-! ## Part 4: Raw Pointer & MMIO Intrinsic Confinement (`fermix#35` E1 / E1-bis) -/

/-- The five `raw(Mem)`-gated intrinsics for raw pointer creation and volatile MMIO. -/
inductive MemIntrinsic where
  | ptrOf
  | ptrMut
  | intToPtr
  | volatileRead
  | volatileWrite
  deriving DecidableEq, Repr, BEq

/-- Core expression operations; `as` permits only integer-to-integer casts (no int↔ptr `as`). -/
inductive ExprOp where
  | safeArith
  | safeCastIntToInt
  | memIntrinsic (op : MemIntrinsic)
  | asmBlock
  | ffiCall
  deriving DecidableEq, Repr, BEq

/-- Capabilities required to execute each expression operation. -/
def ExprOp.requiredCaps : ExprOp → CapSet
  | .safeArith => []
  | .safeCastIntToInt => []
  | .memIntrinsic _ => [.mem]
  | .asmBlock => [.asm]
  | .ffiCall => [.ffi]

/-- Whether an operation can forge/derive a raw pointer or perform volatile MMIO. -/
def ExprOp.forgesRawPtrOrMMIO : ExprOp → Bool
  | .memIntrinsic _ => true
  | _ => false

structure IntrinsicFnDecl where
  caps : CapSet
  ops : List ExprOp
  callees : List FnId
  deriving Repr

abbrev IntrinsicProgram := FnId → IntrinsicFnDecl

/-- Well-formedness when raw pointers and MMIO are confined to `raw(Mem)` intrinsics. -/
def IntrinsicProgWellFormed (P : IntrinsicProgram) : Prop :=
  ∀ f : FnId,
    (∀ op ∈ (P f).ops, ∀ c ∈ op.requiredCaps, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).callees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

inductive IntrinsicCallsReach (P : IntrinsicProgram) : FnId → FnId → Prop where
  | refl (f : FnId) : IntrinsicCallsReach P f f
  | step {f g h : FnId} :
      g ∈ (P f).callees → IntrinsicCallsReach P g h → IntrinsicCallsReach P f h

private theorem intrinsic_cap_reach {P : IntrinsicProgram} (hwf : IntrinsicProgWellFormed P)
    {f g : FnId} (hreach : IntrinsicCallsReach P f g) {op : ExprOp}
    (hop : op ∈ (P g).ops) {c : Cap} (hc : c ∈ op.requiredCaps) :
    c ∈ (P f).caps := by
  induction hreach with
  | refl f => exact (hwf f).1 op hop c hc
  | step hg _ ih => exact (hwf _).2 _ hg c (ih hop)

/-- Raw Pointer & MMIO Confinement Theorem:
When raw pointer creation and MMIO are confined to `raw(Mem)` intrinsics (`@ptr_of`, `@ptr_mut`,
`@int_to_ptr`, `@volatile_read`, `@volatile_write`) with no int↔ptr `as` casts, no function
lacking `Cap.mem` (in particular, any pure safe function with `caps = []`) can ever transitively
forge a raw pointer or perform volatile MMIO. -/
theorem pure_safe_no_raw_ptr_or_mmio {P : IntrinsicProgram} (hwf : IntrinsicProgWellFormed P)
    {f g : FnId} (hnomem : Cap.mem ∉ (P f).caps)
    (hreach : IntrinsicCallsReach P f g) {op : ExprOp} (hop : op ∈ (P g).ops) :
    op.forgesRawPtrOrMMIO = false := by
  cases op with
  | safeArith => rfl
  | safeCastIntToInt => rfl
  | asmBlock => rfl
  | ffiCall => rfl
  | memIntrinsic m =>
      have hmem : Cap.mem ∈ (P f).caps :=
        intrinsic_cap_reach hwf hreach hop (by simp [ExprOp.requiredCaps])
      exact absurd hmem hnomem

/-! ## Part 5: Indirect Call Capability Confinement (Closures / Fn-Ptr / `dyn Interface`) -/

/-- Function declaration extended with indirect call targets (closures, fn pointers, `dyn`). -/
structure IndirectFnDecl where
  caps : CapSet
  rawEffects : List Cap
  directCallees : List FnId
  indirectTargets : List FnId
  deriving Repr

/-- Indirect-call program graph from `FnId` to `IndirectFnDecl`. -/
abbrev IndirectProgram := FnId → IndirectFnDecl

/-- Well-formedness: raw effects, direct callees, and indirect targets all stay confined
within the caller's declared capability set. -/
def IndirectCapsWellFormed (P : IndirectProgram) : Prop :=
  ∀ f : FnId,
    (∀ c ∈ (P f).rawEffects, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).directCallees, ∀ c ∈ (P g).caps, c ∈ (P f).caps) ∧
    (∀ g ∈ (P f).indirectTargets, ∀ c ∈ (P g).caps, c ∈ (P f).caps)

/-- Reflexive-transitive reachability through both direct and indirect call edges. -/
inductive IndirectReach (P : IndirectProgram) : FnId → FnId → Prop where
  | refl (f : FnId) : IndirectReach P f f
  | direct {f g h : FnId} : g ∈ (P f).directCallees → IndirectReach P g h → IndirectReach P f h
  | indirect {f g h : FnId} : g ∈ (P f).indirectTargets → IndirectReach P g h → IndirectReach P f h

/-- Indirect Call Capability Confinement Theorem:
Any `raw(c)` effect reachable from `f` through mixed direct and indirect calls is declared in
`(P f).caps`. -/
theorem stmt_cap_confinement_indirect_call_sound
    (P : IndirectProgram) (f g : FnId) (c : Cap) :
    IndirectCapsWellFormed P →
    IndirectReach P f g →
    c ∈ (P g).rawEffects →
    c ∈ (P f).caps := by
  intro hwf hreach heff
  induction hreach with
  | refl f => exact (hwf f).1 c heff
  | direct hg _ ih => exact (hwf _).2.1 _ hg c (ih heff)
  | indirect hg _ ih => exact (hwf _).2.2 _ hg c (ih heff)

/-- Positive witness: a concrete mixed direct → indirect call chain where the reachable raw
effect is properly confined within the caller's capability set. -/
theorem stmt_cap_confinement_indirect_call_positive_witness :
    ∃ (P : IndirectProgram) (f g : FnId) (c : Cap),
      IndirectCapsWellFormed P ∧
      IndirectReach P f g ∧
      c ∈ (P g).rawEffects ∧
      c ∈ (P f).caps := by
  let P : IndirectProgram := fun _ =>
    { caps := [.mem], rawEffects := [.mem], directCallees := [1], indirectTargets := [2] }
  refine ⟨P, 0, 2, .mem, ?_, ?_, ?_, ?_⟩
  · intro f'
    refine ⟨?_, ?_, ?_⟩ <;> simp [P]
  · refine .direct (f := 0) (g := 1) (h := 2) (by simp [P]) ?_
    exact .indirect (f := 1) (g := 2) (h := 2) (by simp [P]) (.refl 2)
  · simp [P]
  · simp [P]

/-- Negative counterexample: if the indirect-target confinement guard is dropped (only raw
effects and direct callees remain confined), an unchecked indirect target escalates `Cap.mem`
into a caller that does not declare it. -/
theorem stmt_cap_confinement_indirect_call_unchecked_target_witness :
    ∃ (P : IndirectProgram) (f g : FnId) (c : Cap),
      (∀ f : FnId,
        (∀ c ∈ (P f).rawEffects, c ∈ (P f).caps) ∧
        (∀ g ∈ (P f).directCallees, ∀ c ∈ (P g).caps, c ∈ (P f).caps)) ∧
      ¬ IndirectCapsWellFormed P ∧
      IndirectReach P f g ∧
      c ∈ (P g).rawEffects ∧
      c ∉ (P f).caps := by
  let P : IndirectProgram := fun n =>
    if n = 0 then
      { caps := [], rawEffects := [], directCallees := [], indirectTargets := [1] }
    else if n = 1 then
      { caps := [.mem], rawEffects := [.mem], directCallees := [], indirectTargets := [] }
    else
      { caps := [], rawEffects := [], directCallees := [], indirectTargets := [] }
  refine ⟨P, 0, 1, .mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro f'
    by_cases h0 : f' = 0
    · subst h0
      simp [P]
    · by_cases h1 : f' = 1
      · subst h1
        simp [P]
      · simp [P, h0, h1]
  · intro hwf
    have hmem : Cap.mem ∈ (P 0).caps :=
      (hwf 0).2.2 1 (by simp [P]) .mem (by simp [P])
    exact absurd hmem (by simp [P])
  · exact .indirect (f := 0) (g := 1) (h := 1) (by simp [P]) (.refl 1)
  · simp [P]
  · simp [P]

/-! ## Part 6: Multi-Step Concurrent Interleaving Disjoint Ownership -/

/-- Single scheduler action across threads: transfer a `Send` local by `sink`, or drop a local. -/
inductive SchedStep where
  | sinkXfer (tSrc : ThreadId) (xSrc : VarId) (tDst : ThreadId) (xDst : VarId)
  | dropLocal (t : ThreadId) (x : VarId)
  deriving DecidableEq, Repr

/-- Execute one scheduler step (`dropLocal` clears local binding and releases heap ownership). -/
def execSchedStep (st : ConcState) : SchedStep → Option ConcState
  | .sinkXfer tSrc xSrc tDst xDst => sinkTransfer st tSrc xSrc tDst xDst
  | .dropLocal t x =>
      match st.locals t x with
      | some (loc, _) =>
          some {
            heap := fun l => if l = loc then none else st.heap l
            locals := fun t' x' => if t' = t ∧ x' = x then none else st.locals t' x'
          }
      | none => none

/-- Execute an arbitrary finite concurrent interleaving trace. -/
def execSchedTrace (st : ConcState) : List SchedStep → Option ConcState
  | [] => some st
  | s :: rest =>
      match execSchedStep st s with
      | some st' => execSchedTrace st' rest
      | none => none

/-- `dropLocal` preserves disjoint single-thread heap ownership: the released heap cell is no
longer referenced by any remaining local binding. -/
private theorem dropLocal_preserves_disjoint
    {st : ConcState} {t : ThreadId} {x : VarId} {loc0 : Loc} {ty0 : Ty}
    (hinv : DisjointOwned st)
    (hloc : st.locals t x = some (loc0, ty0)) :
    DisjointOwned
      { heap := fun l => if l = loc0 then none else st.heap l
        locals := fun t' x' => if t' = t ∧ x' = x then none else st.locals t' x' } := by
  refine ⟨?_, ?_⟩
  · intro t' x' loc ty hloc'
    by_cases hsame : t' = t ∧ x' = x
    · simp [hsame] at hloc'
    · simp only [hsame, ↓reduceIte] at hloc'
      have hown := hinv.1 t' x' loc ty hloc'
      have hne : loc ≠ loc0 := by
        intro heq
        subst heq
        have heqpair := hinv.2 t' x' t x loc ty ty0 hloc' hloc
        exact hsame heqpair
      simp only [hne, ↓reduceIte]
      exact hown
  · intro t1 x1 t2 x2 loc ty1 ty2 h1 h2
    by_cases hs1 : t1 = t ∧ x1 = x
    · simp [hs1] at h1
    · simp only [hs1, ↓reduceIte] at h1
      by_cases hs2 : t2 = t ∧ x2 = x
      · simp [hs2] at h2
      · simp only [hs2, ↓reduceIte] at h2
        exact hinv.2 t1 x1 t2 x2 loc ty1 ty2 h1 h2

/-- Each single scheduler step preserves `DisjointOwned`. -/
private theorem execSchedStep_preserves_disjoint
    (st : ConcState) (s : SchedStep) {st' : ConcState}
    (hinv : DisjointOwned st) (hstep : execSchedStep st s = some st') :
    DisjointOwned st' := by
  cases s with
  | sinkXfer tSrc xSrc tDst xDst =>
      exact send_sink_preserves_disjoint_ownership hinv hstep
  | dropLocal t x =>
      unfold execSchedStep at hstep
      cases hloc : st.locals t x with
      | none => simp [hloc] at hstep
      | some p =>
          obtain ⟨loc0, ty0⟩ := p
          simp only [hloc] at hstep
          injection hstep with hst
          subst hst
          exact dropLocal_preserves_disjoint hinv hloc

/-- Multi-Step Concurrent Interleaving Disjointness Theorem:
Under any accepted finite concurrent trace of `sink` transfers and `dropLocal` actions,
single-thread exclusive heap ownership (`DisjointOwned`) is strictly preserved. -/
theorem stmt_send_sink_interleaving_disjoint_sound
    (st st' : ConcState) (trace : List SchedStep) :
    DisjointOwned st →
    execSchedTrace st trace = some st' →
    DisjointOwned st' := by
  intro hinv htrace
  induction trace generalizing st with
  | nil =>
      simp [execSchedTrace] at htrace
      subst htrace
      exact hinv
  | cons s rest ih =>
      simp only [execSchedTrace] at htrace
      cases hstep : execSchedStep st s with
      | none => simp [hstep] at htrace
      | some st1 =>
          simp only [hstep] at htrace
          exact ih st1 (execSchedStep_preserves_disjoint st s hinv hstep) htrace

/-- Concrete single-owner state used by the interleaving witnesses. -/
private def singleOwnerState (ty : Ty) : ConcState :=
  { heap := fun l => if l = 10 then some 0 else none
    locals := fun t x => if t = 0 ∧ x = 0 then some (10, ty) else none }

/-- The single-owner state satisfies `DisjointOwned` for any type. -/
private theorem singleOwnerState_disjoint (ty : Ty) :
    DisjointOwned (singleOwnerState ty) := by
  refine ⟨?_, ?_⟩
  · intro t x loc ty' hloc
    by_cases h : t = 0 ∧ x = 0
    · simp only [singleOwnerState, h] at hloc
      obtain ⟨rfl, _⟩ := hloc
      simp [singleOwnerState, h.1]
    · simp [h, singleOwnerState] at hloc
  · intro t1 x1 t2 x2 loc ty1 ty2 h1 h2
    by_cases h1' : t1 = 0 ∧ x1 = 0
    · by_cases h2' : t2 = 0 ∧ x2 = 0
      · exact ⟨h1'.1.trans h2'.1.symm, h1'.2.trans h2'.2.symm⟩
      · simp [h2', singleOwnerState] at h2
    · simp [h1', singleOwnerState] at h1

/-- Positive witness: a two-thread state where a `Send` binding is moved by `sinkXfer` and then
released by `dropLocal`; the entire interleaving trace is accepted and preserves `DisjointOwned`. -/
theorem stmt_send_sink_interleaving_disjoint_positive_witness :
    ∃ (st st' : ConcState) (trace : List SchedStep),
      DisjointOwned st ∧
      execSchedTrace st trace = some st' ∧
      DisjointOwned st' := by
  let st := singleOwnerState Ty.i64
  let trace : List SchedStep := [.sinkXfer 0 0 1 1, .dropLocal 1 1]
  have hinv : DisjointOwned st := singleOwnerState_disjoint Ty.i64
  have htrace : ∃ st' : ConcState, execSchedTrace st trace = some st' := by
    exact ⟨_, rfl⟩
  obtain ⟨st', htrace'⟩ := htrace
  refine ⟨st, st', trace, hinv, htrace', ?_⟩
  exact stmt_send_sink_interleaving_disjoint_sound st st' trace hinv htrace'

/-- Negative counterexample: transferring a non-`Send` value (`Ty.rawPtr`) across threads via
`sinkXfer` is rejected (`none`), so the unguarded trace cannot execute. -/
theorem stmt_send_sink_interleaving_non_send_rejected_witness :
    ∃ (st : ConcState) (trace : List SchedStep),
      DisjointOwned st ∧
      (∃ loc ty, st.locals 0 0 = some (loc, ty) ∧ ty.isSend = false) ∧
      execSchedTrace st trace = none := by
  let st := singleOwnerState (Ty.rawPtr Ty.i64)
  refine ⟨st, [.sinkXfer 0 0 1 1], singleOwnerState_disjoint _, ?_, ?_⟩
  · refine ⟨10, Ty.rawPtr Ty.i64, ?_, rfl⟩
    simp [st, singleOwnerState]
  · simp [execSchedTrace, execSchedStep, sinkTransfer, st, singleOwnerState, Ty.isSend]

/-! ## Part 7: Runtime Evaluation Step Has No Raw Pointer / MMIO Without `Mem` -/

/-- Runtime effect event emitted when executing an `ExprOp`. -/
inductive CapRuntimeEvent where
  | pureVal
  | rawPtrOrMmio
  deriving DecidableEq, Repr

/-- Operational evaluator for a single `ExprOp` guarded by caller capability set `caps`. -/
def evalCapOp (caps : CapSet) (op : ExprOp) : Option CapRuntimeEvent :=
  if op.forgesRawPtrOrMMIO then
    if caps.has .mem then some .rawPtrOrMmio else none
  else
    some .pureVal

/-- Runtime Evaluation Pureness Theorem:
For any well-formed `IntrinsicProgram`, a reachable op in a callee of a function lacking
`Cap.mem` evaluates under the caller's capability set to `.pureVal` and never to `.rawPtrOrMmio`. -/
theorem stmt_pure_eval_no_raw_ptr_or_mmio_sound
    (P : IntrinsicProgram) (f g : FnId) (op : ExprOp) :
    IntrinsicProgWellFormed P →
    Cap.mem ∉ (P f).caps →
    IntrinsicCallsReach P f g →
    op ∈ (P g).ops →
    evalCapOp (P f).caps op = some .pureVal ∧
    evalCapOp (P f).caps op ≠ some .rawPtrOrMmio := by
  intro hwf hnomem hreach hop
  have hsafe : op.forgesRawPtrOrMMIO = false :=
    pure_safe_no_raw_ptr_or_mmio hwf hnomem hreach hop
  simp [evalCapOp, hsafe]

/-- Positive witness: a pure program with no `Mem` capability evaluating an arithmetic op. -/
theorem stmt_pure_eval_no_raw_ptr_or_mmio_positive_witness :
    ∃ (P : IntrinsicProgram) (f g : FnId) (op : ExprOp),
      IntrinsicProgWellFormed P ∧
      Cap.mem ∉ (P f).caps ∧
      IntrinsicCallsReach P f g ∧
      op ∈ (P g).ops ∧
      evalCapOp (P f).caps op = some .pureVal ∧
      evalCapOp (P f).caps op ≠ some .rawPtrOrMmio := by
  let P : IntrinsicProgram := fun _ => { caps := [], ops := [.safeArith], callees := [] }
  refine ⟨P, 0, 0, .safeArith, ?_, ?_, .refl 0, ?_, ?_, ?_⟩
  · intro f'
    refine ⟨?_, ?_⟩
    · intro op hop c hc
      simp [P] at hop
      rw [hop] at hc
      simp [ExprOp.requiredCaps] at hc
    · intro g hg
      simp [P] at hg
  · simp [P]
  · simp [P]
  · simp [evalCapOp, ExprOp.forgesRawPtrOrMMIO]
  · simp [evalCapOp, ExprOp.forgesRawPtrOrMMIO]

/-- Negative witness: if the well-formedness guard is dropped, a pure function lacking `Mem`
calls a callee containing a `Cap.mem` intrinsic; the program is ill-formed and runtime
evaluation rejects the op (`none`), never classifying it as `.rawPtrOrMmio`. -/
theorem stmt_pure_eval_no_raw_ptr_or_mmio_unguarded_mem_intrinsic_witness :
    ∃ (P : IntrinsicProgram) (f g : FnId) (op : ExprOp),
      Cap.mem ∉ (P f).caps ∧
      IntrinsicCallsReach P f g ∧
      op ∈ (P g).ops ∧
      ¬ IntrinsicProgWellFormed P ∧
      evalCapOp (P f).caps op = none ∧
      evalCapOp (P f).caps op ≠ some .rawPtrOrMmio := by
  let P : IntrinsicProgram := fun n =>
    if n = 0 then
      { caps := [], ops := [], callees := [1] }
    else if n = 1 then
      { caps := [.mem], ops := [.memIntrinsic .intToPtr], callees := [] }
    else
      { caps := [], ops := [], callees := [] }
  refine ⟨P, 0, 1, .memIntrinsic .intToPtr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P]
  · exact .step (f := 0) (g := 1) (h := 1) (by simp [P]) (.refl 1)
  · simp [P]
  · intro hwf
    have hmem : Cap.mem ∈ (P 0).caps :=
      (hwf 0).2 1 (by simp [P]) .mem (by simp [P])
    simp [P] at hmem
  · simp [evalCapOp, P, ExprOp.forgesRawPtrOrMMIO, CapSet.has]
  · simp [evalCapOp, P, ExprOp.forgesRawPtrOrMMIO, CapSet.has]

end FermixFormal.Capabilities
