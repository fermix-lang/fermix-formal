import FermixFormal.MVS

/-!
# `FermixFormal.E2AnfExclusivity` — Suffix `.inout.` / `.sink.` ANF Desugaring Exclusivity

Formalizes `fermix#177` (E2 postfix binding annotations):

1. **Suffix/prefix desugaring equivalence (`suffix_resolve_eq_prefix`,
   `desugar_suffix_args_eq_prefix`)**:
   - A suffix-annotated argument `x.inout.` / `x.sink.` resolves to the exact same parameter
     mode and place as the prefix form `inout x` / `sink x`.
2. **Left-to-right ANF binding equivalence (`suffix_anf_equiv_prefix_anf`,
   `anfDesugar_bindings_left_to_right`)**:
   - Left-to-right ANF desugaring of a call normalizes every argument to a fresh temporary in
     source order (`temp_i = i`). Suffix `.inout.`/`.sink.` and prefix `inout`/`sink` produce
     the identical ANF binding list and call arguments.
3. **Exclusive mutable borrow and single-move exclusivity**:
   - `suffix_exclusive_iff_prefix`: suffix `.inout.` calls satisfy the MVS Law of Exclusivity
     iff the prefix form does, so aliasing any `.inout.` argument with another argument is
     rejected (`suffix_inout_no_alias_conflict`).
   - `suffix_sink_move_sequence_eq_prefix` and `suffix_sink_no_double_free`: suffix `.sink.`
     arguments desugar to the same left-to-right move sequence as prefix `sink`; distinct live
     sink roots are consumed exactly once (no double-free), and moving a consumed root again is
     rejected (`suffix_sink_repeated_move_rejected`).
-/

namespace FermixFormal.E2AnfExclusivity

open FermixFormal (VarId ParamMode)
open FermixFormal.MVS

/-! ## 1. Surface Syntax: Prefix `inout`/`sink` vs Suffix `.inout.`/`.sink.` -/

/-- E2 postfix annotation kinds. -/
inductive E2Annotation where
  | inout
  | sink
  deriving DecidableEq, Repr, BEq

/-- Map an E2 surface annotation to the Core-Fermix parameter mode. -/
def E2Annotation.toParamMode : E2Annotation → ParamMode
  | .inout => .inoutMode
  | .sink => .sinkMode

/-- Prefix-annotated call argument (`inout x`, `sink x`, or plain `x`). -/
inductive PrefixArg where
  | plain (place : Place)
  | annotated (mode : E2Annotation) (place : Place)
  deriving DecidableEq, Repr

/-- Postfix-annotated call argument (`x.inout.`, `x.sink.`, or plain `x`). -/
inductive SuffixArg where
  | plain (place : Place)
  | annotated (place : Place) (mode : E2Annotation)
  deriving DecidableEq, Repr

/-- Resolve a prefix-form argument to `(mode, place)`. -/
def PrefixArg.resolve : PrefixArg → ParamMode × Place
  | .plain p => (.letMode, p)
  | .annotated m p => (m.toParamMode, p)

/-- Resolve a suffix-form argument to `(mode, place)`. -/
def SuffixArg.resolve : SuffixArg → ParamMode × Place
  | .plain p => (.letMode, p)
  | .annotated p m => (m.toParamMode, p)

/-- Convert suffix surface syntax to the corresponding prefix surface syntax. -/
def SuffixArg.toPrefix : SuffixArg → PrefixArg
  | .plain p => .plain p
  | .annotated p m => .annotated m p

theorem suffix_resolve_eq_prefix_toPrefix (a : SuffixArg) :
    a.resolve = a.toPrefix.resolve := by
  cases a <;> rfl

/-- Resolve a list of `(mode, place)` pairs into MVS call arguments. -/
def resolveArgs (args : List (ParamMode × Place)) : List CallArg :=
  args.map (fun mp => ⟨mp.1, mp.2⟩)

/-- Desugar prefix-form call arguments into MVS call arguments. -/
def desugarPrefixArgs (args : List PrefixArg) : List CallArg :=
  resolveArgs (args.map PrefixArg.resolve)

/-- Desugar suffix-form call arguments into MVS call arguments. -/
def desugarSuffixArgs (args : List SuffixArg) : List CallArg :=
  resolveArgs (args.map SuffixArg.resolve)

theorem suffix_resolve_eq_prefix (args : List SuffixArg) :
    args.map SuffixArg.resolve = (args.map SuffixArg.toPrefix).map PrefixArg.resolve := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, suffix_resolve_eq_prefix_toPrefix, ih]

/-- **Suffix/Prefix Resolution Equivalence**: desugaring a call whose arguments use postfix
`.inout.` / `.sink.` produces exactly the same `CallArg` list as the prefix `inout` / `sink`
form. -/
theorem desugar_suffix_args_eq_prefix (args : List SuffixArg) :
    desugarSuffixArgs args = desugarPrefixArgs (args.map SuffixArg.toPrefix) := by
  unfold desugarSuffixArgs desugarPrefixArgs
  rw [suffix_resolve_eq_prefix]

/-! ## 2. Left-to-Right ANF Binding Desugaring -/

/-- A fresh ANF temporary binding its source place. -/
structure AnfBinding where
  temp : VarId
  source : Place
  deriving DecidableEq, Repr

/-- Result of left-to-right ANF call desugaring: ordered temporaries plus resolved call
arguments. -/
structure AnfCall where
  bindings : List AnfBinding
  args : List CallArg
  deriving DecidableEq, Repr

/-- Allocate sequential ANF temporaries in left-to-right argument order. -/
def anfBindingsAux (next : Nat) : List (ParamMode × Place) → List AnfBinding
  | [] => []
  | (_, p) :: rest => ⟨next, p⟩ :: anfBindingsAux (next + 1) rest

/-- Left-to-right ANF desugaring of resolved call arguments. -/
def anfDesugar (resolved : List (ParamMode × Place)) : AnfCall :=
  { bindings := anfBindingsAux 0 resolved
  , args := resolveArgs resolved }

/-- ANF-desugar prefix-form call arguments. -/
def desugarPrefixCall (args : List PrefixArg) : AnfCall :=
  anfDesugar (args.map PrefixArg.resolve)

/-- ANF-desugar suffix-form call arguments. -/
def desugarSuffixCall (args : List SuffixArg) : AnfCall :=
  anfDesugar (args.map SuffixArg.resolve)

theorem anfBindingsAux_length (next : Nat) (args : List (ParamMode × Place)) :
    (anfBindingsAux next args).length = args.length := by
  induction args generalizing next with
  | nil => rfl
  | cons a as ih => simp [anfBindingsAux, ih]

theorem anfBindingsAux_getElem_temp (next : Nat) (args : List (ParamMode × Place))
    (i : Nat) (h : i < args.length) :
    ((anfBindingsAux next args)[i]'(by rw [anfBindingsAux_length]; exact h)).temp =
      next + i := by
  induction args generalizing next i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => simp [anfBindingsAux]
    | succ i =>
      have hi : i < as.length := by simpa using h
      simp only [anfBindingsAux, List.getElem_cons_succ]
      rw [ih (next + 1) i hi]
      rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem anfBindingsAux_getElem_source (next : Nat) (args : List (ParamMode × Place))
    (i : Nat) (h : i < args.length) :
    ((anfBindingsAux next args)[i]'(by rw [anfBindingsAux_length]; exact h)).source =
      (args[i]'h).2 := by
  induction args generalizing next i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : i < as.length := by simpa using h
      simp only [anfBindingsAux, List.getElem_cons_succ]
      exact ih (next + 1) i hi

/-- Bindings are allocated strictly left-to-right: later arguments get larger temporaries. -/
def BindingsLeftToRight (bs : List AnfBinding) : Prop :=
  ∀ i j (hi : i < bs.length) (hj : j < bs.length),
    i < j → bs[i].temp < bs[j].temp

theorem anfDesugar_bindings_left_to_right (resolved : List (ParamMode × Place)) :
    BindingsLeftToRight (anfDesugar resolved).bindings := by
  intro i j hi hj hij
  dsimp only [anfDesugar] at hi hj ⊢
  rw [anfBindingsAux_length] at hi hj
  rw [anfBindingsAux_getElem_temp 0 resolved i hi,
    anfBindingsAux_getElem_temp 0 resolved j hj]
  simp only [Nat.zero_add]
  exact hij

/-- **Suffix/Prefix ANF Equivalence**: left-to-right ANF desugaring of suffix `.inout.` /
`.sink.` arguments yields the identical binding list and call arguments as the prefix form. -/
theorem suffix_anf_equiv_prefix_anf (args : List SuffixArg) :
    desugarSuffixCall args = desugarPrefixCall (args.map SuffixArg.toPrefix) := by
  unfold desugarSuffixCall desugarPrefixCall
  rw [suffix_resolve_eq_prefix]

/-! ## 3. Exclusive Mutable Borrow Preservation -/

/-- An ANF-desugared call satisfies the MVS Law of Exclusivity on its resolved arguments. -/
def AnfCall.exclusive (call : AnfCall) : Prop :=
  CallArgsExclusive call.args

/-- Suffix `.inout.` calls are MVS-exclusive iff their prefix `inout` counterparts are. -/
theorem suffix_exclusive_iff_prefix (args : List SuffixArg) :
    (desugarSuffixCall args).exclusive ↔
      (desugarPrefixCall (args.map SuffixArg.toPrefix)).exclusive := by
  rw [suffix_anf_equiv_prefix_anf]

/-- In an exclusive suffix-desugared call, an `.inout.` argument can never overlap any other
argument: this rules out both `inout × inout` and `inout × other` aliasing conflicts. -/
theorem suffix_inout_no_alias_conflict (args : List SuffixArg)
    (hex : (desugarSuffixCall args).exclusive)
    {i j : Nat} (hi : i < (desugarSuffixCall args).args.length)
    (hj : j < (desugarSuffixCall args).args.length)
    (hne : i ≠ j)
    (hov : Place.overlaps ((desugarSuffixCall args).args[i]).place
      ((desugarSuffixCall args).args[j]).place = true) :
    (desugarSuffixCall args).args[i].mode ≠ .inoutMode ∧
      (desugarSuffixCall args).args[j].mode ≠ .inoutMode :=
  exclusivity_forbids_rw_and_ww_alias hex hne hov

/-! ## 4. Single-Move `sink` Exclusivity and No Double-Free -/

/-- Extract the roots of all `sink` arguments of an ANF-desugared call in left-to-right
argument order. -/
def anfSinkRoots (call : AnfCall) : List VarId :=
  call.args.filterMap
    (fun a => if a.mode = .sinkMode then some a.place.root else none)

/-- Sink move roots produced by desugaring suffix-form arguments. -/
def desugarSuffixSinkRoots (args : List SuffixArg) : List VarId :=
  anfSinkRoots (desugarSuffixCall args)

/-- **Suffix/Prefix Sink Move Order Equivalence**: suffix `.sink.` arguments desugar to the
same left-to-right move sequence as prefix `sink` arguments. -/
theorem suffix_sink_move_sequence_eq_prefix (args : List SuffixArg) :
    desugarSuffixSinkRoots args =
      anfSinkRoots (desugarPrefixCall (args.map SuffixArg.toPrefix)) := by
  unfold desugarSuffixSinkRoots
  rw [suffix_anf_equiv_prefix_anf]

/-- Execute a left-to-right sequence of sink moves on a store; moving an already-moved
(absent) root fails. -/
def execMoves (σ : Store) : List VarId → Option Store
  | [] => some σ
  | x :: xs =>
      match σ x with
      | some _ => execMoves (σ.set x none) xs
      | none => none

theorem execMoves_append (σ : Store) (xs ys : List VarId) :
    execMoves σ (xs ++ ys) =
      match execMoves σ xs with
      | some σ' => execMoves σ' ys
      | none => none := by
  induction xs generalizing σ with
  | nil => simp [execMoves]
  | cons x xs ih =>
    simp only [List.cons_append, execMoves]
    cases h : σ x with
    | none => simp
    | some v => simp [ih]

theorem execMoves_preserves_other (σ : Store) (xs : List VarId) (y : VarId)
    (hy : y ∉ xs) (σ' : Store) (h : execMoves σ xs = some σ') :
    σ' y = σ y := by
  induction xs generalizing σ with
  | nil =>
    simp [execMoves] at h
    cases h
    rfl
  | cons x xs ih =>
    have hyx : y ≠ x := by
      intro heq
      subst heq
      exact hy (by simp)
    have hyxs : y ∉ xs := by
      intro hm
      exact hy (by simp [hm])
    simp only [execMoves] at h
    cases hx : σ x with
    | none => simp [hx] at h
    | some v =>
      simp only [hx] at h
      have hset : (σ.set x none) y = σ y := by simp [Store.set, hyx]
      rw [← hset]
      exact ih (σ.set x none) hyxs h

theorem execMoves_preserves_none (σ : Store) (xs : List VarId) (z : VarId)
    (hz : σ z = none) (σ' : Store) (h : execMoves σ xs = some σ') :
    σ' z = none := by
  induction xs generalizing σ with
  | nil =>
    simp [execMoves] at h
    cases h
    exact hz
  | cons x xs ih =>
    simp only [execMoves] at h
    cases hx : σ x with
    | none => simp [hx] at h
    | some v =>
      simp only [hx] at h
      have hzx : z ≠ x := by
        intro heq
        subst heq
        simp [hz] at hx
      have hset : (σ.set x none) z = none := by
        simp [Store.set, hzx, hz]
      exact ih (σ.set x none) hset h

theorem execMoves_contains_none (σ : Store) (xs : List VarId) (x : VarId)
    (hx : x ∈ xs) (σ' : Store) (h : execMoves σ xs = some σ') :
    σ' x = none := by
  induction xs generalizing σ with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [execMoves] at h
    cases hy : σ y with
    | none => simp [hy] at h
    | some v =>
      simp only [hy] at h
      cases hx with
      | inl hxy =>
        rw [hxy]
        exact execMoves_preserves_none (σ.set y none) ys y (by simp [Store.set]) σ' h
      | inr hmem => exact ih (σ.set y none) hmem h

/-- **Single-Move Consume Soundness**: executing distinct live sink roots consumes each root
exactly once and leaves all non-sink roots untouched. -/
theorem execMoves_nodup_live (σ : Store) (xs : List VarId) (hnd : xs.Nodup)
    (hlive : ∀ x ∈ xs, σ x ≠ none) :
    ∃ σ', execMoves σ xs = some σ' ∧
      (∀ x ∈ xs, σ' x = none) ∧
      (∀ y ∉ xs, σ' y = σ y) := by
  induction xs generalizing σ with
  | nil => exact ⟨σ, rfl, by simp, by simp⟩
  | cons x xs ih =>
    have hxmem : x ∈ x :: xs := by simp
    have hxlive : σ x ≠ none := hlive x hxmem
    have hxnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    cases hσ : σ x with
    | none => exact absurd hσ hxlive
    | some v =>
      have hlive' : ∀ y ∈ xs, (σ.set x none) y ≠ none := by
        intro y hy
        have hyx : y ≠ x := by
          intro heq
          subst heq
          exact hxnot hy
        simp [Store.set, hyx]
        exact hlive y (by simp [hy])
      obtain ⟨σ', hres, hnone, hother⟩ := ih (σ.set x none) hnd' hlive'
      refine ⟨σ', ?_, ?_, ?_⟩
      · simp [execMoves, hσ, hres]
      · intro y hy
        simp only [List.mem_cons] at hy
        cases hy with
        | inl hyx =>
          rw [hyx]
          simpa [Store.set] using hother x hxnot
        | inr hymem => exact hnone y hymem
      · intro y hy
        have hyx : y ≠ x := by
          intro heq
          subst heq
          exact hy (by simp)
        have hyxs : y ∉ xs := by
          intro hm
          exact hy (by simp [hm])
        simpa [Store.set, hyx] using hother y hyxs

/-- **No Double-Free**: moving a root that appears in the desugared sink sequence and then
moving it a second time is rejected (returns `none`). -/
theorem execMoves_double_move_fails (σ : Store) (xs : List VarId) (x : VarId)
    (hx : x ∈ xs) (_hlive : σ x ≠ none) :
    execMoves σ (xs ++ [x]) = none := by
  rw [execMoves_append]
  cases h : execMoves σ xs with
  | none => simp
  | some σ' =>
    have hnone : σ' x = none := execMoves_contains_none σ xs x hx σ' h
    simp [execMoves, hnone]

/-- Suffix `.sink.` arguments consume every distinct live sink root exactly once. -/
theorem suffix_sink_no_double_free (args : List SuffixArg) (σ : Store)
    (hnd : (desugarSuffixSinkRoots args).Nodup)
    (hlive : ∀ x ∈ desugarSuffixSinkRoots args, σ x ≠ none) :
    ∃ σ', execMoves σ (desugarSuffixSinkRoots args) = some σ' ∧
      (∀ x ∈ desugarSuffixSinkRoots args, σ' x = none) ∧
      (∀ y ∉ desugarSuffixSinkRoots args, σ' y = σ y) :=
  execMoves_nodup_live σ _ hnd hlive

/-- Re-moving any consumed suffix `.sink.` root is rejected as a double move. -/
theorem suffix_sink_repeated_move_rejected (args : List SuffixArg) (σ : Store) (x : VarId)
    (hx : x ∈ desugarSuffixSinkRoots args)
    (hlive : σ x ≠ none) :
    execMoves σ (desugarSuffixSinkRoots args ++ [x]) = none :=
  execMoves_double_move_fails σ _ x hx hlive

/-! ## 5. Concrete Suffix `.inout.` / `.sink.` Witnesses -/

/-- Concrete kernel-checked resolution witness: suffix `.inout.` / `.sink.` desugar to the
exact same modes and places as prefix `inout` / `sink`. -/
theorem suffix_annotation_resolution_witness :
    let p : Place := ⟨7, [3]⟩
    let inoutArgs : List SuffixArg := [.annotated p .inout]
    let sinkArgs : List SuffixArg := [.annotated p .sink]
    desugarSuffixArgs inoutArgs = [⟨.inoutMode, p⟩] ∧
    desugarSuffixArgs sinkArgs = [⟨.sinkMode, p⟩] ∧
    desugarPrefixArgs [PrefixArg.annotated .inout p] = [⟨.inoutMode, p⟩] ∧
    desugarPrefixArgs [PrefixArg.annotated .sink p] = [⟨.sinkMode, p⟩] := by
  decide

/-- Concrete witness: two suffix `.inout.` arguments aliasing the same place violate MVS
exclusivity. -/
theorem suffix_inout_alias_rejected_witness :
    ¬ (desugarSuffixCall
      [.annotated ⟨0, []⟩ .inout, .annotated ⟨0, []⟩ .inout]).exclusive := by
  intro hex
  have h := hex 0 1 (by decide) (by decide) (by decide) (Or.inl rfl)
  simp [Place.overlaps, Place.isPrefix, desugarSuffixCall, anfDesugar, resolveArgs,
    SuffixArg.resolve, E2Annotation.toParamMode] at h

end FermixFormal.E2AnfExclusivity
