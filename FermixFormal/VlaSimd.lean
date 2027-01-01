/-!
# `FermixFormal.VlaSimd` — Vector Length Agnostic (VLA) SIMD Active-Lane Bounds & Equivalence (`fermix#639`, ADR-16)

Pure-kernel Lean 4 formalization (zero external dependencies) of the portable VLA SIMD loop
contract defined in `SPEC.md` §3.14, `docs/CORE_IR.md` §12, and ADR-16 (`fermix#639`):

1. **`vsetvl(rem)` active-lane bound invariant**:
   - Models `vsetvl vlenMax rem := min vlenMax rem`.
   - Proves `rem = 0 → vsetvl vlenMax rem = 0` (`vsetvl_zero_right`),
     and for any positive hardware vector capacity `vlenMax > 0` and remaining length `rem > 0`,
     `1 ≤ vsetvl vlenMax rem ∧ vsetvl vlenMax rem ≤ rem` (`vsetvl_active_lane_bound`),
     plus strict loop termination progress `rem - vsetvl vlenMax rem < rem` (`vsetvl_strict_progress`).
2. **Zero-tail slice-bounds safety (`FMX_TRAP_OOB`-safe by construction)**:
   - For any slice window `off + rem ≤ n`, every active lane `i < vsetvl vlenMax rem` satisfies
     `off + i < n` (`vsetvl_active_lane_in_bounds`), and advancing `(off, rem)` by `vl` preserves
     `(off + vl) + (rem - vl) ≤ n` (`vsetvl_remaining_slice_valid`).
   - Proves checked slice reads (`checkedGet`) on active lanes always succeed (`some _`) with
     zero out-of-bounds traps (`vsetvl_checkedGet_eq_some`).
3. **Hardware-width-independent scalar-vs-vector equivalence**:
   - Defines a general active-lane schedule predicate `ValidVlSchedule` capturing *any* tier
     satisfying `1 ≤ vl ≤ rem` when `rem > 0` (native RVV 1.0 / ARM SVE2, fixed-width AVX2/NEON
     with masked/scalar tail, and scalar C23 fallback).
   - Proves by well-founded recursion on `rem` that chunked `map`, `zipWith`, and `foldl`
     loops produce the **exact same result** as scalar iteration for every valid schedule, and
     specializes immediately to `vsetvl vlenMax` for **every** `vlenMax > 0`
     (`vlaMapLoop_eq_scalar`, `vlaZipWithLoop_eq_scalar`, `vlaFoldLoop_eq_scalar`,
     `vlaSliceMap_eq_scalar`).
   - Derives width-independence corollaries showing any two positive hardware capacities
     `w1 > 0` and `w2 > 0` (independent of concrete 128/256/512-bit register widths) compute
     bit-identical results (`vlaMapLoop_width_independent`, `vlaZipWithLoop_width_independent`,
     `vlaFoldLoop_width_independent`, `vlaSliceMap_width_independent`).
4. **Executable concrete witnesses (`vlenMax ∈ {1, 3, 4, 8, 16}`)**:
   - Kernel-checked `decide` witnesses verifying `vsetvl` bounds and identical `map`/`zipWith`/`foldl`
     outputs on a non-power-of-two slice across widths `1, 3, 4, 8, 16` (no `native_decide`).
-/

namespace FermixFormal.VlaSimd

/-! ## 1. `vsetvl(rem)` Model & Active-Lane Bound Invariants -/

/-- Portable `vsetvl(rem)` active-lane count for target hardware vector capacity `vlenMax`
and remaining slice length `rem`. -/
def vsetvl (vlenMax rem : Nat) : Nat :=
  min vlenMax rem

/-- When no elements remain (`rem = 0`), `vsetvl` returns `0` active lanes. -/
theorem vsetvl_zero_right (vlenMax : Nat) : vsetvl vlenMax 0 = 0 := by
  simp [vsetvl]

/-- Degenerate zero capacity yields `0` active lanes. -/
theorem vsetvl_zero_left (rem : Nat) : vsetvl 0 rem = 0 := by
  simp [vsetvl]

/-- Active lane count never exceeds the remaining slice length (`vl ≤ rem`). -/
theorem vsetvl_le_rem (vlenMax rem : Nat) : vsetvl vlenMax rem ≤ rem := by
  unfold vsetvl
  exact Nat.min_le_right vlenMax rem

/-- Active lane count never exceeds the hardware vector capacity (`vl ≤ vlenMax`). -/
theorem vsetvl_le_vlenMax (vlenMax rem : Nat) : vsetvl vlenMax rem ≤ vlenMax := by
  unfold vsetvl
  exact Nat.min_le_left vlenMax rem

/-- For positive capacity and non-empty remaining slice, at least one lane is active. -/
theorem vsetvl_pos_of_pos {vlenMax rem : Nat} (hv : 0 < vlenMax) (hr : 0 < rem) :
    0 < vsetvl vlenMax rem := by
  unfold vsetvl
  omega

/-- **Core `vsetvl(rem)` Active-Lane Bound Invariant**:
For any positive hardware vector capacity `vlenMax > 0` and remaining slice length `rem > 0`,
`vl = vsetvl vlenMax rem` satisfies `1 ≤ vl ∧ vl ≤ rem`. -/
theorem vsetvl_active_lane_bound {vlenMax rem : Nat} (hv : 0 < vlenMax) (hr : 0 < rem) :
    1 ≤ vsetvl vlenMax rem ∧ vsetvl vlenMax rem ≤ rem := by
  unfold vsetvl
  omega

/-- For `vlenMax > 0`, `vsetvl` returns `0` if and only if the remaining slice is empty. -/
theorem vsetvl_eq_zero_iff {vlenMax rem : Nat} (hv : 0 < vlenMax) :
    vsetvl vlenMax rem = 0 ↔ rem = 0 := by
  unfold vsetvl
  omega

/-- Every iteration either processes a full hardware vector (`vl = vlenMax`) or consumes the
entire remaining slice (`vl = rem`), requiring zero separate scalar tail. -/
theorem vsetvl_full_or_tail (vlenMax rem : Nat) :
    vsetvl vlenMax rem = vlenMax ∨ vsetvl vlenMax rem = rem := by
  unfold vsetvl
  omega

/-- Strict termination measure decrease for every non-empty VLA loop step. -/
theorem vsetvl_strict_progress {vlenMax rem : Nat} (hv : 0 < vlenMax) (hr : 0 < rem) :
    rem - vsetvl vlenMax rem < rem := by
  unfold vsetvl
  omega

/-! ## 2. Zero-Tail Slice-Bounds Safety (`FMX_TRAP_OOB`-Free by Construction) -/

/-- Checked slice read returning `none` on out-of-bounds access (`FMX_TRAP_OOB`). -/
def checkedGet {α : Type} (xs : List α) (idx : Nat) : Option α :=
  xs[idx]?

/-- Every active lane `i < vsetvl vlenMax rem` lies strictly inside a valid slice window
`off + rem ≤ n`. -/
theorem vsetvl_active_lane_in_bounds {vlenMax n off rem i : Nat}
    (hslice : off + rem ≤ n) (hi : i < vsetvl vlenMax rem) :
    off + i < n := by
  have hle : vsetvl vlenMax rem ≤ rem := vsetvl_le_rem vlenMax rem
  omega

/-- Advancing `(off, rem)` by `vl = vsetvl vlenMax rem` preserves the slice-window invariant. -/
theorem vsetvl_remaining_slice_valid {vlenMax n off rem : Nat}
    (hslice : off + rem ≤ n) :
    (off + vsetvl vlenMax rem) + (rem - vsetvl vlenMax rem) ≤ n := by
  have hle : vsetvl vlenMax rem ≤ rem := vsetvl_le_rem vlenMax rem
  omega

/-- Combined zero-tail safety contract for a `vsetvl`-bound slice loop step. -/
theorem vsetvl_zero_tail_invariant {vlenMax n off rem : Nat}
    (hv : 0 < vlenMax) (hslice : off + rem ≤ n) :
    (rem = 0 → vsetvl vlenMax rem = 0) ∧
    (0 < rem →
      1 ≤ vsetvl vlenMax rem ∧
      vsetvl vlenMax rem ≤ rem ∧
      (∀ i, i < vsetvl vlenMax rem → off + i < n) ∧
      (off + vsetvl vlenMax rem) + (rem - vsetvl vlenMax rem) ≤ n) := by
  refine ⟨fun h0 => by subst h0; exact vsetvl_zero_right vlenMax, fun hr => ?_⟩
  refine ⟨(vsetvl_active_lane_bound hv hr).1, (vsetvl_active_lane_bound hv hr).2, ?_, ?_⟩
  · intro i hi
    exact vsetvl_active_lane_in_bounds hslice hi
  · exact vsetvl_remaining_slice_valid hslice

/-- Every active-lane checked slice read succeeds without `FMX_TRAP_OOB`. -/
theorem vsetvl_checkedGet_eq_some {α : Type} (xs : List α)
    {vlenMax off rem i : Nat}
    (hslice : off + rem ≤ xs.length) (hi : i < vsetvl vlenMax rem) :
    checkedGet xs (off + i) = some (xs[off + i]'(vsetvl_active_lane_in_bounds hslice hi)) := by
  unfold checkedGet
  exact List.getElem?_eq_getElem (vsetvl_active_lane_in_bounds hslice hi)

/-- Checked prefix load of the active `vl` lanes never traps when `off + rem ≤ xs.length`. -/
def vlaCheckedPrefixLoad {α : Type} (xs : List α) (off vl : Nat) : Option (List α) :=
  if off + vl ≤ xs.length then some ((xs.drop off).take vl) else none

/-- Active-lane prefix load always succeeds (`some`) with exact length `vl`. -/
theorem vlaCheckedPrefixLoad_eq_some {α : Type} (xs : List α)
    {vlenMax off rem : Nat} (hslice : off + rem ≤ xs.length) :
    let vl := vsetvl vlenMax rem
    vlaCheckedPrefixLoad xs off vl = some ((xs.drop off).take vl) ∧
    ((xs.drop off).take vl).length = vl := by
  have hle : vsetvl vlenMax rem ≤ rem := vsetvl_le_rem vlenMax rem
  have hbound : off + vsetvl vlenMax rem ≤ xs.length := by omega
  constructor
  · simp [vlaCheckedPrefixLoad, hbound]
  · simp only [List.length_take, List.length_drop]
    omega

/-! ## 3. Active-Lane Schedule Abstraction (Three-Tier Lowering Contract) -/

/-- A valid active-lane step schedule returns `0` when `rem = 0` and satisfies
`1 ≤ chooseVl rem ≤ rem` whenever `rem > 0`.
Every ADR-16 lowering tier (RVV 1.0 / ARM SVE2 native VLA, AVX2 / NEON masked or tail-looped
fixed-width SIMD, and ISO C23 scalar fallback) satisfies this predicate. -/
def ValidVlSchedule (chooseVl : Nat → Nat) : Prop :=
  (∀ rem, 0 < rem → 1 ≤ chooseVl rem ∧ chooseVl rem ≤ rem) ∧ chooseVl 0 = 0

/-- For every positive vector width `vlenMax > 0`, `vsetvl vlenMax` is a valid schedule. -/
theorem vsetvl_valid_schedule {vlenMax : Nat} (hv : 0 < vlenMax) :
    ValidVlSchedule (vsetvl vlenMax) :=
  ⟨fun _ hr => vsetvl_active_lane_bound hv hr, vsetvl_zero_right vlenMax⟩

/-- Scalar fallback (`vl = min 1 rem`) is a valid schedule. -/
theorem scalar_valid_schedule : ValidVlSchedule (vsetvl 1) :=
  vsetvl_valid_schedule (by decide)

/-! ## 4. Hardware-Width-Independent Scalar-vs-Vector Equivalence -/

/-- Chunked lane-wise `map` driven by any `ValidVlSchedule`, terminating by strong induction
(well-founded recursion) on remaining slice length `xs.length` with zero separate scalar tail. -/
def schedMapLoop {α β : Type} (chooseVl : Nat → Nat) (hsched : ValidVlSchedule chooseVl)
    (f : α → β) (xs : List α) : List β :=
  if _h : xs.length = 0 then
    []
  else
    let vl := chooseVl xs.length
    (xs.take vl).map f ++ schedMapLoop chooseVl hsched f (xs.drop vl)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have hpos : 0 < xs.length := Nat.pos_of_ne_zero _h
  have hvl := hsched.1 xs.length hpos
  omega

/-- Chunked lane-wise `zipWith` driven by any `ValidVlSchedule`. -/
def schedZipWithLoop {α β γ : Type} (chooseVl : Nat → Nat) (hsched : ValidVlSchedule chooseVl)
    (f : α → β → γ) (xs : List α) (ys : List β) : List γ :=
  let rem := min xs.length ys.length
  if _h : rem = 0 then
    []
  else
    let vl := chooseVl rem
    List.zipWith f (xs.take vl) (ys.take vl) ++
      schedZipWithLoop chooseVl hsched f (xs.drop vl) (ys.drop vl)
termination_by min xs.length ys.length
decreasing_by
  simp only [List.length_drop]
  have hpos : 0 < min xs.length ys.length := Nat.pos_of_ne_zero _h
  have hvl := hsched.1 (min xs.length ys.length) hpos
  omega

/-- Chunked lane-wise left `fold` driven by any `ValidVlSchedule`. -/
def schedFoldLoop {α β : Type} (chooseVl : Nat → Nat) (hsched : ValidVlSchedule chooseVl)
    (f : β → α → β) (acc : β) (xs : List α) : β :=
  if _h : xs.length = 0 then
    acc
  else
    let vl := chooseVl xs.length
    schedFoldLoop chooseVl hsched f ((xs.take vl).foldl f acc) (xs.drop vl)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have hpos : 0 < xs.length := Nat.pos_of_ne_zero _h
  have hvl := hsched.1 xs.length hpos
  omega

/-- **Schedule-Independent `map` Equivalence**:
Any valid active-lane schedule (zero-tail chunked loop) equals scalar `List.map`. -/
theorem schedMapLoop_eq_scalar {α β : Type} (chooseVl : Nat → Nat)
    (hsched : ValidVlSchedule chooseVl) (f : α → β) (xs : List α) :
    schedMapLoop chooseVl hsched f xs = xs.map f := by
  rw [schedMapLoop]
  split
  · next h0 =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at h0
  · next hne =>
    dsimp only
    rw [schedMapLoop_eq_scalar chooseVl hsched f (xs.drop (chooseVl xs.length)),
      ← List.map_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have hpos : 0 < xs.length := Nat.pos_of_ne_zero (by assumption)
  have hvl := hsched.1 xs.length hpos
  omega

private theorem zipWith_take_append_drop {α β γ : Type} (f : α → β → γ)
    (xs : List α) (ys : List β) (k : Nat) :
    List.zipWith f (xs.take k) (ys.take k) ++ List.zipWith f (xs.drop k) (ys.drop k) =
      List.zipWith f xs ys := by
  induction k generalizing xs ys with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases ys with
      | nil => simp
      | cons y ys =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.zipWith_cons_cons,
          List.cons_append]
        exact congrArg (f x y :: ·) (ih xs ys)

/-- **Schedule-Independent `zipWith` Equivalence**:
Any valid active-lane schedule equals scalar `List.zipWith`. -/
theorem schedZipWithLoop_eq_scalar {α β γ : Type} (chooseVl : Nat → Nat)
    (hsched : ValidVlSchedule chooseVl) (f : α → β → γ) (xs : List α) (ys : List β) :
    schedZipWithLoop chooseVl hsched f xs ys = List.zipWith f xs ys := by
  rw [schedZipWithLoop]
  dsimp only
  split
  · next h0 =>
    cases xs with
    | nil => simp
    | cons _ _ =>
      cases ys with
      | nil => simp
      | cons _ _ => simp at h0
  · next hne =>
    rw [schedZipWithLoop_eq_scalar chooseVl hsched f
      (xs.drop (chooseVl (min xs.length ys.length)))
      (ys.drop (chooseVl (min xs.length ys.length))), zipWith_take_append_drop]
termination_by min xs.length ys.length
decreasing_by
  simp only [List.length_drop]
  have hpos : 0 < min xs.length ys.length := Nat.pos_of_ne_zero (by assumption)
  have hvl := hsched.1 (min xs.length ys.length) hpos
  omega

/-- **Schedule-Independent `foldl` Equivalence**:
Any valid active-lane schedule equals scalar `List.foldl`. -/
theorem schedFoldLoop_eq_scalar {α β : Type} (chooseVl : Nat → Nat)
    (hsched : ValidVlSchedule chooseVl) (f : β → α → β) (acc : β) (xs : List α) :
    schedFoldLoop chooseVl hsched f acc xs = xs.foldl f acc := by
  rw [schedFoldLoop]
  split
  · next h0 =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at h0
  · next hne =>
    dsimp only
    rw [schedFoldLoop_eq_scalar chooseVl hsched f
      ((xs.take (chooseVl xs.length)).foldl f acc) (xs.drop (chooseVl xs.length)),
      ← List.foldl_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have hpos : 0 < xs.length := Nat.pos_of_ne_zero (by assumption)
  have hvl := hsched.1 xs.length hpos
  omega

/-! ## 5. Specialization to `vsetvl vlenMax` & Hardware-Width Independence -/

/-- `vsetvl`-chunked lane-wise `map` loop with zero separate scalar tail. -/
def vlaMapLoop {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax) (f : α → β)
    (xs : List α) : List β :=
  schedMapLoop (vsetvl vlenMax) (vsetvl_valid_schedule hv) f xs

/-- `vsetvl`-chunked lane-wise `zipWith` loop with zero separate scalar tail. -/
def vlaZipWithLoop {α β γ : Type} (vlenMax : Nat) (hv : 0 < vlenMax) (f : α → β → γ)
    (xs : List α) (ys : List β) : List γ :=
  schedZipWithLoop (vsetvl vlenMax) (vsetvl_valid_schedule hv) f xs ys

/-- `vsetvl`-chunked lane-wise left `fold` loop with zero separate scalar tail. -/
def vlaFoldLoop {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax) (f : β → α → β)
    (acc : β) (xs : List α) : β :=
  schedFoldLoop (vsetvl vlenMax) (vsetvl_valid_schedule hv) f acc xs

/-- **Scalar-vs-Vector `map` Equivalence** for every positive hardware width `vlenMax > 0`. -/
theorem vlaMapLoop_eq_scalar {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : α → β) (xs : List α) :
    vlaMapLoop vlenMax hv f xs = xs.map f :=
  schedMapLoop_eq_scalar (vsetvl vlenMax) (vsetvl_valid_schedule hv) f xs

/-- **Hardware-Width-Independent `map` Theorem**: any two positive vector widths `w1, w2 > 0`
produce identical outputs on every input slice. -/
theorem vlaMapLoop_width_independent {α β : Type}
    (w1 w2 : Nat) (hw1 : 0 < w1) (hw2 : 0 < w2) (f : α → β) (xs : List α) :
    vlaMapLoop w1 hw1 f xs = vlaMapLoop w2 hw2 f xs := by
  rw [vlaMapLoop_eq_scalar, vlaMapLoop_eq_scalar]

/-- **Scalar-vs-Vector `zipWith` Equivalence** for every positive hardware width `vlenMax > 0`. -/
theorem vlaZipWithLoop_eq_scalar {α β γ : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : α → β → γ) (xs : List α) (ys : List β) :
    vlaZipWithLoop vlenMax hv f xs ys = List.zipWith f xs ys :=
  schedZipWithLoop_eq_scalar (vsetvl vlenMax) (vsetvl_valid_schedule hv) f xs ys

/-- **Hardware-Width-Independent `zipWith` Theorem**. -/
theorem vlaZipWithLoop_width_independent {α β γ : Type}
    (w1 w2 : Nat) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (f : α → β → γ) (xs : List α) (ys : List β) :
    vlaZipWithLoop w1 hw1 f xs ys = vlaZipWithLoop w2 hw2 f xs ys := by
  rw [vlaZipWithLoop_eq_scalar, vlaZipWithLoop_eq_scalar]

/-- **Scalar-vs-Vector `foldl` Equivalence** for every positive hardware width `vlenMax > 0`. -/
theorem vlaFoldLoop_eq_scalar {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : β → α → β) (acc : β) (xs : List α) :
    vlaFoldLoop vlenMax hv f acc xs = xs.foldl f acc :=
  schedFoldLoop_eq_scalar (vsetvl vlenMax) (vsetvl_valid_schedule hv) f acc xs

/-- **Hardware-Width-Independent `foldl` Theorem**. -/
theorem vlaFoldLoop_width_independent {α β : Type}
    (w1 w2 : Nat) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (f : β → α → β) (acc : β) (xs : List α) :
    vlaFoldLoop w1 hw1 f acc xs = vlaFoldLoop w2 hw2 f acc xs := by
  rw [vlaFoldLoop_eq_scalar, vlaFoldLoop_eq_scalar]

/-! ## 6. Explicit `(off, rem)` Slice-Cursor VLA Loop (SPEC §3.14 Form) -/

/-- Imperative-style cursor loop matching SPEC §3.14:
`while rem > 0 { vl = vsetvl(rem); process(slice[off .. off + vl]); off += vl; rem -= vl; }`.
Each active lane access is statically bounded by `hslice : off + rem ≤ xs.length`. -/
def vlaSliceMap {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax) (f : α → β)
    (xs : List α) (off rem : Nat) (hslice : off + rem ≤ xs.length) : List β :=
  if _hr : rem = 0 then
    []
  else
    let vl := vsetvl vlenMax rem
    let hnext : (off + vl) + (rem - vl) ≤ xs.length := vsetvl_remaining_slice_valid hslice
    ((xs.drop off).take vl).map f ++
      vlaSliceMap vlenMax hv f xs (off + vl) (rem - vl) hnext
termination_by rem
decreasing_by
  exact vsetvl_strict_progress hv (Nat.pos_of_ne_zero _hr)

/-- Explicit cursor loop equivalence against the scalar sub-slice `(xs.drop off).take rem`. -/
theorem vlaSliceMap_eq_scalar {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : α → β) (xs : List α) (off rem : Nat) (hslice : off + rem ≤ xs.length) :
    vlaSliceMap vlenMax hv f xs off rem hslice = ((xs.drop off).take rem).map f := by
  rw [vlaSliceMap]
  split
  · next h0 => subst h0; simp
  · next hne =>
    dsimp only
    have hle : vsetvl vlenMax rem ≤ rem := vsetvl_le_rem vlenMax rem
    have hnext : (off + vsetvl vlenMax rem) + (rem - vsetvl vlenMax rem) ≤ xs.length :=
      vsetvl_remaining_slice_valid hslice
    rw [vlaSliceMap_eq_scalar vlenMax hv f xs (off + vsetvl vlenMax rem)
      (rem - vsetvl vlenMax rem) hnext]
    rw [← List.map_append]
    congr 1
    have hsplit : (xs.drop off).take rem =
        (xs.drop off).take (vsetvl vlenMax rem) ++
        ((xs.drop off).drop (vsetvl vlenMax rem)).take (rem - vsetvl vlenMax rem) := by
      have hk := List.take_add (l := xs.drop off) (i := vsetvl vlenMax rem)
        (j := rem - vsetvl vlenMax rem)
      rw [Nat.add_sub_cancel' hle] at hk
      exact hk
    rw [hsplit, List.drop_drop]
termination_by rem
decreasing_by
  exact vsetvl_strict_progress hv (Nat.pos_of_ne_zero (by assumption))

/-- Width independence for the explicit `(off, rem)` slice-cursor VLA loop. -/
theorem vlaSliceMap_width_independent {α β : Type}
    (w1 w2 : Nat) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (f : α → β) (xs : List α) (off rem : Nat) (hslice : off + rem ≤ xs.length) :
    vlaSliceMap w1 hw1 f xs off rem hslice = vlaSliceMap w2 hw2 f xs off rem hslice := by
  rw [vlaSliceMap_eq_scalar, vlaSliceMap_eq_scalar]

/-! ## 7. Structurally Recursive Executable Hook & Multi-Width Witnesses (`vlenMax ∈ {1, 3, 4, 8, 16}`) -/

/-- Fuel-driven executable `vsetvl`-chunked `map` loop (reduces directly in the Lean kernel
under `decide` without unfolding `WellFounded.fix`). -/
def vlaMapExec {α β : Type} (vlenMax : Nat) (f : α → β) : Nat → List α → List β
  | 0, _ => []
  | fuel + 1, xs =>
    if xs.isEmpty then []
    else
      let vl := vsetvl vlenMax xs.length
      (xs.take vl).map f ++ vlaMapExec vlenMax f fuel (xs.drop vl)

/-- Fuel-driven executable `vsetvl`-chunked `zipWith` loop. -/
def vlaZipWithExec {α β γ : Type} (vlenMax : Nat) (f : α → β → γ) :
    Nat → List α → List β → List γ
  | 0, _, _ => []
  | fuel + 1, xs, ys =>
    let rem := min xs.length ys.length
    if rem == 0 then []
    else
      let vl := vsetvl vlenMax rem
      List.zipWith f (xs.take vl) (ys.take vl) ++
        vlaZipWithExec vlenMax f fuel (xs.drop vl) (ys.drop vl)

/-- Fuel-driven executable `vsetvl`-chunked left `fold` loop. -/
def vlaFoldExec {α β : Type} (vlenMax : Nat) (f : β → α → β) :
    Nat → β → List α → β
  | 0, acc, _ => acc
  | fuel + 1, acc, xs =>
    if xs.isEmpty then acc
    else
      let vl := vsetvl vlenMax xs.length
      vlaFoldExec vlenMax f fuel ((xs.take vl).foldl f acc) (xs.drop vl)

/-- Executable `vlaMapExec` agrees identically with `vlaMapLoop` whenever `xs.length ≤ fuel`. -/
theorem vlaMapExec_eq_vlaMapLoop {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : α → β) (fuel : Nat) (xs : List α) (hfuel : xs.length ≤ fuel) :
    vlaMapExec vlenMax f fuel xs = vlaMapLoop vlenMax hv f xs := by
  induction fuel generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [vlaMapExec, vlaMapLoop, schedMapLoop]
    simp
  | succ fuel ih =>
    rw [vlaMapExec, vlaMapLoop, schedMapLoop]
    cases xs with
    | nil => simp
    | cons x rest =>
      have hpos : 0 < vsetvl vlenMax (rest.length + 1) :=
        vsetvl_pos_of_pos hv (Nat.succ_pos _)
      have hdrop : ((x :: rest).drop (vsetvl vlenMax (rest.length + 1))).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        omega
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte]
      rw [ih _ hdrop]
      rfl

/-- Executable `vlaZipWithExec` agrees identically with `vlaZipWithLoop` when
`min xs.length ys.length ≤ fuel`. -/
theorem vlaZipWithExec_eq_vlaZipWithLoop {α β γ : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : α → β → γ) (fuel : Nat) (xs : List α) (ys : List β)
    (hfuel : min xs.length ys.length ≤ fuel) :
    vlaZipWithExec vlenMax f fuel xs ys = vlaZipWithLoop vlenMax hv f xs ys := by
  induction fuel generalizing xs ys with
  | zero =>
    have hmin0 : min xs.length ys.length = 0 := by omega
    rw [vlaZipWithExec, vlaZipWithLoop, schedZipWithLoop]
    dsimp only
    simp [hmin0]
  | succ fuel ih =>
    rw [vlaZipWithExec, vlaZipWithLoop, schedZipWithLoop]
    dsimp only
    by_cases h0 : min xs.length ys.length = 0
    · simp [h0]
    · have hbeq : (min xs.length ys.length == 0) = false := by
        simp [h0]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, h0, ↓reduceDIte]
      have hpos : 0 < vsetvl vlenMax (min xs.length ys.length) :=
        vsetvl_pos_of_pos hv (Nat.pos_of_ne_zero h0)
      have hdrop : min (xs.drop (vsetvl vlenMax (min xs.length ys.length))).length
          (ys.drop (vsetvl vlenMax (min xs.length ys.length))).length ≤ fuel := by
        simp only [List.length_drop]
        omega
      rw [ih _ _ hdrop]
      rfl

/-- Executable `vlaFoldExec` agrees identically with `vlaFoldLoop` when `xs.length ≤ fuel`. -/
theorem vlaFoldExec_eq_vlaFoldLoop {α β : Type} (vlenMax : Nat) (hv : 0 < vlenMax)
    (f : β → α → β) (fuel : Nat) (acc : β) (xs : List α) (hfuel : xs.length ≤ fuel) :
    vlaFoldExec vlenMax f fuel acc xs = vlaFoldLoop vlenMax hv f acc xs := by
  induction fuel generalizing acc xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [vlaFoldExec, vlaFoldLoop, schedFoldLoop]
    simp
  | succ fuel ih =>
    rw [vlaFoldExec, vlaFoldLoop, schedFoldLoop]
    cases xs with
    | nil => simp
    | cons x rest =>
      have hpos : 0 < vsetvl vlenMax (rest.length + 1) :=
        vsetvl_pos_of_pos hv (Nat.succ_pos _)
      have hdrop : ((x :: rest).drop (vsetvl vlenMax (rest.length + 1))).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        omega
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte]
      rw [ih _ _ hdrop]
      rfl

/-- Kernel-checked `vsetvl` bound and zero-tail witness across widths `1, 3, 4, 8, 16`. -/
theorem vsetvl_bounds_witness :
    (vsetvl 1 0 = 0 ∧ vsetvl 4 0 = 0 ∧ vsetvl 16 0 = 0) ∧
    (vsetvl 1 7 = 1 ∧ 1 ≤ vsetvl 1 7 ∧ vsetvl 1 7 ≤ 7) ∧
    (vsetvl 3 7 = 3 ∧ 1 ≤ vsetvl 3 7 ∧ vsetvl 3 7 ≤ 7) ∧
    (vsetvl 4 7 = 4 ∧ 1 ≤ vsetvl 4 7 ∧ vsetvl 4 7 ≤ 7) ∧
    (vsetvl 8 7 = 7 ∧ 1 ≤ vsetvl 8 7 ∧ vsetvl 8 7 ≤ 7) ∧
    (vsetvl 16 7 = 7 ∧ 1 ≤ vsetvl 16 7 ∧ vsetvl 16 7 ≤ 7) := by
  decide

/-- Concrete executable `map` equivalence witness over a 7-element slice for
`vlenMax = 1, 3, 4, 8, 16` (reduced directly by the Lean kernel via `decide`). -/
theorem vla_map_width_equiv_witness :
    let xs : List (BitVec 32) := [1, 2, 3, 4, 5, 6, 7].map (BitVec.ofNat 32)
    let f : BitVec 32 → BitVec 32 := fun x => x * 3 + 1
    let expected := xs.map f
    vlaMapExec 1 f 7 xs = expected ∧
    vlaMapExec 3 f 7 xs = expected ∧
    vlaMapExec 4 f 7 xs = expected ∧
    vlaMapExec 8 f 7 xs = expected ∧
    vlaMapExec 16 f 7 xs = expected := by
  decide

/-- Concrete executable `zipWith` equivalence witness over 7-element slices for
`vlenMax = 1, 3, 4, 8, 16` (reduced directly by the Lean kernel via `decide`). -/
theorem vla_zip_width_equiv_witness :
    let xs : List (BitVec 32) := [10, 20, 30, 40, 50, 60, 70].map (BitVec.ofNat 32)
    let ys : List (BitVec 32) := [1, 2, 3, 4, 5, 6, 7].map (BitVec.ofNat 32)
    let f : BitVec 32 → BitVec 32 → BitVec 32 := (· + ·)
    let expected := List.zipWith f xs ys
    vlaZipWithExec 1 f 7 xs ys = expected ∧
    vlaZipWithExec 3 f 7 xs ys = expected ∧
    vlaZipWithExec 4 f 7 xs ys = expected ∧
    vlaZipWithExec 8 f 7 xs ys = expected ∧
    vlaZipWithExec 16 f 7 xs ys = expected := by
  decide

/-- Concrete executable `foldl` equivalence witness over a 7-element slice for
`vlenMax = 1, 3, 4, 8, 16` (reduced directly by the Lean kernel via `decide`). -/
theorem vla_fold_width_equiv_witness :
    let xs : List (BitVec 32) := [1, 2, 3, 4, 5, 6, 7].map (BitVec.ofNat 32)
    let f : BitVec 32 → BitVec 32 → BitVec 32 := (· + ·)
    let expected : BitVec 32 := BitVec.ofNat 32 28
    vlaFoldExec 1 f 7 0 xs = expected ∧
    vlaFoldExec 3 f 7 0 xs = expected ∧
    vlaFoldExec 4 f 7 0 xs = expected ∧
    vlaFoldExec 8 f 7 0 xs = expected ∧
    vlaFoldExec 16 f 7 0 xs = expected := by
  decide

/-- Concrete explicit-cursor slice witness (`off = 2, rem = 5` in a 9-element slice)
across widths `1, 3, 4, 8, 16`. -/
theorem vla_slice_cursor_equiv_witness :
    let xs : List (BitVec 32) := [0, 1, 2, 3, 4, 5, 6, 7, 8].map (BitVec.ofNat 32)
    let f : BitVec 32 → BitVec 32 := fun x => x ^^^ 0xFF
    let expected := ((xs.drop 2).take 5).map f
    vlaSliceMap 1 (by decide) f xs 2 5 (by decide) = expected ∧
    vlaSliceMap 3 (by decide) f xs 2 5 (by decide) = expected ∧
    vlaSliceMap 4 (by decide) f xs 2 5 (by decide) = expected ∧
    vlaSliceMap 8 (by decide) f xs 2 5 (by decide) = expected ∧
    vlaSliceMap 16 (by decide) f xs 2 5 (by decide) = expected := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact vlaSliceMap_eq_scalar _ _ _ _ _ _ _

/-! ## 8. Unsigned 64-bit `vsetvlU64` Range Soundness (`fermix#698`) -/

/-- Exact 64-bit unsigned `vsetvl_u(uint64_t)` active-lane calculation matching
`__fmx_vsetvl_u` from `fermix#698`: returns `0` if `rem == 0 || maxVl == 0`,
else `min(rem, maxVl)`. -/
def vsetvlU64 (rem maxVl : UInt64) : UInt64 :=
  if rem == 0 || maxVl == 0 then 0
  else if rem < maxVl then rem else maxVl

/-- `vsetvlU64` matches the pure `Nat` specification `vsetvl maxVl.toNat rem.toNat`. -/
theorem vsetvlU64_toNat_eq_vsetvl (rem maxVl : UInt64) :
    (vsetvlU64 rem maxVl).toNat = vsetvl maxVl.toNat rem.toNat := by
  unfold vsetvlU64 vsetvl
  by_cases hrem : rem == 0
  · have hrem0 : rem.toNat = 0 := by
      have : rem = 0 := by simpa using hrem
      simp [this]
    simp [hrem, hrem0]
  · by_cases hmax : maxVl == 0
    · have hmax0 : maxVl.toNat = 0 := by
        have : maxVl = 0 := by simpa using hmax
        simp [this]
      simp [hrem, hmax, hmax0]
    · simp only [hrem, hmax, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : rem < maxVl
      · have hltN : rem.toNat < maxVl.toNat := by
          simpa [UInt64.lt_iff_toNat_lt] using hlt
        simp only [hlt, ↓reduceIte]
        omega
      · have hgeN : maxVl.toNat ≤ rem.toNat := by
          have : ¬ (rem.toNat < maxVl.toNat) := by
            simpa [UInt64.lt_iff_toNat_lt] using hlt
          omega
        simp only [hlt, ↓reduceIte]
        omega

/-- Active lane count returned by `vsetvlU64` never exceeds `rem`. -/
theorem vsetvlU64_le_rem (rem maxVl : UInt64) :
    (vsetvlU64 rem maxVl).toNat ≤ rem.toNat := by
  rw [vsetvlU64_toNat_eq_vsetvl]
  exact vsetvl_le_rem maxVl.toNat rem.toNat

/-- Active lane count returned by `vsetvlU64` never exceeds `maxVl`. -/
theorem vsetvlU64_le_maxVl (rem maxVl : UInt64) :
    (vsetvlU64 rem maxVl).toNat ≤ maxVl.toNat := by
  rw [vsetvlU64_toNat_eq_vsetvl]
  exact vsetvl_le_vlenMax maxVl.toNat rem.toNat

/-- For positive `rem` and positive `maxVl`, `vsetvlU64` yields at least one active lane. -/
theorem vsetvlU64_pos_of_pos {rem maxVl : UInt64}
    (hrem : 0 < rem.toNat) (hmax : 0 < maxVl.toNat) :
    0 < (vsetvlU64 rem maxVl).toNat := by
  rw [vsetvlU64_toNat_eq_vsetvl]
  exact vsetvl_pos_of_pos hmax hrem

/-- High-bit preservation (`fermix#698`): when `rem.toNat ≥ 2^63` (i.e. above `Int64.max`)
and `0 < maxVl.toNat ≤ 64`, unsigned `vsetvlU64` returns `maxVl` rather than wrapping to `0`
as signed `int64_t <= 0` comparison does. -/
theorem vsetvlU64_high_bit_preserved {rem maxVl : UInt64}
    (hhigh : rem.toNat ≥ 2 ^ 63) (hpos : 0 < maxVl.toNat) (hle : maxVl.toNat ≤ 64) :
    (vsetvlU64 rem maxVl).toNat = maxVl.toNat := by
  rw [vsetvlU64_toNat_eq_vsetvl]
  unfold vsetvl
  omega

/-- Monotonicity of `vsetvlU64` in the remaining length `rem`. -/
theorem vsetvlU64_mono_rem {rem₁ rem₂ maxVl : UInt64}
    (hle : rem₁.toNat ≤ rem₂.toNat) :
    (vsetvlU64 rem₁ maxVl).toNat ≤ (vsetvlU64 rem₂ maxVl).toNat := by
  rw [vsetvlU64_toNat_eq_vsetvl, vsetvlU64_toNat_eq_vsetvl]
  unfold vsetvl
  omega

/-- Kernel-checked concrete witness: at `rem = 2^63` (which signed `int64_t` treats as
negative) and `maxVl = 16`, `vsetvlU64` returns `16` instead of `0`. -/
theorem vsetvlU64_high_bit_witness :
    let rem : UInt64 := UInt64.ofNat (2 ^ 63)
    let maxVl : UInt64 := 16
    rem.toNat ≥ 2 ^ 63 ∧ vsetvlU64 rem maxVl = maxVl ∧ (vsetvlU64 rem maxVl).toNat = 16 := by
  decide

/-! ## 9. General Dependent-Step Policy, Associative Reduction & `E6002` Storage Rejection (`fermix#639`) -/

/-- Valid active-lane step policy returning a subtype witness `1 ≤ vl ≤ rem` for every `rem > 0`.
Generalizes fixed `min vlen rem` to non-minimal RVV `vsetvl` policies (e.g. balanced half-split
`vl = ⌈rem / 2⌉`). -/
abbrev VlStepPolicy : Type :=
  (rem : Nat) → rem > 0 → { vl : Nat // 1 ≤ vl ∧ vl ≤ rem }

/-- Canonical fixed-capacity `vsetvl` step policy (`vl = min vlen rem`) for any `vlen ≥ 1`. -/
def vsetvlStep (vlen : Nat) (h_vlen : 1 ≤ vlen) : VlStepPolicy :=
  fun rem hr => ⟨vsetvl vlen rem, vsetvl_active_lane_bound h_vlen hr⟩

/-- Balanced half-split RVV `vsetvl` policy (`vl = ⌈rem / 2⌉ = (rem + 1) / 2`), demonstrating
non-minimal active-lane selection is also admissible. -/
def halfSplitStep : VlStepPolicy :=
  fun rem hr => ⟨(rem + 1) / 2, by omega, by omega⟩

/-- General `FMX_TRAP_OOB` safety for any valid active-lane count `1 ≤ vl ≤ rem` where
`rem = len - off` and `off < len`: every active lane `j < vl` satisfies `off + j < len`. -/
theorem active_lane_in_bounds_of_vl_le {len off vl j : Nat}
    (hoff : off < len) (hvl : 1 ≤ vl ∧ vl ≤ len - off) (hj : j < vl) :
    off + j < len := by
  omega

/-- Strict termination progress for any dependent `VlStepPolicy`. -/
theorem vlStep_strict_progress (step : VlStepPolicy) {rem : Nat} (hr : rem > 0) :
    rem - (step rem hr).val < rem := by
  have h := (step rem hr).property
  omega

/-- Chunked VLA `map` parameterized directly by a dependent `VlStepPolicy`. -/
def vlaMap {α β : Type} (f : α → β) (step : VlStepPolicy) (xs : List α) : List β :=
  if h : xs.length > 0 then
    let vl := (step xs.length h).val
    (xs.take vl).map f ++ vlaMap f step (xs.drop vl)
  else
    []
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  exact vlStep_strict_progress step h

/-- **Abstract-Policy Vector-vs-Scalar `map` Equivalence**:
`vlaMap f step xs = xs.map f` for *any* valid `vsetvl` policy `step` (including `vsetvlStep vlen`
for every `vlen ≥ 1` and `halfSplitStep`). -/
theorem vlaMap_eq_scalar {α β : Type} (f : α → β) (step : VlStepPolicy) (xs : List α) :
    vlaMap f step xs = xs.map f := by
  rw [vlaMap]
  split
  · next hpos =>
    dsimp only
    rw [vlaMap_eq_scalar f step (xs.drop (step xs.length hpos).val),
      ← List.map_append, List.take_append_drop]
  · next hnot =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hnot
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  exact vlStep_strict_progress step (by assumption)

/-- Chunked VLA `foldl` parameterized directly by a dependent `VlStepPolicy`. -/
def vlaFoldl {α β : Type} (f : β → α → β) (step : VlStepPolicy) (acc : β) (xs : List α) : β :=
  if h : xs.length > 0 then
    let vl := (step xs.length h).val
    vlaFoldl f step ((xs.take vl).foldl f acc) (xs.drop vl)
  else
    acc
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  exact vlStep_strict_progress step h

/-- **Abstract-Policy Vector-vs-Scalar `foldl` Equivalence**. -/
theorem vlaFoldl_eq_scalar {α β : Type} (f : β → α → β) (step : VlStepPolicy)
    (acc : β) (xs : List α) :
    vlaFoldl f step acc xs = xs.foldl f acc := by
  rw [vlaFoldl]
  split
  · next hpos =>
    dsimp only
    rw [vlaFoldl_eq_scalar f step ((xs.take (step xs.length hpos).val).foldl f acc)
      (xs.drop (step xs.length hpos).val), ← List.foldl_append, List.take_append_drop]
  · next hnot =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hnot
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  exact vlStep_strict_progress step (by assumption)

/-- Chunked associative horizontal reduction: computes each `vl`-lane chunk's partial reduction
independently from `init` and combines the chunk result with `op` into the running accumulator. -/
def vlaReduceAssoc {α : Type} (op : α → α → α) (init : α) (step : VlStepPolicy)
    (acc : α) (xs : List α) : α :=
  if h : xs.length > 0 then
    let vl := (step xs.length h).val
    let chunk := (xs.take vl).foldl op init
    vlaReduceAssoc op init step (op acc chunk) (xs.drop vl)
  else
    acc
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  exact vlStep_strict_progress step h

/-- **Width-Independent Associative Reduction Equivalence**:
For any associative binary operator `op` with two-sided identity `init`, horizontal chunked
reduction matches scalar `List.foldl op acc xs` for *every* valid `vsetvl` policy `step`. -/
theorem vlaReduceAssoc_eq_foldl {α : Type} (op : α → α → α) (init : α)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_left_id : ∀ a, op init a = a)
    (h_right_id : ∀ a, op a init = a)
    (step : VlStepPolicy) (acc : α) (xs : List α) :
    vlaReduceAssoc op init step acc xs = xs.foldl op acc := by
  have shift : ∀ (ys : List α) (a : α), ys.foldl op a = op a (ys.foldl op init) := by
    intro ys
    induction ys with
    | nil => intro a; simp [h_right_id]
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih (op a y), ih (op init y), h_left_id, h_assoc]
  rw [vlaReduceAssoc]
  split
  · next hpos =>
    dsimp only
    rw [vlaReduceAssoc_eq_foldl op init h_assoc h_left_id h_right_id step
      (op acc ((xs.take (step xs.length hpos).val).foldl op init))
      (xs.drop (step xs.length hpos).val)]
    rw [← shift (xs.take (step xs.length hpos).val) acc,
      ← List.foldl_append, List.take_append_drop]
  · next hnot =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hnot
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  exact vlStep_strict_progress step (by assumption)

/-- **Width-Independent `Nat` Sum Reduction** across any two valid `vsetvl` policies. -/
theorem vlaNatSum_eq_foldl (step : VlStepPolicy) (xs : List Nat) :
    vlaReduceAssoc (· + ·) 0 step 0 xs = xs.foldl (· + ·) 0 :=
  vlaReduceAssoc_eq_foldl (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero step 0 xs

/-- **Width-Independent `Nat` Dot Product** via `List.zipWith (· * ·)` and `vlaReduceAssoc`. -/
theorem vlaDotNat_width_independent (s1 s2 : VlStepPolicy) (xs ys : List Nat) :
    vlaReduceAssoc (· + ·) 0 s1 0 (List.zipWith (· * ·) xs ys) =
    vlaReduceAssoc (· + ·) 0 s2 0 (List.zipWith (· * ·) xs ys) := by
  rw [vlaNatSum_eq_foldl, vlaNatSum_eq_foldl]

/-- **Width-Independent `Int` Sum Reduction** across any two valid `vsetvl` policies. -/
theorem vlaIntSum_eq_foldl (step : VlStepPolicy) (xs : List Int) :
    vlaReduceAssoc (· + ·) 0 step 0 xs = xs.foldl (· + ·) 0 :=
  vlaReduceAssoc_eq_foldl (· + ·) 0 Int.add_assoc Int.zero_add Int.add_zero step 0 xs

/-- Kernel-checked `decide` witness verifying balanced `halfSplitStep` matches `vsetvlStep 4`
and scalar `List.map` on a 7-element list. -/
theorem vla_halfSplit_vs_fixed_witness :
    let xs : List Nat := [1, 2, 3, 4, 5, 6, 7]
    let f : Nat → Nat := fun x => x * 3 + 1
    vlaMap f halfSplitStep xs = xs.map f ∧
    vlaMap f (vsetvlStep 4 (by decide)) xs = xs.map f :=
  ⟨vlaMap_eq_scalar _ _ _, vlaMap_eq_scalar _ _ _⟩

/-! ### Sizeless VLA Storage Context Rejection Witness (`E6002`) -/

/-- Storage / ABI contexts where a sizeless VLA vector type may appear. -/
inductive SimdStorageContext where
  | registerOnly
  | structField
  | sizeofQuery
  | cAbiBoundary
  | fmx1Boundary
  deriving DecidableEq, Repr

/-- Sizeless VLA types are permitted *only* in register-only contexts; all sized-layout
and ABI-boundary contexts are rejected (`E6002`). -/
def vlaAllowed : SimdStorageContext → Bool
  | .registerOnly => true
  | .structField => false
  | .sizeofQuery => false
  | .cAbiBoundary => false
  | .fmx1Boundary => false

/-- **`E6002` Sizeless Storage Rejection Witness**:
`vlaAllowed ctx = true` if and only if `ctx = .registerOnly`. -/
theorem vlaAllowed_eq_true_iff (ctx : SimdStorageContext) :
    vlaAllowed ctx = true ↔ ctx = .registerOnly := by
  cases ctx <;> decide

/-- Every non-register-only context is deterministically rejected (`vlaAllowed ctx = false`). -/
theorem vlaRejected_of_ne_registerOnly {ctx : SimdStorageContext}
    (hne : ctx ≠ .registerOnly) : vlaAllowed ctx = false := by
  cases ctx <;> simp_all [vlaAllowed]

end FermixFormal.VlaSimd
