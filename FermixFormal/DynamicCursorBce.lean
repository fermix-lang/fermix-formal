/-!
# `FermixFormal.DynamicCursorBce` — Dynamic Cursor-Guard BCE Propagation & Fixed-Width LE/Wildcopy Intrinsics

Formalizes the pure-kernel soundness and unsoundness-witness metatheory for
`fermix-lang/fermix#102`:

1. **Dynamic Cursor-Guard Remaining-Length Invariant**:
   - `cursor_guard_offset_in_bounds`: under `CursorGuard pos K len` (`pos + K ≤ len`) and
     constant offset `c < K`, proves `pos + c < len`.
   - `cursor_guard_bce_read_equiv`: eliding `fmx_idx_check` for `slice[pos + c]` is
     observationally equivalent to checked byte indexing.
   - `cursor_guard_advance_preserves` and `cursor_guard_advance_offset_in_bounds`: advancing
     the dynamic cursor by `step ≤ K` preserves the remaining margin `K - step`.
2. **Fixed-Width Unaligned Little-Endian Load Safety (`@load_u16_le`, `@load_u32_le`, `@load_u64_le`)**:
   - `fixed_width_load_bytes_in_bounds`: `off + width ≤ len` implies every accessed byte
     `off + j` (`j < width`) is in-bounds.
   - `uncheckedLoadLeNat_lt_pow`: the assembled `width`-byte little-endian value fits in
     `8 * width` bits without truncation.
   - `checked_load_le_eq_unchecked`, `load_u16_le_sound`, `load_u32_le_sound`,
     `load_u64_le_sound`: equivalence between checked byte-by-byte LE assembly and unchecked
     fixed-width LE load (`memcpy(..., 2/4/8)`).
3. **Fixed-Width Wildcopy Safety (`@copy_8`, `@copy_16`) & LZ4-Style Hot-Loop Invariant**:
   - `wildcopy_bytes_in_bounds`, `uncheckedWildcopy_length`, `checked_wildcopy_eq_unchecked`,
     `wildcopy_preserves_outside`, `wildcopy_writes_window`: under `srcOff + width ≤ srcLen`
     and `dstOff + width ≤ dstLen`, every read/write byte is in-bounds, checked and unchecked
     wildcopies agree, length is preserved, the target window receives exact source bytes, and
     all bytes outside `[dstOff, dstOff + width)` remain unchanged.
   - `copy_8_sound` (`@copy_8`, `width = 8`) and `copy_16_sound` (`@copy_16`, `width = 16`).
   - `lz4_hot_loop_discharges_all_intrinsics`: the single LZ4-style hot-loop guard
     `ip + 16 ≤ srcLen ∧ op + 32 ≤ dstLen` discharges `@load_u16_le`, `@load_u32_le`,
     `@load_u64_le`, `@copy_8`, `@copy_16`, and cursor byte reads with zero runtime bounds checks.
4. **Unsoundness Counterexample Witnesses**:
   - `cursor_guard_violated_oob_witness` (`pos + K > len`),
   - `cursor_offset_exceeds_margin_oob_witness` (`c ≥ K`),
   - `load_le_violated_guard_oob_witness` (`off + width > len` for `u16`/`u32`/`u64`),
   - `wildcopy_violated_guard_oob_witness` (`srcOff + width > srcLen` or `dstOff + width > dstLen`
     for `@copy_8`/`@copy_16`).
-/

namespace FermixFormal.DynamicCursorBce

/-! ## 1. Dynamic Cursor-Guard Remaining-Length Invariant -/

/-- Dynamic cursor remaining-length guard: at least `margin` bytes remain from `pos` in a slice
of length `len`. -/
def CursorGuard (pos margin len : Nat) : Prop :=
  pos + margin ≤ len

/-- Checked single-byte slice read (`fmx_idx_check`): returns `none` on out-of-bounds. -/
def checkedReadByte (buf : List UInt8) (idx : Nat) : Option UInt8 :=
  buf[idx]?

/-- Unchecked single-byte slice read (total model after BCE elision; default byte `0` is never
observed when in-bounds). -/
def uncheckedReadByte (buf : List UInt8) (idx : Nat) : UInt8 :=
  buf.getD idx 0

/-- Helper: in-bounds checked byte read equals `some` of the unchecked byte read. -/
theorem checkedReadByte_eq_some_unchecked (buf : List UInt8) (idx : Nat) (h : idx < buf.length) :
    checkedReadByte buf idx = some (uncheckedReadByte buf idx) := by
  simp [checkedReadByte, uncheckedReadByte, List.getD_eq_getElem?_getD, h]

/-- Soundness of eliding `fmx_idx_check` for `slice[pos + c]`:
given `pos + K ≤ len` and `c < K`, `pos + c < len`. -/
theorem cursor_guard_offset_in_bounds (pos K len c : Nat)
    (hguard : CursorGuard pos K len) (hc : c < K) :
    pos + c < len := by
  unfold CursorGuard at hguard
  omega

/-- Observational equivalence of checked and unchecked indexing at `pos + c` under `CursorGuard`. -/
theorem cursor_guard_bce_read_equiv (buf : List UInt8) (pos K c : Nat)
    (hguard : CursorGuard pos K buf.length) (hc : c < K) :
    checkedReadByte buf (pos + c) = some (uncheckedReadByte buf (pos + c)) :=
  checkedReadByte_eq_some_unchecked buf (pos + c)
    (cursor_guard_offset_in_bounds pos K buf.length c hguard hc)

/-- Cursor advancement preservation: advancing `pos` by `step ≤ K` preserves remaining margin
`K - step`. -/
theorem cursor_guard_advance_preserves (pos K len step : Nat)
    (hguard : CursorGuard pos K len) (hstep : step ≤ K) :
    CursorGuard (pos + step) (K - step) len := by
  unfold CursorGuard at hguard ⊢
  omega

/-- Post-advancement offset safety: after advancing `pos` by `step ≤ K`, any offset `c < K - step`
remains in-bounds. -/
theorem cursor_guard_advance_offset_in_bounds (pos K len step c : Nat)
    (hguard : CursorGuard pos K len) (hstep : step ≤ K) (hc : c < K - step) :
    (pos + step) + c < len :=
  cursor_guard_offset_in_bounds (pos + step) (K - step) len c
    (cursor_guard_advance_preserves pos K len step hguard hstep) hc

/-! ## 2. Fixed-Width Unaligned LE Load Safety (`@load_u16_le`, `@load_u32_le`, `@load_u64_le`) -/

/-- Checked byte-by-byte little-endian assembly of `width` bytes starting at `off`.
Returns `none` if any byte access traps out-of-bounds. -/
def checkedLoadLeNat (buf : List UInt8) (off : Nat) : Nat → Option Nat
  | 0 => some 0
  | w + 1 => do
      let b ← checkedReadByte buf off
      let rest ← checkedLoadLeNat buf (off + 1) w
      pure (b.toNat + 256 * rest)

/-- Unchecked fixed-width little-endian load (`memcpy(..., width)` in LE byte order). -/
def uncheckedLoadLeNat (buf : List UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (uncheckedReadByte buf off).toNat + 256 * uncheckedLoadLeNat buf (off + 1) w

/-- Checked `@load_u16_le` (width = 2). -/
def checkedLoadU16Le (buf : List UInt8) (off : Nat) : Option UInt16 :=
  (checkedLoadLeNat buf off 2).map UInt16.ofNat

/-- Unchecked `@load_u16_le` (width = 2). -/
def uncheckedLoadU16Le (buf : List UInt8) (off : Nat) : UInt16 :=
  UInt16.ofNat (uncheckedLoadLeNat buf off 2)

/-- Checked `@load_u32_le` (width = 4). -/
def checkedLoadU32Le (buf : List UInt8) (off : Nat) : Option UInt32 :=
  (checkedLoadLeNat buf off 4).map UInt32.ofNat

/-- Unchecked `@load_u32_le` (width = 4). -/
def uncheckedLoadU32Le (buf : List UInt8) (off : Nat) : UInt32 :=
  UInt32.ofNat (uncheckedLoadLeNat buf off 4)

/-- Checked `@load_u64_le` (width = 8). -/
def checkedLoadU64Le (buf : List UInt8) (off : Nat) : Option UInt64 :=
  (checkedLoadLeNat buf off 8).map UInt64.ofNat

/-- Unchecked `@load_u64_le` (width = 8). -/
def uncheckedLoadU64Le (buf : List UInt8) (off : Nat) : UInt64 :=
  UInt64.ofNat (uncheckedLoadLeNat buf off 8)

/-- Every byte accessed by a fixed-width load of `width` bytes at `off` is in-bounds when
`off + width ≤ len`. -/
theorem fixed_width_load_bytes_in_bounds (off width len : Nat) (h : off + width ≤ len) :
    ∀ j < width, off + j < len := by
  intro j hj
  omega

/-- Lossless bit-width bound: `uncheckedLoadLeNat buf off width < 2 ^ (8 * width)`. -/
theorem uncheckedLoadLeNat_lt_pow (buf : List UInt8) (off width : Nat) :
    uncheckedLoadLeNat buf off width < 2 ^ (8 * width) := by
  induction width generalizing off with
  | zero =>
      simp [uncheckedLoadLeNat]
  | succ w ih =>
      have hb : (uncheckedReadByte buf off).toNat < 256 := (uncheckedReadByte buf off).toNat_lt
      have hrest : uncheckedLoadLeNat buf (off + 1) w < 2 ^ (8 * w) := ih (off + 1)
      have hpow : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
        calc
          2 ^ (8 * (w + 1)) = 2 ^ (8 * w + 8) := by rfl
          _ = 2 ^ (8 * w) * 2 ^ 8 := by rw [Nat.pow_add]
          _ = 256 * 2 ^ (8 * w) := by omega
      simp only [uncheckedLoadLeNat]
      omega

/-- General equivalence between checked byte-by-byte LE assembly and unchecked fixed-width LE load
under `off + width ≤ buf.length`. -/
theorem checked_load_le_eq_unchecked (buf : List UInt8) (off width : Nat)
    (h : off + width ≤ buf.length) :
    checkedLoadLeNat buf off width = some (uncheckedLoadLeNat buf off width) := by
  induction width generalizing off with
  | zero =>
      rfl
  | succ w ih =>
      have hoff : off < buf.length := by omega
      have hrest : (off + 1) + w ≤ buf.length := by omega
      simp only [checkedLoadLeNat, uncheckedLoadLeNat]
      rw [checkedReadByte_eq_some_unchecked buf off hoff]
      rw [ih (off + 1) hrest]
      rfl

/-- `@load_u16_le` (width = 2) safety and equivalence. -/
theorem load_u16_le_sound (buf : List UInt8) (off : Nat) (h : off + 2 ≤ buf.length) :
    (∀ j < 2, off + j < buf.length) ∧
    checkedLoadU16Le buf off = some (uncheckedLoadU16Le buf off) ∧
    uncheckedLoadLeNat buf off 2 < 2 ^ 16 := by
  refine ⟨fixed_width_load_bytes_in_bounds off 2 buf.length h, ?_, ?_⟩
  · simp [checkedLoadU16Le, uncheckedLoadU16Le, checked_load_le_eq_unchecked buf off 2 h]
  · simpa using uncheckedLoadLeNat_lt_pow buf off 2

/-- `@load_u32_le` (width = 4) safety and equivalence. -/
theorem load_u32_le_sound (buf : List UInt8) (off : Nat) (h : off + 4 ≤ buf.length) :
    (∀ j < 4, off + j < buf.length) ∧
    checkedLoadU32Le buf off = some (uncheckedLoadU32Le buf off) ∧
    uncheckedLoadLeNat buf off 4 < 2 ^ 32 := by
  refine ⟨fixed_width_load_bytes_in_bounds off 4 buf.length h, ?_, ?_⟩
  · simp [checkedLoadU32Le, uncheckedLoadU32Le, checked_load_le_eq_unchecked buf off 4 h]
  · simpa using uncheckedLoadLeNat_lt_pow buf off 4

/-- `@load_u64_le` (width = 8) safety and equivalence. -/
theorem load_u64_le_sound (buf : List UInt8) (off : Nat) (h : off + 8 ≤ buf.length) :
    (∀ j < 8, off + j < buf.length) ∧
    checkedLoadU64Le buf off = some (uncheckedLoadU64Le buf off) ∧
    uncheckedLoadLeNat buf off 8 < 2 ^ 64 := by
  refine ⟨fixed_width_load_bytes_in_bounds off 8 buf.length h, ?_, ?_⟩
  · simp [checkedLoadU64Le, uncheckedLoadU64Le, checked_load_le_eq_unchecked buf off 8 h]
  · simpa using uncheckedLoadLeNat_lt_pow buf off 8

/-! ## 3. Fixed-Width Wildcopy Safety (`@copy_8`, `@copy_16`) & LZ4-Style Hot-Loop Invariant -/

/-- Checked single-byte slice write: returns `none` on out-of-bounds. -/
def checkedWriteByte (buf : List UInt8) (idx : Nat) (v : UInt8) : Option (List UInt8) :=
  if idx < buf.length then some (buf.set idx v) else none

/-- Unchecked single-byte slice write. -/
def uncheckedWriteByte (buf : List UInt8) (idx : Nat) (v : UInt8) : List UInt8 :=
  buf.set idx v

/-- Checked byte-by-byte wildcopy of `width` bytes from `src[srcOff..]` into `dst[dstOff..]`. -/
def checkedWildcopy (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat) :
    Nat → Option (List UInt8)
  | 0 => some dst
  | w + 1 => do
      let b ← checkedReadByte src srcOff
      let dst1 ← checkedWriteByte dst dstOff b
      checkedWildcopy src (srcOff + 1) dst1 (dstOff + 1) w

/-- Unchecked fixed-width wildcopy (`memcpy(dst + dstOff, src + srcOff, width)`). -/
def uncheckedWildcopy (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat) :
    Nat → List UInt8
  | 0 => dst
  | w + 1 =>
      uncheckedWildcopy src (srcOff + 1)
        (uncheckedWriteByte dst dstOff (uncheckedReadByte src srcOff))
        (dstOff + 1) w

/-- Checked `@copy_8` (width = 8). -/
def checkedCopy8 (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat) :
    Option (List UInt8) :=
  checkedWildcopy src srcOff dst dstOff 8

/-- Unchecked `@copy_8` (width = 8). -/
def uncheckedCopy8 (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat) :
    List UInt8 :=
  uncheckedWildcopy src srcOff dst dstOff 8

/-- Checked `@copy_16` (width = 16). -/
def checkedCopy16 (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat) :
    Option (List UInt8) :=
  checkedWildcopy src srcOff dst dstOff 16

/-- Unchecked `@copy_16` (width = 16). -/
def uncheckedCopy16 (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat) :
    List UInt8 :=
  uncheckedWildcopy src srcOff dst dstOff 16

/-- Every read and write byte in a fixed-width wildcopy is in-bounds under
`srcOff + width ≤ srcLen` and `dstOff + width ≤ dstLen`. -/
theorem wildcopy_bytes_in_bounds (srcOff dstOff width srcLen dstLen : Nat)
    (hsrc : srcOff + width ≤ srcLen) (hdst : dstOff + width ≤ dstLen) :
    ∀ j < width, srcOff + j < srcLen ∧ dstOff + j < dstLen := by
  intro j hj
  omega

/-- Wildcopy always preserves destination slice length. -/
theorem uncheckedWildcopy_length (src : List UInt8) (srcOff : Nat)
    (dst : List UInt8) (dstOff width : Nat) :
    (uncheckedWildcopy src srcOff dst dstOff width).length = dst.length := by
  induction width generalizing srcOff dst dstOff with
  | zero =>
      rfl
  | succ w ih =>
      simp [uncheckedWildcopy, uncheckedWriteByte, ih]

/-- General equivalence between checked and unchecked fixed-width wildcopy. -/
theorem checked_wildcopy_eq_unchecked (src : List UInt8) (srcOff : Nat)
    (dst : List UInt8) (dstOff width : Nat)
    (hsrc : srcOff + width ≤ src.length) (hdst : dstOff + width ≤ dst.length) :
    checkedWildcopy src srcOff dst dstOff width =
      some (uncheckedWildcopy src srcOff dst dstOff width) := by
  induction width generalizing srcOff dst dstOff with
  | zero =>
      rfl
  | succ w ih =>
      have hsrc0 : srcOff < src.length := by omega
      have hdst0 : dstOff < dst.length := by omega
      simp only [checkedWildcopy, uncheckedWildcopy]
      rw [checkedReadByte_eq_some_unchecked src srcOff hsrc0]
      simp only [checkedWriteByte, hdst0, ↓reduceIte, uncheckedWriteByte, bind, Option.bind]
      apply ih
      · omega
      · simp only [List.length_set]
        omega

/-- Frame preservation: wildcopy leaves every byte outside `[dstOff, dstOff + width)` untouched. -/
theorem wildcopy_preserves_outside (src : List UInt8) (srcOff : Nat)
    (dst : List UInt8) (dstOff width i : Nat)
    (hout : i < dstOff ∨ dstOff + width ≤ i) :
    (uncheckedWildcopy src srcOff dst dstOff width)[i]? = dst[i]? := by
  induction width generalizing srcOff dst dstOff with
  | zero =>
      rfl
  | succ w ih =>
      have hne : dstOff ≠ i := by omega
      have hout' : i < dstOff + 1 ∨ (dstOff + 1) + w ≤ i := by omega
      simp only [uncheckedWildcopy, uncheckedWriteByte]
      rw [ih (srcOff + 1) (dst.set dstOff (uncheckedReadByte src srcOff)) (dstOff + 1) hout']
      rw [List.getElem?_set_ne hne]

/-- Written-window exactness: for every `j < width`, wildcopy writes `src[srcOff + j]` into
`dst[dstOff + j]`. -/
theorem wildcopy_writes_window (src : List UInt8) (srcOff : Nat)
    (dst : List UInt8) (dstOff width j : Nat)
    (hsrc : srcOff + width ≤ src.length) (hdst : dstOff + width ≤ dst.length)
    (hj : j < width) :
    (uncheckedWildcopy src srcOff dst dstOff width)[dstOff + j]? = src[srcOff + j]? := by
  induction width generalizing srcOff dst dstOff j with
  | zero =>
      omega
  | succ w ih =>
      cases j with
      | zero =>
          have hsrc0 : srcOff < src.length := by omega
          have hdst0 : dstOff < dst.length := by omega
          simp only [Nat.add_zero, uncheckedWildcopy, uncheckedWriteByte]
          rw [wildcopy_preserves_outside src (srcOff + 1)
                (dst.set dstOff (uncheckedReadByte src srcOff)) (dstOff + 1) w dstOff
                (Or.inl (by omega))]
          rw [List.getElem?_set_self hdst0]
          exact (checkedReadByte_eq_some_unchecked src srcOff hsrc0).symm
      | succ j' =>
          have hsrc' : (srcOff + 1) + w ≤ src.length := by omega
          have hdst' : (dstOff + 1) + w ≤ (dst.set dstOff (uncheckedReadByte src srcOff)).length := by
            simp only [List.length_set]
            omega
          have hj' : j' < w := by omega
          have heq1 : dstOff + (j' + 1) = (dstOff + 1) + j' := by omega
          have heq2 : srcOff + (j' + 1) = (srcOff + 1) + j' := by omega
          simp only [uncheckedWildcopy, uncheckedWriteByte]
          rw [heq1, heq2]
          exact ih (srcOff + 1) (dst.set dstOff (uncheckedReadByte src srcOff)) (dstOff + 1) j'
            hsrc' hdst' hj'

/-- `@copy_8` (width = 8) full safety theorem: in-bounds, checked/unchecked equivalence, length
preservation, exact written window, and outside-window frame preservation. -/
theorem copy_8_sound (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat)
    (hsrc : srcOff + 8 ≤ src.length) (hdst : dstOff + 8 ≤ dst.length) :
    (∀ j < 8, srcOff + j < src.length ∧ dstOff + j < dst.length) ∧
    checkedCopy8 src srcOff dst dstOff = some (uncheckedCopy8 src srcOff dst dstOff) ∧
    (uncheckedCopy8 src srcOff dst dstOff).length = dst.length ∧
    (∀ j < 8, (uncheckedCopy8 src srcOff dst dstOff)[dstOff + j]? = src[srcOff + j]?) ∧
    (∀ i, (i < dstOff ∨ dstOff + 8 ≤ i) →
      (uncheckedCopy8 src srcOff dst dstOff)[i]? = dst[i]?) := by
  refine ⟨wildcopy_bytes_in_bounds srcOff dstOff 8 src.length dst.length hsrc hdst,
    checked_wildcopy_eq_unchecked src srcOff dst dstOff 8 hsrc hdst,
    uncheckedWildcopy_length src srcOff dst dstOff 8,
    ?_, ?_⟩
  · intro j hj
    exact wildcopy_writes_window src srcOff dst dstOff 8 j hsrc hdst hj
  · intro i hout
    exact wildcopy_preserves_outside src srcOff dst dstOff 8 i hout

/-- `@copy_16` (width = 16) full safety theorem: in-bounds, checked/unchecked equivalence, length
preservation, exact written window, and outside-window frame preservation. -/
theorem copy_16_sound (src : List UInt8) (srcOff : Nat) (dst : List UInt8) (dstOff : Nat)
    (hsrc : srcOff + 16 ≤ src.length) (hdst : dstOff + 16 ≤ dst.length) :
    (∀ j < 16, srcOff + j < src.length ∧ dstOff + j < dst.length) ∧
    checkedCopy16 src srcOff dst dstOff = some (uncheckedCopy16 src srcOff dst dstOff) ∧
    (uncheckedCopy16 src srcOff dst dstOff).length = dst.length ∧
    (∀ j < 16, (uncheckedCopy16 src srcOff dst dstOff)[dstOff + j]? = src[srcOff + j]?) ∧
    (∀ i, (i < dstOff ∨ dstOff + 16 ≤ i) →
      (uncheckedCopy16 src srcOff dst dstOff)[i]? = dst[i]?) := by
  refine ⟨wildcopy_bytes_in_bounds srcOff dstOff 16 src.length dst.length hsrc hdst,
    checked_wildcopy_eq_unchecked src srcOff dst dstOff 16 hsrc hdst,
    uncheckedWildcopy_length src srcOff dst dstOff 16,
    ?_, ?_⟩
  · intro j hj
    exact wildcopy_writes_window src srcOff dst dstOff 16 j hsrc hdst hj
  · intro i hout
    exact wildcopy_preserves_outside src srcOff dst dstOff 16 i hout

/-- LZ4-style hot-loop remaining-length invariant:
at least 16 input bytes and 32 output bytes remain. -/
def Lz4HotLoopGuard (ip srcLen op dstLen : Nat) : Prop :=
  ip + 16 ≤ srcLen ∧ op + 32 ≤ dstLen

/-- LZ4-style hot-loop master discharge theorem:
under `ip + 16 ≤ src.length ∧ op + 32 ≤ dst.length`, single-byte cursor reads,
`@load_u16_le`, `@load_u32_le`, `@load_u64_le`, `@copy_8`, and `@copy_16` are all discharged
with zero runtime bounds checks. -/
theorem lz4_hot_loop_discharges_all_intrinsics (src dst : List UInt8) (ip op : Nat)
    (h : Lz4HotLoopGuard ip src.length op dst.length) :
    (∀ c < 16, checkedReadByte src (ip + c) = some (uncheckedReadByte src (ip + c))) ∧
    (∀ c ≤ 14, checkedLoadU16Le src (ip + c) = some (uncheckedLoadU16Le src (ip + c))) ∧
    (∀ c ≤ 12, checkedLoadU32Le src (ip + c) = some (uncheckedLoadU32Le src (ip + c))) ∧
    (∀ c ≤ 8, checkedLoadU64Le src (ip + c) = some (uncheckedLoadU64Le src (ip + c))) ∧
    (∀ d ≤ 24, checkedCopy8 src ip dst (op + d) = some (uncheckedCopy8 src ip dst (op + d))) ∧
    (∀ d ≤ 16, checkedCopy16 src ip dst (op + d) = some (uncheckedCopy16 src ip dst (op + d))) := by
  rcases h with ⟨hip, hop⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact cursor_guard_bce_read_equiv src ip 16 c hip hc
  · intro c hc
    exact (load_u16_le_sound src (ip + c) (by omega)).2.1
  · intro c hc
    exact (load_u32_le_sound src (ip + c) (by omega)).2.1
  · intro c hc
    exact (load_u64_le_sound src (ip + c) (by omega)).2.1
  · intro d hd
    exact (copy_8_sound src ip dst (op + d) (by omega) (by omega)).2.1
  · intro d hd
    exact (copy_16_sound src ip dst (op + d) (by omega) (by omega)).2.1

/-! ## 4. Unsoundness Counterexample Witnesses -/

/-- Counterexample Witness 1 (Violated Cursor Guard `pos + K > len`):
When `pos + K > buf.length`, eliding `fmx_idx_check` for `c < K` accesses out-of-bounds
(`checkedReadByte` returns `none`). -/
theorem cursor_guard_violated_oob_witness :
    let buf : List UInt8 := [10, 20, 30]
    let pos : Nat := 2
    let K : Nat := 2
    let c : Nat := 1
    pos + K > buf.length ∧
    c < K ∧
    pos + c ≥ buf.length ∧
    checkedReadByte buf (pos + c) = none ∧
    checkedReadByte buf (pos + c) ≠ some (uncheckedReadByte buf (pos + c)) := by
  decide

/-- Counterexample Witness 2 (Offset Exceeds Margin `c ≥ K`):
Even when `CursorGuard pos K buf.length` holds, accessing `pos + c` with `c ≥ K` can go
out-of-bounds (`checkedReadByte` returns `none`). -/
theorem cursor_offset_exceeds_margin_oob_witness :
    let buf : List UInt8 := [10, 20, 30]
    let pos : Nat := 1
    let K : Nat := 2
    let c : Nat := 2
    CursorGuard pos K buf.length ∧
    c ≥ K ∧
    pos + c ≥ buf.length ∧
    checkedReadByte buf (pos + c) = none ∧
    checkedReadByte buf (pos + c) ≠ some (uncheckedReadByte buf (pos + c)) := by
  unfold CursorGuard
  decide

/-- Counterexample Witness 3 (LE Load Guard Violated `off + width > len`):
Eliding bounds checks for `@load_u16_le` (width=2), `@load_u32_le` (width=4), or
`@load_u64_le` (width=8) when `off + width > buf.length` diverges from checked semantics
(checked traps with `none`). -/
theorem load_le_violated_guard_oob_witness :
    let buf3 : List UInt8 := [1, 2, 3]
    let buf5 : List UInt8 := [1, 2, 3, 4, 5]
    let buf9 : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8, 9]
    (2 + 2 > buf3.length ∧ checkedLoadU16Le buf3 2 = none) ∧
    (2 + 4 > buf5.length ∧ checkedLoadU32Le buf5 2 = none) ∧
    (2 + 8 > buf9.length ∧ checkedLoadU64Le buf9 2 = none) := by
  decide

/-- Counterexample Witness 4 (Wildcopy Guard Violated `srcOff + width > srcLen` or
`dstOff + width > dstLen`):
Eliding bounds checks for `@copy_8` or `@copy_16` when either source or destination lacks
sufficient remaining bytes diverges from checked semantics (checked traps with `none`). -/
theorem wildcopy_violated_guard_oob_witness :
    let b7 : List UInt8 := List.replicate 7 1
    let b8 : List UInt8 := List.replicate 8 2
    let b15 : List UInt8 := List.replicate 15 3
    let b16 : List UInt8 := List.replicate 16 4
    (0 + 8 > b7.length ∧ checkedCopy8 b7 0 b8 0 = none) ∧
    (0 + 8 > b7.length ∧ checkedCopy8 b8 0 b7 0 = none) ∧
    (0 + 16 > b15.length ∧ checkedCopy16 b15 0 b16 0 = none) ∧
    (0 + 16 > b15.length ∧ checkedCopy16 b16 0 b15 0 = none) := by
  decide

end FermixFormal.DynamicCursorBce
