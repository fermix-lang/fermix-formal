/-!
# `FermixFormal.Elf64Wx` — Native ELF64 Multi-`PT_LOAD` W^X and Disjointness Invariant

Formalizes the page-aligned native ELF64 segment invariants for `fermix#178`:

1. **Page alignment (`pageAligned`, `AllPageAligned`)**:
   - Every `PT_LOAD` segment has page-aligned `vaddr` and `memsz` (4 KiB pages).
2. **Strict W^X permission separation (`WxSafe`, `WxAll`)**:
   - A segment is W^X-safe iff it is never simultaneously writable and executable:
     `¬(writable = true ∧ executable = true)`.
   - The three canonical read-only/executable/mutable classes `R-X`, `R--`, and `RW-`
     all satisfy W^X, while `RWX` is rejected.
3. **Non-overlapping virtual address intervals (`DisjointIntervals`,
   `NonOverlapping`)**:
   - Any two distinct `PT_LOAD` segments occupy disjoint half-open virtual ranges
     `[vaddr, vaddr + memsz)`.
   - A boolean segment-list validator is proved sound for alignment, W^X, and non-overlap,
     together with a concrete multi-segment `R-X` / `R--` / `RW-` witness.
-/

namespace FermixFormal.Elf64Wx

/-! ## 1. Page-Aligned ELF64 `PT_LOAD` Segments -/

/-- ELF64 4 KiB page size used for segment alignment. -/
def pageSize : Nat := 4096

/-- A virtual address or memory size is page-aligned. -/
def pageAligned (n : Nat) : Prop := n % pageSize = 0

/-- Decidable page-alignment check. -/
def pageAlignedBool (n : Nat) : Bool := n % pageSize == 0

theorem pageAlignedBool_iff (n : Nat) :
    pageAlignedBool n = true ↔ pageAligned n := by
  simp [pageAlignedBool, pageAligned, pageSize]

/-- A native ELF64 `PT_LOAD` segment with its virtual range and permission bits. -/
structure PtLoadSeg where
  vaddr : Nat
  memsz : Nat
  readable : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq, Repr

/-- Canonical executable-read segment (`R-X`). -/
def mkRx (vaddr memsz : Nat) : PtLoadSeg :=
  { vaddr := vaddr, memsz := memsz
  , readable := true, writable := false, executable := true }

/-- Canonical read-only segment (`R--`). -/
def mkRo (vaddr memsz : Nat) : PtLoadSeg :=
  { vaddr := vaddr, memsz := memsz
  , readable := true, writable := false, executable := false }

/-- Canonical writable-read segment (`RW-`). -/
def mkRw (vaddr memsz : Nat) : PtLoadSeg :=
  { vaddr := vaddr, memsz := memsz
  , readable := true, writable := true, executable := false }

/-- Forbidden writable-executable segment (`RWX`). -/
def mkRwx (vaddr memsz : Nat) : PtLoadSeg :=
  { vaddr := vaddr, memsz := memsz
  , readable := true, writable := true, executable := true }

/-! ## 2. Strict W^X Permission Separation -/

/-- A `PT_LOAD` segment strictly satisfies W^X iff it is never both writable and executable. -/
def WxSafe (s : PtLoadSeg) : Prop :=
  ¬(s.writable = true ∧ s.executable = true)

/-- Decidable W^X check. -/
def wxSafeBool (s : PtLoadSeg) : Bool :=
  !(s.writable && s.executable)

theorem wxSafeBool_iff (s : PtLoadSeg) : wxSafeBool s = true ↔ WxSafe s := by
  cases s with
  | mk vaddr memsz readable writable executable =>
    cases writable <;> cases executable <;> simp [wxSafeBool, WxSafe]

/-- All segments in a list satisfy W^X. -/
def WxAll (segs : List PtLoadSeg) : Prop :=
  ∀ s ∈ segs, WxSafe s

/-- Decidable W^X check over a segment list. -/
def checkWxAll (segs : List PtLoadSeg) : Bool :=
  segs.all wxSafeBool

theorem mkRx_wx_safe (vaddr memsz : Nat) : WxSafe (mkRx vaddr memsz) := by
  simp [WxSafe, mkRx]

theorem mkRo_wx_safe (vaddr memsz : Nat) : WxSafe (mkRo vaddr memsz) := by
  simp [WxSafe, mkRo]

theorem mkRw_wx_safe (vaddr memsz : Nat) : WxSafe (mkRw vaddr memsz) := by
  simp [WxSafe, mkRw]

theorem mkRwx_violates_wx (vaddr memsz : Nat) : ¬ WxSafe (mkRwx vaddr memsz) := by
  simp [WxSafe, mkRwx]

/-- A canonical ELF permission class is exactly one of `R-X`, `R--`, or `RW-`. -/
def isCanonicalPerm (s : PtLoadSeg) : Bool :=
  (s.readable && !s.writable && s.executable) ||
  (s.readable && !s.writable && !s.executable) ||
  (s.readable && s.writable && !s.executable)

theorem isCanonicalPerm_wx_safe (s : PtLoadSeg) (h : isCanonicalPerm s = true) :
    WxSafe s := by
  cases s with
  | mk _ _ _ w x =>
    cases w <;> cases x <;> simp_all [isCanonicalPerm, WxSafe]

theorem checkWxAll_sound (segs : List PtLoadSeg) (h : checkWxAll segs = true) :
    WxAll segs := by
  intro s hs
  have hb : wxSafeBool s = true := List.all_eq_true.mp h s hs
  exact (wxSafeBool_iff s).1 hb

/-! ## 3. Page Alignment -/

/-- Every segment in a list has page-aligned virtual address and memory size. -/
def AllPageAligned (segs : List PtLoadSeg) : Prop :=
  ∀ s ∈ segs, pageAligned s.vaddr ∧ pageAligned s.memsz

/-- Decidable page-alignment check over a segment list. -/
def checkPageAligned (segs : List PtLoadSeg) : Bool :=
  segs.all (fun s => pageAlignedBool s.vaddr && pageAlignedBool s.memsz)

theorem checkPageAligned_sound (segs : List PtLoadSeg)
    (h : checkPageAligned segs = true) : AllPageAligned segs := by
  intro s hs
  have hb : (pageAlignedBool s.vaddr && pageAlignedBool s.memsz) = true :=
    List.all_eq_true.mp h s hs
  rw [Bool.and_eq_true] at hb
  exact ⟨(pageAlignedBool_iff _).1 hb.1, (pageAlignedBool_iff _).1 hb.2⟩

/-! ## 4. Non-Overlapping Virtual Address Intervals -/

/-- Half-open virtual intervals `[a.vaddr, a.vaddr + a.memsz)` and
`[b.vaddr, b.vaddr + b.memsz)` are disjoint. -/
def DisjointIntervals (a b : PtLoadSeg) : Prop :=
  a.vaddr + a.memsz ≤ b.vaddr ∨ b.vaddr + b.memsz ≤ a.vaddr

/-- Decidable interval-disjointness check. -/
def disjointIntervalsBool (a b : PtLoadSeg) : Bool :=
  decide (a.vaddr + a.memsz ≤ b.vaddr) ||
    decide (b.vaddr + b.memsz ≤ a.vaddr)

theorem disjointIntervalsBool_iff (a b : PtLoadSeg) :
    disjointIntervalsBool a b = true ↔ DisjointIntervals a b := by
  simp [disjointIntervalsBool, DisjointIntervals]

/-- Head-recursive list non-overlap: the head is disjoint from every remaining segment and the
remainder is non-overlapping. -/
def NonOverlapping : List PtLoadSeg → Prop
  | [] => True
  | s :: rest => (∀ t ∈ rest, DisjointIntervals s t) ∧ NonOverlapping rest

/-- Decidable list non-overlap check. -/
def checkNonOverlapping : List PtLoadSeg → Bool
  | [] => true
  | s :: rest =>
      rest.all (fun t => disjointIntervalsBool s t) && checkNonOverlapping rest

theorem checkNonOverlapping_sound (segs : List PtLoadSeg)
    (h : checkNonOverlapping segs = true) : NonOverlapping segs := by
  induction segs with
  | nil => trivial
  | cons s rest ih =>
    simp only [checkNonOverlapping, Bool.and_eq_true] at h
    refine ⟨?_, ih h.2⟩
    intro t ht
    have hb : disjointIntervalsBool s t = true :=
      List.all_eq_true.mp h.1 t ht
    exact (disjointIntervalsBool_iff s t).1 hb

theorem DisjointIntervals.symm {a b : PtLoadSeg}
    (h : DisjointIntervals a b) : DisjointIntervals b a := by
  rcases h with h1 | h2
  · right; exact h1
  · left; exact h2

/-- **Pairwise Non-Overlap**: any two distinct segments of a non-overlapping list have
disjoint virtual address intervals. -/
theorem NonOverlapping.disjoint_getElem {segs : List PtLoadSeg}
    (h : NonOverlapping segs) {i j : Nat}
    (hi : i < segs.length) (hj : j < segs.length) (hne : i ≠ j) :
    DisjointIntervals segs[i] segs[j] := by
  induction segs generalizing i j with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j =>
        have hj' : j < rest.length := by simpa using hj
        exact h.1 rest[j] (List.getElem_mem hj')
    | succ i =>
      cases j with
      | zero =>
        have hi' : i < rest.length := by simpa using hi
        exact (h.1 rest[i] (List.getElem_mem hi')).symm
      | succ j =>
        have hi' : i < rest.length := by simpa using hi
        have hj' : j < rest.length := by simpa using hj
        have hne' : i ≠ j := by
          intro he
          apply hne
          simp [he]
        simp only [List.getElem_cons_succ]
        exact ih h.2 hi' hj' hne'

/-! ## 5. ELF64 Multi-`PT_LOAD` Image Invariant -/

/-- A validated native ELF64 image carrying page-aligned, W^X-safe, non-overlapping
`PT_LOAD` segments. -/
structure Elf64Image where
  segments : List PtLoadSeg
  allPageAligned : AllPageAligned segments
  allWxSafe : WxAll segments
  nonOverlapping : NonOverlapping segments

/-- Decidable validator for an ELF64 image's `PT_LOAD` segment list. -/
def checkSegments (segs : List PtLoadSeg) : Bool :=
  checkPageAligned segs && checkWxAll segs && checkNonOverlapping segs

theorem checkSegments_sound (segs : List PtLoadSeg)
    (h : checkSegments segs = true) :
    AllPageAligned segs ∧ WxAll segs ∧ NonOverlapping segs := by
  simp only [checkSegments, Bool.and_eq_true] at h
  exact ⟨ checkPageAligned_sound segs h.1.1
        , checkWxAll_sound segs h.1.2
        , checkNonOverlapping_sound segs h.2 ⟩

/-- **ELF64 W^X Invariant**: every segment of a validated multi-`PT_LOAD` image strictly
satisfies `!(W && X)`. -/
theorem elf64_wx_invariant (img : Elf64Image) :
    ∀ s ∈ img.segments, WxSafe s :=
  img.allWxSafe

/-- **ELF64 Non-Overlap Invariant**: any two distinct `PT_LOAD` segments of a validated image
occupy disjoint virtual address intervals. -/
theorem elf64_segments_disjoint (img : Elf64Image)
    {i j : Nat} (hi : i < img.segments.length) (hj : j < img.segments.length)
    (hne : i ≠ j) :
    DisjointIntervals img.segments[i] img.segments[j] :=
  img.nonOverlapping.disjoint_getElem hi hj hne

/-- **ELF64 Page-Alignment Invariant**: every segment of a validated image is page-aligned in
both `vaddr` and `memsz`. -/
theorem elf64_segments_page_aligned (img : Elf64Image)
    {s : PtLoadSeg} (hs : s ∈ img.segments) :
    pageAligned s.vaddr ∧ pageAligned s.memsz :=
  img.allPageAligned s hs

/-- Concrete multi-segment `R-X` / `R--` / `RW-` ELF64 image witness at 4 KiB pages. -/
def exampleSegments : List PtLoadSeg :=
  [ mkRx 0x1000 0x1000
  , mkRo 0x2000 0x1000
  , mkRw 0x3000 0x1000 ]

theorem exampleSegments_check :
    checkPageAligned exampleSegments = true ∧
    checkWxAll exampleSegments = true ∧
    checkNonOverlapping exampleSegments = true := by
  decide

/-- **Concrete Multi-Segment W^X and Disjointness Witness**: the canonical `R-X`, `R--`,
`RW-` segment layout passes alignment, strict W^X, and pairwise non-overlap checks. -/
theorem exampleSegments_wx_and_disjoint :
    AllPageAligned exampleSegments ∧ WxAll exampleSegments ∧
      NonOverlapping exampleSegments := by
  have h := exampleSegments_check
  exact ⟨ checkPageAligned_sound _ h.1
        , checkWxAll_sound _ h.2.1
        , checkNonOverlapping_sound _ h.2.2 ⟩

/-- Negative witness: an `RWX` segment is rejected by strict W^X. -/
theorem rwx_segment_rejected :
    wxSafeBool (mkRwx 0x1000 0x1000) = false ∧
      ¬ WxSafe (mkRwx 0x1000 0x1000) := by
  constructor
  · decide
  · exact mkRwx_violates_wx 0x1000 0x1000

/-- Negative witness: overlapping `PT_LOAD` virtual ranges are rejected. -/
theorem overlapping_segments_rejected :
    disjointIntervalsBool (mkRx 0x1000 0x2000) (mkRo 0x2000 0x1000) = false ∧
      ¬ DisjointIntervals (mkRx 0x1000 0x2000) (mkRo 0x2000 0x1000) := by
  constructor
  · decide
  · intro h
    simp [DisjointIntervals, mkRx, mkRo] at h

end FermixFormal.Elf64Wx
