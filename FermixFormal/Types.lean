/-!
# `FermixFormal.Types` — Core types, parameter modes, capabilities, `Send`, and `Drop`

Formalizes the Core-Fermix type universe (SPEC §3.1, §3.5, §3.10; ADR-01, ADR-09, ADR-12, ADR-13),
proving structural `Send` soundness (no `Send` type contains an unencapsulated raw pointer) and
exhibiting the Stage-1 `enum` payload `Send` gap witness.
-/

namespace FermixFormal

abbrev VarId := Nat
abbrev FieldId := Nat
abbrev FnId := Nat
abbrev ThreadId := Nat
abbrev Loc := Nat

/-- Parameter passing modes in Fermix MVS (SPEC §3.1). -/
inductive ParamMode where
  | letMode
  | inoutMode
  | sinkMode
  deriving DecidableEq, Repr, BEq

/-- Explicit effect / raw capabilities in Fermix (SPEC §3.5, ADR-09, ADR-12). -/
inductive Cap where
  | ffi
  | mem
  | asm
  | spawn
  deriving DecidableEq, Repr, BEq

/-- Decidable capability set represented as a list of capabilities. -/
abbrev CapSet := List Cap

def CapSet.has (cs : CapSet) (c : Cap) : Bool :=
  cs.contains c

def CapSet.subset (a b : CapSet) : Bool :=
  a.all (fun c => b.contains c)

/-- Built-in `Send` synchronization handles audited in `std/sync.fmx` (ADR-12, ADR-13). -/
inductive SyncHandle where
  | atomicI64
  | mutexI64
  | channelI64
  | joinHandle
  deriving DecidableEq, Repr, BEq

/-- Built-in non-`Send` RAII types in `std/collections.fmx` and `std/sync.fmx` (ADR-13). -/
inductive NonSendHandle where
  | safeString
  | vecI64
  | mutexGuardI64
  deriving DecidableEq, Repr, BEq

/-- Core-Fermix types covering primitives, pointers, aggregates, and stdlib handles. -/
inductive Ty where
  | i64
  | bool
  | unit
  | rawPtr (inner : Ty)
  | rawMutPtr (inner : Ty)
  | fixedArray (elem : Ty) (len : Nat)
  | slice (elem : Ty)
  | structTy (fields : List Ty)
  | enumTy (variants : List (List Ty))
  | sync (h : SyncHandle)
  | nonSend (h : NonSendHandle)
  deriving Repr

mutual
  /-- Structural `Send` classification covering structs, enums, arrays, slices, and handles. -/
  def Ty.isSend : Ty → Bool
    | .i64 | .bool | .unit => true
    | .rawPtr _ | .rawMutPtr _ => false
    | .fixedArray elem _ => elem.isSend
    | .slice elem => elem.isSend
    | .structTy fields => Ty.listIsSend fields
    | .enumTy variants => Ty.variantsIsSend variants
    | .sync _ => true
    | .nonSend _ => false

  def Ty.listIsSend : List Ty → Bool
    | [] => true
    | t :: ts => t.isSend && Ty.listIsSend ts

  def Ty.variantsIsSend : List (List Ty) → Bool
    | [] => true
    | v :: vs => Ty.listIsSend v && Ty.variantsIsSend vs
end

mutual
  /-- Whether a type contains any unencapsulated raw pointer (`*T` or `*var T`). -/
  def Ty.containsRawPtr : Ty → Bool
    | .i64 | .bool | .unit | .sync _ | .nonSend _ => false
    | .rawPtr _ | .rawMutPtr _ => true
    | .fixedArray elem _ => elem.containsRawPtr
    | .slice elem => elem.containsRawPtr
    | .structTy fields => Ty.listContainsRawPtr fields
    | .enumTy variants => Ty.variantsContainsRawPtr variants

  def Ty.listContainsRawPtr : List Ty → Bool
    | [] => false
    | t :: ts => t.containsRawPtr || Ty.listContainsRawPtr ts

  def Ty.variantsContainsRawPtr : List (List Ty) → Bool
    | [] => false
    | v :: vs => Ty.listContainsRawPtr v || Ty.variantsContainsRawPtr vs
end

mutual
  /-- Deterministic `Drop` / non-Copy resource classification (SPEC §3.2, ADR-01). -/
  def Ty.needsDrop : Ty → Bool
    | .i64 | .bool | .unit | .rawPtr _ | .rawMutPtr _ => false
    | .sync _ | .nonSend _ => true
    | .fixedArray elem _ => elem.needsDrop
    | .slice _ => false
    | .structTy fields => Ty.listNeedsDrop fields
    | .enumTy variants => Ty.variantsNeedsDrop variants

  def Ty.listNeedsDrop : List Ty → Bool
    | [] => false
    | t :: ts => t.needsDrop || Ty.listNeedsDrop ts

  def Ty.variantsNeedsDrop : List (List Ty) → Bool
    | [] => false
    | v :: vs => Ty.listNeedsDrop v || Ty.variantsNeedsDrop vs
end

namespace Types

mutual
  /-- Structural `Send` soundness: no `Send` type contains an unencapsulated raw pointer. -/
  theorem send_no_raw_ptr : ∀ t : Ty, t.isSend = true → t.containsRawPtr = false
    | .i64, _ => rfl
    | .bool, _ => rfl
    | .unit, _ => rfl
    | .sync _, _ => rfl
    | .rawPtr _, h => by simp [Ty.isSend] at h
    | .rawMutPtr _, h => by simp [Ty.isSend] at h
    | .nonSend _, h => by simp [Ty.isSend] at h
    | .fixedArray elem _, h => send_no_raw_ptr elem h
    | .slice elem, h => send_no_raw_ptr elem h
    | .structTy fields, h => list_send_no_raw_ptr fields h
    | .enumTy variants, h => variants_send_no_raw_ptr variants h

  theorem list_send_no_raw_ptr :
      ∀ ts : List Ty, Ty.listIsSend ts = true → Ty.listContainsRawPtr ts = false
    | [], _ => rfl
    | t :: ts, h => by
        simp only [Ty.listIsSend, Bool.and_eq_true] at h
        simp only [Ty.listContainsRawPtr, send_no_raw_ptr t h.1, list_send_no_raw_ptr ts h.2,
          Bool.or_self]

  theorem variants_send_no_raw_ptr :
      ∀ vs : List (List Ty), Ty.variantsIsSend vs = true → Ty.variantsContainsRawPtr vs = false
    | [], _ => rfl
    | v :: vs, h => by
        simp only [Ty.variantsIsSend, Bool.and_eq_true] at h
        simp only [Ty.variantsContainsRawPtr, list_send_no_raw_ptr v h.1,
          variants_send_no_raw_ptr vs h.2, Bool.or_self]
end

/-- Witness for Stage-1 Gap: an `enum` carrying `*var i64` in one variant is non-`Send`. -/
theorem enum_raw_ptr_not_send :
    (Ty.enumTy [[Ty.i64], [Ty.rawMutPtr Ty.i64]]).isSend = false := by
  decide

end Types

/-! ## Scalar Type Granularity Layer (Fixed-Width Integers & IEEE-754 Floats)

Refines the Core-Fermix `Ty.i64` primitive without altering `inductive Ty` (preserving
100% definitional compatibility with `Challenge.lean`, `comparator.json`, and every
downstream module). Covers all ten exact scalar widths: `i8`, `i16`, `i32`, `i64`,
`u8`, `u16`, `u32`, `u64`, `f32`, and `f64`.
-/

/-- Exact fixed-width integer and floating-point scalar types in Fermix. -/
inductive ScalarTy where
  | i8
  | i16
  | i32
  | i64
  | u8
  | u16
  | u32
  | u64
  | f32
  | f64
  deriving DecidableEq, Repr, BEq

namespace ScalarTy

/-- Canonical enumeration of all ten fixed-width scalar types. -/
def all : List ScalarTy :=
  [.i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64, .f32, .f64]

/-- Exact bit width of a scalar type (`8`, `16`, `32`, or `64`). -/
def bitWidth : ScalarTy → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 | .f32 => 32
  | .i64 | .u64 | .f64 => 64

/-- Exact byte size of a scalar type (`1`, `2`, `4`, or `8`). -/
def byteSize : ScalarTy → Nat
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 | .f32 => 4
  | .i64 | .u64 | .f64 => 8

/-- Whether a scalar type is a signed two's-complement integer. -/
def isSigned : ScalarTy → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 | .f32 | .f64 => false

/-- Whether a scalar type is an IEEE-754 floating-point value. -/
def isFloat : ScalarTy → Bool
  | .f32 | .f64 => true
  | _ => false

/-- Whether a scalar type is a fixed-width integer (signed or unsigned). -/
def isInt (s : ScalarTy) : Bool := !s.isFloat

/-- Minimum representable mathematical integer (`none` for floating-point scalars). -/
def minInt : ScalarTy → Option Int
  | .i8 => some (-128)
  | .i16 => some (-32768)
  | .i32 => some (-2147483648)
  | .i64 => some (-(2 ^ 63 : Int))
  | .u8 | .u16 | .u32 | .u64 => some 0
  | .f32 | .f64 => none

/-- Maximum representable mathematical integer (`none` for floating-point scalars). -/
def maxInt : ScalarTy → Option Int
  | .i8 => some 127
  | .i16 => some 32767
  | .i32 => some 2147483647
  | .i64 => some ((2 ^ 63 : Int) - 1)
  | .u8 => some 255
  | .u16 => some 65535
  | .u32 => some 4294967295
  | .u64 => some ((2 ^ 64 : Int) - 1)
  | .f32 | .f64 => none

/-- Erasure embedding of any fixed-width scalar into Core-Fermix `Ty`. -/
def toCoreTy (_ : ScalarTy) : Ty := .i64

/-- `Send` classification lifted via `toCoreTy`. -/
def isSend (s : ScalarTy) : Bool := s.toCoreTy.isSend

/-- Raw-pointer containment lifted via `toCoreTy`. -/
def containsRawPtr (s : ScalarTy) : Bool := s.toCoreTy.containsRawPtr

/-- `Drop` requirement lifted via `toCoreTy`. -/
def needsDrop (s : ScalarTy) : Bool := s.toCoreTy.needsDrop

/-- Canonical 64-bit representation: sign-extends signed integers and zero-extends
unsigned integers and raw IEEE-754 float bit patterns from `s.bitWidth` bits to 64 bits. -/
def extendTo64 (s : ScalarTy) (v : BitVec 64) : BitVec 64 :=
  if s.isSigned then
    (v.setWidth s.bitWidth).signExtend 64
  else
    (v.setWidth s.bitWidth).zeroExtend 64

end ScalarTy

namespace Types

theorem scalar_all_complete (s : ScalarTy) : s ∈ ScalarTy.all := by
  cases s <;> simp [ScalarTy.all]

theorem scalar_bitWidth_eq_8_mul_byteSize (s : ScalarTy) :
    s.bitWidth = 8 * s.byteSize := by
  cases s <;> rfl

theorem scalar_bitWidth_bounds (s : ScalarTy) :
    8 ≤ s.bitWidth ∧ s.bitWidth ≤ 64 := by
  cases s <;> decide

theorem scalar_int_xor_float (s : ScalarTy) :
    s.isInt = !s.isFloat := by
  cases s <;> rfl

theorem scalar_signed_implies_int (s : ScalarTy) (hs : s.isSigned = true) :
    s.isInt = true := by
  cases s <;> simp [ScalarTy.isSigned, ScalarTy.isInt, ScalarTy.isFloat] at hs ⊢

theorem scalar_isSend (s : ScalarTy) : s.isSend = true := by
  cases s <;> rfl

theorem scalar_no_raw_ptr (s : ScalarTy) : s.containsRawPtr = false := by
  cases s <;> rfl

theorem scalar_no_drop (s : ScalarTy) : s.needsDrop = false := by
  cases s <;> rfl

theorem scalar_int_range_valid (s : ScalarTy) (lo hi : Int)
    (hlo : s.minInt = some lo) (hhi : s.maxInt = some hi) :
    lo < hi := by
  cases s <;> simp [ScalarTy.minInt, ScalarTy.maxInt] at hlo hhi <;> omega

/-- Sign-extension range soundness for every signed scalar (`i8`, `i16`, `i32`, `i64`):
`extendTo64` always lands strictly inside `[minInt, maxInt]`. -/
theorem scalar_signed_extend_in_range (s : ScalarTy) (v : BitVec 64)
    (hs : s.isSigned = true) :
    ∃ lo hi : Int,
      s.minInt = some lo ∧ s.maxInt = some hi ∧
      lo ≤ (s.extendTo64 v).toInt ∧ (s.extendTo64 v).toInt ≤ hi := by
  cases s with
  | i8 =>
    refine ⟨-128, 127, rfl, rfl, ?_⟩
    have hse : ((v.setWidth 8).signExtend 64).toInt = (v.setWidth 8).toInt :=
      BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 64)
    have hlo : -(2 ^ (8 - 1) : Int) ≤ (v.setWidth 8).toInt := BitVec.le_toInt (v.setWidth 8)
    have hhi : (v.setWidth 8).toInt < (2 ^ (8 - 1) : Int) := BitVec.toInt_lt
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth, ↓reduceIte, hse]
    exact ⟨by change -128 ≤ _; omega, by change _ ≤ 127; omega⟩
  | i16 =>
    refine ⟨-32768, 32767, rfl, rfl, ?_⟩
    have hse : ((v.setWidth 16).signExtend 64).toInt = (v.setWidth 16).toInt :=
      BitVec.toInt_signExtend_of_le (by decide : 16 ≤ 64)
    have hlo : -(2 ^ (16 - 1) : Int) ≤ (v.setWidth 16).toInt := BitVec.le_toInt (v.setWidth 16)
    have hhi : (v.setWidth 16).toInt < (2 ^ (16 - 1) : Int) := BitVec.toInt_lt
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth, ↓reduceIte, hse]
    exact ⟨by change -32768 ≤ _; omega, by change _ ≤ 32767; omega⟩
  | i32 =>
    refine ⟨-2147483648, 2147483647, rfl, rfl, ?_⟩
    have hse : ((v.setWidth 32).signExtend 64).toInt = (v.setWidth 32).toInt :=
      BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)
    have hlo : -(2 ^ (32 - 1) : Int) ≤ (v.setWidth 32).toInt := BitVec.le_toInt (v.setWidth 32)
    have hhi : (v.setWidth 32).toInt < (2 ^ (32 - 1) : Int) := BitVec.toInt_lt
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth, ↓reduceIte, hse]
    exact ⟨by change -2147483648 ≤ _; omega, by change _ ≤ 2147483647; omega⟩
  | i64 =>
    refine ⟨-(2 ^ 63 : Int), (2 ^ 63 : Int) - 1, rfl, rfl, ?_⟩
    have hse : ((v.setWidth 64).signExtend 64).toInt = (v.setWidth 64).toInt :=
      BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 64)
    have hlo : -(2 ^ (64 - 1) : Int) ≤ (v.setWidth 64).toInt := BitVec.le_toInt (v.setWidth 64)
    have hhi : (v.setWidth 64).toInt < (2 ^ (64 - 1) : Int) := BitVec.toInt_lt
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth, ↓reduceIte, hse]
    exact ⟨by omega, by omega⟩
  | u8 | u16 | u32 | u64 | f32 | f64 =>
    simp [ScalarTy.isSigned] at hs

/-- Zero-extension range soundness for every unsigned integer scalar (`u8`, `u16`, `u32`, `u64`):
`extendTo64` always lands strictly inside `[0, maxInt]`. -/
theorem scalar_unsigned_extend_in_range (s : ScalarTy) (v : BitVec 64)
    (hi : s.isInt = true) (hu : s.isSigned = false) :
    ∃ lo mx : Int,
      s.minInt = some lo ∧ s.maxInt = some mx ∧
      lo ≤ Int.ofNat (s.extendTo64 v).toNat ∧
      Int.ofNat (s.extendTo64 v).toNat ≤ mx := by
  cases s with
  | u8 =>
    refine ⟨0, 255, rfl, rfl, ?_⟩
    have hze : ((v.setWidth 8).zeroExtend 64).toNat = v.toNat % 256 := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth,
      Bool.false_eq_true, ↓reduceIte, hze]
    change (0 : Int) ≤ (v.toNat % 256 : Nat) ∧ ((v.toNat % 256 : Nat) : Int) ≤ 255
    omega
  | u16 =>
    refine ⟨0, 65535, rfl, rfl, ?_⟩
    have hze : ((v.setWidth 16).zeroExtend 64).toNat = v.toNat % 65536 := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth,
      Bool.false_eq_true, ↓reduceIte, hze]
    change (0 : Int) ≤ (v.toNat % 65536 : Nat) ∧ ((v.toNat % 65536 : Nat) : Int) ≤ 65535
    omega
  | u32 =>
    refine ⟨0, 4294967295, rfl, rfl, ?_⟩
    have hze : ((v.setWidth 32).zeroExtend 64).toNat = v.toNat % 4294967296 := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth,
      Bool.false_eq_true, ↓reduceIte, hze]
    change (0 : Int) ≤ (v.toNat % 4294967296 : Nat) ∧ ((v.toNat % 4294967296 : Nat) : Int) ≤ 4294967295
    omega
  | u64 =>
    refine ⟨0, (2 ^ 64 : Int) - 1, rfl, rfl, ?_⟩
    have hze : ((v.setWidth 64).zeroExtend 64).toNat = v.toNat := by
      simp [BitVec.zeroExtend]
    have hlt : v.toNat < 2 ^ 64 := v.isLt
    simp only [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth,
      Bool.false_eq_true, ↓reduceIte, hze]
    change (0 : Int) ≤ (v.toNat : Nat) ∧ ((v.toNat : Nat) : Int) ≤ (2 ^ 64 : Int) - 1
    omega
  | i8 | i16 | i32 | i64 =>
    simp [ScalarTy.isSigned] at hu
  | f32 | f64 =>
    simp [ScalarTy.isInt, ScalarTy.isFloat] at hi

/-- Widening/truncation via `extendTo64` is idempotent for every scalar type. -/
theorem scalar_extend_idempotent (s : ScalarTy) (v : BitVec 64) :
    s.extendTo64 (s.extendTo64 v) = s.extendTo64 v := by
  cases s <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi] <;>
    grind

theorem scalar_i64_extend_id (v : BitVec 64) :
    ScalarTy.i64.extendTo64 v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth, hi]

theorem scalar_u64_extend_id (v : BitVec 64) :
    ScalarTy.u64.extendTo64 v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ScalarTy.extendTo64, ScalarTy.isSigned, ScalarTy.bitWidth, BitVec.zeroExtend]

end Types
end FermixFormal
