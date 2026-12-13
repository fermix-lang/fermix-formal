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
end FermixFormal
