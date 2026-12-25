/-!
# `FermixFormal.X86IsaSubset` — Minimal x86-64 ISA Subset & Encoder/Decoder Soundness

Pure-kernel, zero-dependency Lean 4 formalization of the minimal x86-64 instruction subset
emitted by Fermix's native backend (`backends/native/native_core.fmx`,
`backends/native/elf64_direct.fmx`, and `backends/native/coff64_direct.fmx`):

1. **Registers & Condition Codes (`Reg64`, `Xmm16`, `CondCode`)**:
   - All 16 general-purpose 64-bit registers (`RAX`..`R15`), split into low 3-bit code and
     REX extension bit.
   - All 16 SSE scalar registers (`XMM0`..`XMM15`).
   - All 12 condition codes (`O`, `NO`, `B`, `AE`, `E`, `NE`, `BE`, `A`, `L`, `GE`, `LE`, `G`)
     emitted by `native_core.fmx`.
2. **Bit-Packing Primitives (`mkRex`, `mkModRM`, `mkSib`) & Round-Trip Proofs**:
   - Exact REX (`0x40 | W<<3 | R<<2 | X<<1 | B`), ModRM (`mod<<6 | reg<<3 | rm`), and
     SIB (`scale<<6 | index<<3 | base`) packers/unpackers with round-trip theorems
     (`rex_roundtrip`, `modrm_roundtrip`, `sib_roundtrip`).
3. **Little-Endian Immediate/Displacement Encoding (`encodeU32LE`, `encodeU64LE`)**:
   - Exact byte-stream encoders and decoders with round-trip theorems
     (`decodeU32LE_encodeU32LE`, `decodeU64LE_encodeU64LE`).
4. **Instruction AST, Encoder & Decoder (`X64Instr`, `encodeInstr`, `decodeInstr`)**:
   - Covers `mov`, `lea`, ALU (`add`, `sub`, `xor`, `and`, `or`, `imul`, `cmp`, `test`),
     stack (`push`, `pop`, `sub rsp, imm32`, `add rsp, imm32`), control flow (`call`, `jmp`,
     `jcc`, `ret`), system/trap (`nop`, `ud2`, `syscall`), and scalar SSE2 (`movsd`, `addsd`,
     `subsd`, `mulsd`, `divsd`).
   - Proves full round-trip soundness:
     `decodeInstr_encodeInstr : ∀ ins rest, decodeInstr (encodeInstr ins ++ rest) = some (ins, rest)`
   - Proves encoding injectivity:
     `encodeInstr_injective : encodeInstr ins1 = encodeInstr ins2 → ins1 = ins2`
5. **Small-Step Machine Semantics & Semantic Laws (`CpuState`, `stepInstr`)**:
   - `xor_self_zeroes_reg`
   - `push_pop_roundtrip`
   - `sub_add_rsp_roundtrip` (plus `sub_rsp_preserves_align16`)
   - `mov_rr_preserves_other_regs`
6. **Concrete x86-64 Encoding Anchors (`by decide`)**:
   - `ret = [0xC3]`, `ud2 = [0x0F, 0x0B]`, `syscall = [0x0F, 0x05]`, `push rbp = [0x55]`,
     `mov rbp, rsp = [0x48, 0x89, 0xE5]`, `xor rax, rax = [0x48, 0x31, 0xC0]`,
     `addsd xmm0, xmm1 = [0xF2, 0x0F, 0x58, 0xC1]`.

No external dependencies, no `sorry`, no custom axioms.
Refs: `fermix-lang/fermix#631` (Phase 2).
-/

namespace FermixFormal.X86IsaSubset

/-! ## 1. Registers and Condition Codes -/

/-- The 16 x86-64 general-purpose 64-bit registers (`REG_RAX = 0` .. `REG_R15 = 15`). -/
inductive Reg64 where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr, BEq

namespace Reg64

def toUInt8 : Reg64 → UInt8
  | rax => 0  | rcx => 1  | rdx => 2  | rbx => 3
  | rsp => 4  | rbp => 5  | rsi => 6  | rdi => 7
  | r8  => 8  | r9  => 9  | r10 => 10 | r11 => 11
  | r12 => 12 | r13 => 13 | r14 => 14 | r15 => 15

/-- Low 3 bits of the hardware register encoding (`reg & 7`). -/
def low3 (r : Reg64) : UInt8 := r.toUInt8 &&& 7

/-- REX extension bit (`(reg >> 3) & 1`, true for `r8`..`r15`). -/
def extBit (r : Reg64) : Bool := (r.toUInt8 &&& 8) != 0

/-- Reconstruct a `Reg64` from its REX extension bit and low 3-bit code. -/
def ofBits (ext : Bool) (lo : UInt8) : Option Reg64 :=
  match ext, lo &&& 7 with
  | false, 0 => some rax | false, 1 => some rcx | false, 2 => some rdx | false, 3 => some rbx
  | false, 4 => some rsp | false, 5 => some rbp | false, 6 => some rsi | false, 7 => some rdi
  | true,  0 => some r8  | true,  1 => some r9  | true,  2 => some r10 | true,  3 => some r11
  | true,  4 => some r12 | true,  5 => some r13 | true,  6 => some r14 | true,  7 => some r15
  | _, _ => none

theorem ofBits_roundtrip (r : Reg64) : ofBits r.extBit r.low3 = some r := by
  cases r <;> decide

theorem low3_lt8 (r : Reg64) : r.low3.toNat < 8 := by
  cases r <;> decide

end Reg64

/-- The 16 x86-64 SSE scalar floating-point registers (`XMM0` .. `XMM15`). -/
inductive Xmm16 where
  | xmm0  | xmm1  | xmm2  | xmm3  | xmm4  | xmm5  | xmm6  | xmm7
  | xmm8  | xmm9  | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq, Repr, BEq

namespace Xmm16

def toUInt8 : Xmm16 → UInt8
  | xmm0  => 0  | xmm1  => 1  | xmm2  => 2  | xmm3  => 3
  | xmm4  => 4  | xmm5  => 5  | xmm6  => 6  | xmm7  => 7
  | xmm8  => 8  | xmm9  => 9  | xmm10 => 10 | xmm11 => 11
  | xmm12 => 12 | xmm13 => 13 | xmm14 => 14 | xmm15 => 15

def low3 (x : Xmm16) : UInt8 := x.toUInt8 &&& 7

def extBit (x : Xmm16) : Bool := (x.toUInt8 &&& 8) != 0

def ofBits (ext : Bool) (lo : UInt8) : Option Xmm16 :=
  match ext, lo &&& 7 with
  | false, 0 => some xmm0  | false, 1 => some xmm1  | false, 2 => some xmm2  | false, 3 => some xmm3
  | false, 4 => some xmm4  | false, 5 => some xmm5  | false, 6 => some xmm6  | false, 7 => some xmm7
  | true,  0 => some xmm8  | true,  1 => some xmm9  | true,  2 => some xmm10 | true,  3 => some xmm11
  | true,  4 => some xmm12 | true,  5 => some xmm13 | true,  6 => some xmm14 | true,  7 => some xmm15
  | _, _ => none

theorem ofBits_roundtrip (x : Xmm16) : ofBits x.extBit x.low3 = some x := by
  cases x <;> decide

end Xmm16

/-- The 12 x86-64 condition codes defined in `backends/native/native_core.fmx`. -/
inductive CondCode where
  | o | no | b | ae | e | ne | be | a | l | ge | le | g
  deriving DecidableEq, Repr, BEq

namespace CondCode

def toUInt8 : CondCode → UInt8
  | o  => 0  | no => 1  | b  => 2  | ae => 3
  | e  => 4  | ne => 5  | be => 6  | a  => 7
  | l  => 12 | ge => 13 | le => 14 | g  => 15

def ofUInt8? : UInt8 → Option CondCode
  | 0  => some o  | 1  => some no | 2  => some b  | 3  => some ae
  | 4  => some e  | 5  => some ne | 6  => some be | 7  => some a
  | 12 => some l  | 13 => some ge | 14 => some le | 15 => some g
  | _  => none

theorem ofUInt8?_toUInt8 (cc : CondCode) : ofUInt8? cc.toUInt8 = some cc := by
  cases cc <;> decide

theorem ofUInt8?_add_0x80 (cc : CondCode) : ofUInt8? ((0x80 + cc.toUInt8) - 0x80) = some cc := by
  cases cc <;> decide

end CondCode

/-! ## 2. REX, ModRM, and SIB Byte Packing & Round-Trip Theorems -/

/-- Pack an x86-64 REX prefix byte: `0x40 | (w << 3) | (r << 2) | (x << 1) | b`. -/
def mkRex (w r x b : Bool) : UInt8 :=
  0x40
    ||| (if w then 0x08 else 0)
    ||| (if r then 0x04 else 0)
    ||| (if x then 0x02 else 0)
    ||| (if b then 0x01 else 0)

def isRex (byte : UInt8) : Bool := (byte &&& 0xF0) == 0x40
def rexW  (byte : UInt8) : Bool := (byte &&& 0x08) != 0
def rexR  (byte : UInt8) : Bool := (byte &&& 0x04) != 0
def rexX  (byte : UInt8) : Bool := (byte &&& 0x02) != 0
def rexB  (byte : UInt8) : Bool := (byte &&& 0x01) != 0

theorem rex_roundtrip (w r x b : Bool) :
    let byte := mkRex w r x b
    isRex byte = true ∧
    rexW byte = w ∧
    rexR byte = r ∧
    rexX byte = x ∧
    rexB byte = b := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

/-- Pack an x86-64 ModRM byte: `((mod & 3) << 6) | ((reg & 7) << 3) | (rm & 7)`. -/
def mkModRM (mod reg rm : UInt8) : UInt8 :=
  ((mod &&& 3) <<< 6) ||| ((reg &&& 7) <<< 3) ||| (rm &&& 7)

def modrmMod (byte : UInt8) : UInt8 := (byte >>> 6) &&& 3
def modrmReg (byte : UInt8) : UInt8 := (byte >>> 3) &&& 7
def modrmRm  (byte : UInt8) : UInt8 := byte &&& 7

private theorem nat_testBit_lt_of_le {x k i : Nat} (hx : x < 2 ^ k) (hki : k ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hki))

theorem modrm_roundtrip (mod reg rm : UInt8) (hm : mod.toNat < 4)
    (hr : reg.toNat < 8) (hrm : rm.toNat < 8) :
    let byte := mkModRM mod reg rm
    modrmMod byte = mod ∧ modrmReg byte = reg ∧ modrmRm byte = rm := by
  have hm2 : mod.toNat < 2 ^ 2 := hm
  have hr3 : reg.toNat < 2 ^ 3 := hr
  have hrm3 : rm.toNat < 2 ^ 3 := hrm
  have hm_and : (mod &&& 3).toNat = mod.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt8.toNat_and]
    simp only [Nat.testBit_and, show (3 : UInt8).toNat = 3 by rfl]
    match i with
    | 0 => simp [show Nat.testBit 3 0 = true by rfl]
    | 1 => simp [show Nat.testBit 3 1 = true by rfl]
    | n + 2 => simp [nat_testBit_lt_of_le hm2 (Nat.le_add_left 2 n)]
  have hr_and : (reg &&& 7).toNat = reg.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt8.toNat_and]
    simp only [Nat.testBit_and, show (7 : UInt8).toNat = 7 by rfl]
    match i with
    | 0 => simp [show Nat.testBit 7 0 = true by rfl]
    | 1 => simp [show Nat.testBit 7 1 = true by rfl]
    | 2 => simp [show Nat.testBit 7 2 = true by rfl]
    | n + 3 => simp [nat_testBit_lt_of_le hr3 (Nat.le_add_left 3 n)]
  have hrm_and : (rm &&& 7).toNat = rm.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt8.toNat_and]
    simp only [Nat.testBit_and, show (7 : UInt8).toNat = 7 by rfl]
    match i with
    | 0 => simp [show Nat.testBit 7 0 = true by rfl]
    | 1 => simp [show Nat.testBit 7 1 = true by rfl]
    | 2 => simp [show Nat.testBit 7 2 = true by rfl]
    | n + 3 => simp [nat_testBit_lt_of_le hrm3 (Nat.le_add_left 3 n)]
  have hbyte : (mkModRM mod reg rm).toNat = (mod.toNat <<< 6) ||| (reg.toNat <<< 3) ||| rm.toNat := by
    simp only [mkModRM, UInt8.toNat_or, UInt8.toNat_shiftLeft, hm_and, hr_and, hrm_and]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    by_cases hi : i < 8
    · simp [hi]
    · simp [hi,
        nat_testBit_lt_of_le hm2 (show 2 ≤ i - 6 by omega),
        nat_testBit_lt_of_le hr3 (show 3 ≤ i - 3 by omega),
        nat_testBit_lt_of_le hrm3 (show 3 ≤ i by omega)]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp
    simp only [modrmMod, UInt8.toNat_and, UInt8.toNat_shiftRight, hbyte,
      show (3 : UInt8).toNat = 3 by rfl, show (6 : UInt8).toNat % 8 = 6 by rfl]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    match i with
    | 0 =>
        simp [nat_testBit_lt_of_le hr3 (by decide : 3 ≤ 3),
          nat_testBit_lt_of_le hrm3 (by decide : 3 ≤ 6),
          show Nat.testBit 3 0 = true by rfl]
    | 1 =>
        simp [nat_testBit_lt_of_le hr3 (by decide : 3 ≤ 4),
          nat_testBit_lt_of_le hrm3 (by decide : 3 ≤ 7),
          show Nat.testBit 3 1 = true by rfl]
    | n + 2 =>
        simp [nat_testBit_lt_of_le hm2 (Nat.le_add_left 2 n),
          nat_testBit_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.le_add_left 2 n)]
  · apply UInt8.toNat_inj.mp
    simp only [modrmReg, UInt8.toNat_and, UInt8.toNat_shiftRight, hbyte,
      show (7 : UInt8).toNat = 7 by rfl, show (3 : UInt8).toNat % 8 = 3 by rfl]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    match i with
    | 0 =>
        simp [nat_testBit_lt_of_le hrm3 (by decide : 3 ≤ 3),
          show Nat.testBit 7 0 = true by rfl]
    | 1 =>
        simp [nat_testBit_lt_of_le hrm3 (by decide : 3 ≤ 4),
          show Nat.testBit 7 1 = true by rfl]
    | 2 =>
        simp [nat_testBit_lt_of_le hrm3 (by decide : 3 ≤ 5),
          show Nat.testBit 7 2 = true by rfl]
    | n + 3 =>
        simp [nat_testBit_lt_of_le hr3 (Nat.le_add_left 3 n),
          nat_testBit_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.le_add_left 3 n)]
  · apply UInt8.toNat_inj.mp
    simp only [modrmRm, UInt8.toNat_and, hbyte, show (7 : UInt8).toNat = 7 by rfl]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    match i with
    | 0 => simp [show Nat.testBit 7 0 = true by rfl]
    | 1 => simp [show Nat.testBit 7 1 = true by rfl]
    | 2 => simp [show Nat.testBit 7 2 = true by rfl]
    | n + 3 =>
        simp [nat_testBit_lt_of_le hrm3 (Nat.le_add_left 3 n),
          nat_testBit_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.le_add_left 3 n)]

/-- Pack an x86-64 SIB byte: `((scale & 3) << 6) | ((index & 7) << 3) | (base & 7)`. -/
def mkSib (scale index base : UInt8) : UInt8 :=
  ((scale &&& 3) <<< 6) ||| ((index &&& 7) <<< 3) ||| (base &&& 7)

def sibScale (byte : UInt8) : UInt8 := (byte >>> 6) &&& 3
def sibIndex (byte : UInt8) : UInt8 := (byte >>> 3) &&& 7
def sibBase  (byte : UInt8) : UInt8 := byte &&& 7

theorem sib_roundtrip (scale index base : UInt8) (hs : scale.toNat < 4)
    (hi : index.toNat < 8) (hb : base.toNat < 8) :
    let byte := mkSib scale index base
    sibScale byte = scale ∧ sibIndex byte = index ∧ sibBase byte = base :=
  modrm_roundtrip scale index base hs hi hb

/-! ## 3. Little-Endian Immediate/Displacement Encoding & Decoding -/

def encodeU32LE (v : UInt32) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8 ]

def decodeU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let v := b0.toUInt32
        ||| (b1.toUInt32 <<< 8)
        ||| (b2.toUInt32 <<< 16)
        ||| (b3.toUInt32 <<< 24)
      some (v, rest)
  | _ => none

private theorem nat_testBit_byte_extract (x s : Nat) :
    ((x >>> s) &&& 255) % 256 = (x >>> s) &&& 255 := by
  have hlt : ((x >>> s) &&& 255) < 256 := by
    have : ((x >>> s) &&& 255) ≤ 255 := Nat.and_le_right
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem nat_testBit_byte_mask (x s j : Nat) :
    (((x >>> s) &&& 255) % 256).testBit j =
      if j < 8 then x.testBit (s + j) else false := by
  rw [nat_testBit_byte_extract, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hj : j < 8
  · have h255 : (255 : Nat).testBit j = true := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [hj, h255]
  · have h255 : (255 : Nat).testBit j = false :=
      nat_testBit_lt_of_le (by decide : 255 < 2 ^ 8) (by omega)
    simp [hj, h255]

private theorem nat_testBit_byte0_mask (x j : Nat) :
    ((x &&& 255) % 256).testBit j =
      if j < 8 then x.testBit j else false := by
  have := nat_testBit_byte_mask x 0 j
  simpa [Nat.shiftRight_zero, Nat.zero_add] using this

theorem decodeU32LE_encodeU32LE (v : UInt32) (rest : List UInt8) :
    decodeU32LE (encodeU32LE v ++ rest) = some (v, rest) := by
  simp only [encodeU32LE, List.cons_append, List.nil_append, decodeU32LE, Option.some.injEq,
    Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
      UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, hi, decide_true,
      Bool.true_and,
      show (0xFF : UInt32).toNat = 255 by rfl,
      show (8 : UInt32).toNat % 32 = 8 by rfl,
      show (16 : UInt32).toNat % 32 = 16 by rfl,
      show (24 : UInt32).toNat % 32 = 24 by rfl,
      show (2 ^ 8 : Nat) = 256 by rfl,
      nat_testBit_byte0_mask]
    have hcase : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · simp [show ¬(i < 8) by omega, h1, show i - 8 < 8 by omega,
        show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        h1, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, h1, show i - 24 < 8 by omega,
        show 24 + (i - 24) = i by omega]
  · rw [nat_testBit_lt_of_le (UInt32.toNat_lt _) (show 32 ≤ i by omega),
      nat_testBit_lt_of_le (UInt32.toNat_lt v) (show 32 ≤ i by omega)]

def encodeU64LE (v : UInt64) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8,
    ((v >>> 32) &&& 0xFF).toUInt8,
    ((v >>> 40) &&& 0xFF).toUInt8,
    ((v >>> 48) &&& 0xFF).toUInt8,
    ((v >>> 56) &&& 0xFF).toUInt8 ]

def decodeU64LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let v := b0.toUInt64
        ||| (b1.toUInt64 <<< 8)
        ||| (b2.toUInt64 <<< 16)
        ||| (b3.toUInt64 <<< 24)
        ||| (b4.toUInt64 <<< 32)
        ||| (b5.toUInt64 <<< 40)
        ||| (b6.toUInt64 <<< 48)
        ||| (b7.toUInt64 <<< 56)
      some (v, rest)
  | _ => none

theorem decodeU64LE_encodeU64LE (v : UInt64) (rest : List UInt8) :
    decodeU64LE (encodeU64LE v ++ rest) = some (v, rest) := by
  simp only [encodeU64LE, List.cons_append, List.nil_append, decodeU64LE, Option.some.injEq,
    Prod.mk.injEq, and_true]
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, hi, decide_true,
      Bool.true_and,
      show (0xFF : UInt64).toNat = 255 by rfl,
      show (8 : UInt64).toNat % 64 = 8 by rfl, show (16 : UInt64).toNat % 64 = 16 by rfl,
      show (24 : UInt64).toNat % 64 = 24 by rfl, show (32 : UInt64).toNat % 64 = 32 by rfl,
      show (40 : UInt64).toNat % 64 = 40 by rfl, show (48 : UInt64).toNat % 64 = 48 by rfl,
      show (56 : UInt64).toNat % 64 = 56 by rfl,
      show (2 ^ 8 : Nat) = 256 by rfl,
      nat_testBit_byte0_mask]
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
              i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
    · simp [show i < 8 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show i - 8 < 8 by omega,
        show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
        show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega,
        show 8 + (i - 8) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
        show ¬(56 ≤ i) by omega, show 16 + (i - 16) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega,
        show i - 24 < 8 by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega, show 24 + (i - 24) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega,
        show ¬(i - 24 < 8) by omega, show 32 ≤ i by omega, show i - 32 < 8 by omega,
        show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega,
        show 32 + (i - 32) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega,
        show ¬(i - 24 < 8) by omega, show 32 ≤ i by omega, show ¬(i - 32 < 8) by omega,
        show 40 ≤ i by omega, show i - 40 < 8 by omega, show ¬(48 ≤ i) by omega,
        show ¬(56 ≤ i) by omega, show 40 + (i - 40) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega,
        show ¬(i - 24 < 8) by omega, show 32 ≤ i by omega, show ¬(i - 32 < 8) by omega,
        show 40 ≤ i by omega, show ¬(i - 40 < 8) by omega, show 48 ≤ i by omega,
        show i - 48 < 8 by omega, show ¬(56 ≤ i) by omega, show 48 + (i - 48) = i by omega]
    · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
        show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega,
        show ¬(i - 24 < 8) by omega, show 32 ≤ i by omega, show ¬(i - 32 < 8) by omega,
        show 40 ≤ i by omega, show ¬(i - 40 < 8) by omega, show 48 ≤ i by omega,
        show ¬(i - 48 < 8) by omega, show 56 ≤ i by omega, show i - 56 < 8 by omega,
        show 56 + (i - 56) = i by omega]
  · rw [nat_testBit_lt_of_le (UInt64.toNat_lt _) (show 64 ≤ i by omega),
      nat_testBit_lt_of_le (UInt64.toNat_lt v) (show 64 ≤ i by omega)]

/-! ## 4. Core x86-64 Instruction AST, Encoder & Decoder -/

/-- Minimal x86-64 instruction subset actually emitted by Fermix's native backend. -/
inductive X64Instr where
  | movRR          (dst src : Reg64)
  | movImm64       (dst : Reg64) (imm : UInt64)
  | movLoadDisp32  (dst base : Reg64) (disp : UInt32)
  | movStoreDisp32 (base src : Reg64) (disp : UInt32)
  | leaDisp32      (dst base : Reg64) (disp : UInt32)
  | addRR          (dst src : Reg64)
  | subRR          (dst src : Reg64)
  | subRspImm32    (imm : UInt32)
  | addRspImm32    (imm : UInt32)
  | xorRR          (dst src : Reg64)
  | andRR          (dst src : Reg64)
  | orRR           (dst src : Reg64)
  | imulRR         (dst src : Reg64)
  | cmpRR          (lhs rhs : Reg64)
  | testRR         (lhs rhs : Reg64)
  | pushR          (r : Reg64)
  | popR           (r : Reg64)
  | callRel32      (rel : UInt32)
  | jmpRel32       (rel : UInt32)
  | jccRel32       (cc : CondCode) (rel : UInt32)
  | ret
  | nop
  | ud2
  | syscall
  | movsdRR        (dst src : Xmm16)
  | addsdRR        (dst src : Xmm16)
  | subsdRR        (dst src : Xmm16)
  | mulsdRR        (dst src : Xmm16)
  | divsdRR        (dst src : Xmm16)
  deriving DecidableEq, Repr

/-- Encode a ModRM + optional SIB (`0x24` for base `RSP`/`R12`) + `disp32` memory operand. -/
def encodeMemDisp32 (reg base : Reg64) (disp : UInt32) : List UInt8 :=
  let modrm := mkModRM 2 reg.low3 base.low3
  let sib : List UInt8 := if base.low3 == 4 then [0x24] else []
  [modrm] ++ sib ++ encodeU32LE disp

/-- Encode an optional REX prefix for scalar SSE2 register-to-register instructions. -/
def encodeSseRex (dst src : Xmm16) : List UInt8 :=
  if dst.extBit || src.extBit then
    [mkRex false dst.extBit false src.extBit]
  else
    []

/-- Deterministic byte-level x86-64 instruction encoder matching `elf64_direct.fmx` and
`coff64_direct.fmx`. -/
def encodeInstr : X64Instr → List UInt8
  | .movRR dst src =>
      [mkRex true src.extBit false dst.extBit, 0x89, mkModRM 3 src.low3 dst.low3]
  | .movImm64 dst imm =>
      [mkRex true false false dst.extBit, 0xB8 + dst.low3] ++ encodeU64LE imm
  | .movLoadDisp32 dst base disp =>
      [mkRex true dst.extBit false base.extBit, 0x8B] ++ encodeMemDisp32 dst base disp
  | .movStoreDisp32 base src disp =>
      [mkRex true src.extBit false base.extBit, 0x89] ++ encodeMemDisp32 src base disp
  | .leaDisp32 dst base disp =>
      [mkRex true dst.extBit false base.extBit, 0x8D] ++ encodeMemDisp32 dst base disp
  | .addRR dst src =>
      [mkRex true src.extBit false dst.extBit, 0x01, mkModRM 3 src.low3 dst.low3]
  | .subRR dst src =>
      [mkRex true src.extBit false dst.extBit, 0x29, mkModRM 3 src.low3 dst.low3]
  | .subRspImm32 imm =>
      [0x48, 0x81, 0xEC] ++ encodeU32LE imm
  | .addRspImm32 imm =>
      [0x48, 0x81, 0xC4] ++ encodeU32LE imm
  | .xorRR dst src =>
      [mkRex true src.extBit false dst.extBit, 0x31, mkModRM 3 src.low3 dst.low3]
  | .andRR dst src =>
      [mkRex true src.extBit false dst.extBit, 0x21, mkModRM 3 src.low3 dst.low3]
  | .orRR dst src =>
      [mkRex true src.extBit false dst.extBit, 0x09, mkModRM 3 src.low3 dst.low3]
  | .imulRR dst src =>
      [mkRex true dst.extBit false src.extBit, 0x0F, 0xAF, mkModRM 3 dst.low3 src.low3]
  | .cmpRR lhs rhs =>
      [mkRex true rhs.extBit false lhs.extBit, 0x39, mkModRM 3 rhs.low3 lhs.low3]
  | .testRR lhs rhs =>
      [mkRex true rhs.extBit false lhs.extBit, 0x85, mkModRM 3 rhs.low3 lhs.low3]
  | .pushR r =>
      (if r.extBit then [0x41] else []) ++ [0x50 + r.low3]
  | .popR r =>
      (if r.extBit then [0x41] else []) ++ [0x58 + r.low3]
  | .callRel32 rel =>
      [0xE8] ++ encodeU32LE rel
  | .jmpRel32 rel =>
      [0xE9] ++ encodeU32LE rel
  | .jccRel32 cc rel =>
      [0x0F, 0x80 + cc.toUInt8] ++ encodeU32LE rel
  | .ret     => [0xC3]
  | .nop     => [0x90]
  | .ud2     => [0x0F, 0x0B]
  | .syscall => [0x0F, 0x05]
  | .movsdRR dst src =>
      [0xF2] ++ encodeSseRex dst src ++ [0x0F, 0x10, mkModRM 3 dst.low3 src.low3]
  | .addsdRR dst src =>
      [0xF2] ++ encodeSseRex dst src ++ [0x0F, 0x58, mkModRM 3 dst.low3 src.low3]
  | .subsdRR dst src =>
      [0xF2] ++ encodeSseRex dst src ++ [0x0F, 0x5C, mkModRM 3 dst.low3 src.low3]
  | .mulsdRR dst src =>
      [0xF2] ++ encodeSseRex dst src ++ [0x0F, 0x59, mkModRM 3 dst.low3 src.low3]
  | .divsdRR dst src =>
      [0xF2] ++ encodeSseRex dst src ++ [0x0F, 0x5E, mkModRM 3 dst.low3 src.low3]

/-- Decode a `mod = 2` ModRM + optional SIB + `disp32` operand. -/
def decodeMemDisp32 (rExt bExt : Bool) : List UInt8 → Option (Reg64 × Reg64 × UInt32 × List UInt8)
  | modrm :: tail =>
      if modrmMod modrm == 2 then
        match Reg64.ofBits rExt (modrmReg modrm), Reg64.ofBits bExt (modrmRm modrm) with
        | some reg, some base =>
            if modrmRm modrm == 4 then
              match tail with
              | 0x24 :: tail' =>
                  match decodeU32LE tail' with
                  | some (disp, rest) => some (reg, base, disp, rest)
                  | none => none
              | _ => none
            else
              match decodeU32LE tail with
              | some (disp, rest) => some (reg, base, disp, rest)
              | none => none
        | _, _ => none
      else
        none
  | [] => none

private def decodeRR (rExt bExt : Bool) (modrm : UInt8) : Option (Reg64 × Reg64) :=
  if modrmMod modrm == 3 then
    match Reg64.ofBits rExt (modrmReg modrm), Reg64.ofBits bExt (modrmRm modrm) with
    | some reg, some rm => some (reg, rm)
    | _, _ => none
  else
    none

private def decodeXmmRR (rExt bExt : Bool) (modrm : UInt8) : Option (Xmm16 × Xmm16) :=
  if modrmMod modrm == 3 then
    match Xmm16.ofBits rExt (modrmReg modrm), Xmm16.ofBits bExt (modrmRm modrm) with
    | some dst, some src => some (dst, src)
    | _, _ => none
  else
    none

private def decodeSseBody (rExt bExt : Bool) : List UInt8 → Option (X64Instr × List UInt8)
  | 0x0F :: 0x10 :: modrm :: rest =>
      match decodeXmmRR rExt bExt modrm with
      | some (dst, src) => some (.movsdRR dst src, rest)
      | none => none
  | 0x0F :: 0x58 :: modrm :: rest =>
      match decodeXmmRR rExt bExt modrm with
      | some (dst, src) => some (.addsdRR dst src, rest)
      | none => none
  | 0x0F :: 0x5C :: modrm :: rest =>
      match decodeXmmRR rExt bExt modrm with
      | some (dst, src) => some (.subsdRR dst src, rest)
      | none => none
  | 0x0F :: 0x59 :: modrm :: rest =>
      match decodeXmmRR rExt bExt modrm with
      | some (dst, src) => some (.mulsdRR dst src, rest)
      | none => none
  | 0x0F :: 0x5E :: modrm :: rest =>
      match decodeXmmRR rExt bExt modrm with
      | some (dst, src) => some (.divsdRR dst src, rest)
      | none => none
  | _ => none

/-- Byte-stream decoder for the `X64Instr` subset. -/
def decodeInstr : List UInt8 → Option (X64Instr × List UInt8)
  | [] => none
  | b :: tail =>
      if b == 0xC3 then some (.ret, tail)
      else if b == 0x90 then some (.nop, tail)
      else if b == 0x0F then
        match tail with
        | 0x0B :: rest => some (.ud2, rest)
        | 0x05 :: rest => some (.syscall, rest)
        | op :: tail' =>
            if op >= 0x80 && op <= 0x8F then
              match CondCode.ofUInt8? (op - 0x80), decodeU32LE tail' with
              | some cc, some (rel, rest) => some (.jccRel32 cc rel, rest)
              | _, _ => none
            else
              none
        | [] => none
      else if b == 0xE8 then
        match decodeU32LE tail with
        | some (rel, rest) => some (.callRel32 rel, rest)
        | none => none
      else if b == 0xE9 then
        match decodeU32LE tail with
        | some (rel, rest) => some (.jmpRel32 rel, rest)
        | none => none
      else if b == 0x41 then
        match tail with
        | op :: rest =>
            if op >= 0x50 && op <= 0x57 then
              match Reg64.ofBits true (op - 0x50) with
              | some r => some (.pushR r, rest)
              | none => none
            else if op >= 0x58 && op <= 0x5F then
              match Reg64.ofBits true (op - 0x58) with
              | some r => some (.popR r, rest)
              | none => none
            else
              none
        | [] => none
      else if b == 0xF2 then
        match tail with
        | b' :: tail' =>
            if isRex b' && !rexW b' && !rexX b' then
              decodeSseBody (rexR b') (rexB b') tail'
            else
              decodeSseBody false false tail
        | [] => none
      else if b >= 0x50 && b <= 0x57 then
        match Reg64.ofBits false (b - 0x50) with
        | some r => some (.pushR r, tail)
        | none => none
      else if b >= 0x58 && b <= 0x5F then
        match Reg64.ofBits false (b - 0x58) with
        | some r => some (.popR r, tail)
        | none => none
      else if isRex b && rexW b && !rexX b then
        let rExt := rexR b
        let bExt := rexB b
        match tail with
        | 0x89 :: modrm :: rest =>
            if modrmMod modrm == 3 then
              match decodeRR rExt bExt modrm with
              | some (src, dst) => some (.movRR dst src, rest)
              | none => none
            else
              match decodeMemDisp32 rExt bExt (modrm :: rest) with
              | some (src, base, disp, rest') => some (.movStoreDisp32 base src disp, rest')
              | none => none
        | 0x8B :: tail' =>
            match decodeMemDisp32 rExt bExt tail' with
            | some (dst, base, disp, rest') => some (.movLoadDisp32 dst base disp, rest')
            | none => none
        | 0x8D :: tail' =>
            match decodeMemDisp32 rExt bExt tail' with
            | some (dst, base, disp, rest') => some (.leaDisp32 dst base disp, rest')
            | none => none
        | 0x01 :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (src, dst) => some (.addRR dst src, rest)
            | none => none
        | 0x29 :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (src, dst) => some (.subRR dst src, rest)
            | none => none
        | 0x81 :: 0xEC :: tail' =>
            if b == 0x48 then
              match decodeU32LE tail' with
              | some (imm, rest') => some (.subRspImm32 imm, rest')
              | none => none
            else none
        | 0x81 :: 0xC4 :: tail' =>
            if b == 0x48 then
              match decodeU32LE tail' with
              | some (imm, rest') => some (.addRspImm32 imm, rest')
              | none => none
            else none
        | 0x31 :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (src, dst) => some (.xorRR dst src, rest)
            | none => none
        | 0x21 :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (src, dst) => some (.andRR dst src, rest)
            | none => none
        | 0x09 :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (src, dst) => some (.orRR dst src, rest)
            | none => none
        | 0x0F :: 0xAF :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (dst, src) => some (.imulRR dst src, rest)
            | none => none
        | 0x39 :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (rhs, lhs) => some (.cmpRR lhs rhs, rest)
            | none => none
        | 0x85 :: modrm :: rest =>
            match decodeRR rExt bExt modrm with
            | some (rhs, lhs) => some (.testRR lhs rhs, rest)
            | none => none
        | op :: tail' =>
            if !rExt && op >= 0xB8 && op <= 0xBF then
              match Reg64.ofBits bExt (op - 0xB8), decodeU64LE tail' with
              | some dst, some (imm, rest') => some (.movImm64 dst imm, rest')
              | _, _ => none
            else
              none
        | [] => none
      else
        none

/-! ## 5. Encoder/Decoder Round-Trip Soundness & Injectivity -/

private theorem decodeRR_mkModRM (reg rm : Reg64) :
    decodeRR reg.extBit rm.extBit (mkModRM 3 reg.low3 rm.low3) = some (reg, rm) := by
  cases reg <;> cases rm <;> decide

private theorem decodeXmmRR_mkModRM (dst src : Xmm16) :
    decodeXmmRR dst.extBit src.extBit (mkModRM 3 dst.low3 src.low3) = some (dst, src) := by
  cases dst <;> cases src <;> decide

private theorem decodeMemDisp32_encodeMemDisp32 (reg base : Reg64) (disp : UInt32)
    (rest : List UInt8) :
    decodeMemDisp32 reg.extBit base.extBit (encodeMemDisp32 reg base disp ++ rest) =
      some (reg, base, disp, rest) := by
  unfold encodeMemDisp32
  by_cases h4 : base.low3 == 4
  · simp only [h4, ite_true, List.cons_append, List.nil_append, decodeMemDisp32]
    have hm : modrmMod (mkModRM 2 reg.low3 base.low3) = 2 := by
      cases reg <;> cases base <;> decide
    have hr : modrmReg (mkModRM 2 reg.low3 base.low3) = reg.low3 := by
      cases reg <;> cases base <;> decide
    have hrm : modrmRm (mkModRM 2 reg.low3 base.low3) = base.low3 := by
      cases reg <;> cases base <;> decide
    simp only [hm, hr, hrm, h4, Reg64.ofBits_roundtrip, decodeU32LE_encodeU32LE]
    rfl
  · simp only [h4, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append,
      decodeMemDisp32]
    have hm : modrmMod (mkModRM 2 reg.low3 base.low3) = 2 := by
      cases reg <;> cases base <;> decide
    have hr : modrmReg (mkModRM 2 reg.low3 base.low3) = reg.low3 := by
      cases reg <;> cases base <;> decide
    have hrm : modrmRm (mkModRM 2 reg.low3 base.low3) = base.low3 := by
      cases reg <;> cases base <;> decide
    simp only [hm, hr, hrm, h4, Reg64.ofBits_roundtrip, decodeU32LE_encodeU32LE]
    rfl

private theorem modrmMod_disp32_ne_3 (reg base : Reg64) :
    (modrmMod (mkModRM 2 reg.low3 base.low3) == 3) = false := by
  cases reg <;> cases base <;> decide

private theorem rex_w_prefix (r b : Reg64) :
    let h := mkRex true r.extBit false b.extBit
    (h == 0xC3) = false ∧ (h == 0x90) = false ∧ (h == 0x0F) = false ∧
    (h == 0xE8) = false ∧ (h == 0xE9) = false ∧ (h == 0x41) = false ∧
    (h == 0xF2) = false ∧
    (h >= 0x50 && h <= 0x57) = false ∧ (h >= 0x58 && h <= 0x5F) = false ∧
    (isRex h && rexW h && !rexX h) = true ∧
    rexR h = r.extBit ∧ rexB h = b.extBit := by
  cases r <;> cases b <;> decide

private theorem decodeInstr_sse_prefix (dst src : Xmm16) (op : UInt8) (rest : List UInt8) :
    decodeInstr (0xF2 :: (encodeSseRex dst src ++ (0x0F :: op :: mkModRM 3 dst.low3 src.low3 :: rest))) =
      decodeSseBody dst.extBit src.extBit (0x0F :: op :: mkModRM 3 dst.low3 src.low3 :: rest) := by
  unfold encodeSseRex decodeInstr
  by_cases he : dst.extBit || src.extBit
  · simp only [he, ite_true, List.cons_append, List.nil_append]
    have h := rex_roundtrip false dst.extBit false src.extBit
    simp only [show (0xF2 == (0xC3 : UInt8)) = false by decide,
      show (0xF2 == (0x90 : UInt8)) = false by decide,
      show (0xF2 == (0x0F : UInt8)) = false by decide,
      show (0xF2 == (0xE8 : UInt8)) = false by decide,
      show (0xF2 == (0xE9 : UInt8)) = false by decide,
      show (0xF2 == (0x41 : UInt8)) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Bool.not_false, Bool.and_true]
  · simp only [he, Bool.false_eq_true, ite_false, List.nil_append]
    have hd : dst.extBit = false := by
      cases h1 : dst.extBit <;> cases h2 : src.extBit <;> simp_all
    have hs : src.extBit = false := by
      cases h1 : dst.extBit <;> cases h2 : src.extBit <;> simp_all
    simp [hd, hs, isRex]

/-- **Encoder/Decoder Round-Trip Soundness Theorem**:
For every instruction `ins` in `X64Instr` and every trailing byte stream `rest`,
decoding `encodeInstr ins ++ rest` yields `some (ins, rest)` exactly. -/
theorem decodeInstr_encodeInstr (ins : X64Instr) (rest : List UInt8) :
    decodeInstr (encodeInstr ins ++ rest) = some (ins, rest) := by
  cases ins with
  | ret => rfl
  | nop => rfl
  | ud2 => rfl
  | syscall => rfl
  | callRel32 rel =>
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        decodeU32LE_encodeU32LE]
      rfl
  | jmpRel32 rel =>
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        decodeU32LE_encodeU32LE]
      rfl
  | jccRel32 cc rel =>
      cases cc <;>
        simp [encodeInstr, CondCode.toUInt8, decodeInstr, decodeU32LE_encodeU32LE,
          CondCode.ofUInt8?]
  | pushR r =>
      cases r <;>
        simp [encodeInstr, Reg64.extBit, Reg64.low3, Reg64.toUInt8, decodeInstr, Reg64.ofBits]
  | popR r =>
      cases r <;>
        simp [encodeInstr, Reg64.extBit, Reg64.low3, Reg64.toUInt8, decodeInstr, Reg64.ofBits]
  | movRR dst src =>
      have hp := rex_w_prefix src dst
      have hmod : (modrmMod (mkModRM 3 src.low3 dst.low3) == 3) = true := by
        cases src <;> cases dst <;> decide
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, hmod, decodeRR_mkModRM]
  | movImm64 dst imm =>
      have hp := rex_w_prefix .rax dst
      have h0 : (Reg64.rax.extBit) = false := rfl
      rw [h0] at hp
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true]
      cases dst <;> simp [Reg64.low3, Reg64.toUInt8, Reg64.extBit, decodeU64LE_encodeU64LE,
        Reg64.ofBits]
  | movLoadDisp32 dst base disp =>
      have hp := rex_w_prefix dst base
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeMemDisp32_encodeMemDisp32]
  | movStoreDisp32 base src disp =>
      have hp := rex_w_prefix src base
      have hne3 : (modrmMod (mkModRM 2 src.low3 base.low3) == 3) = false :=
        modrmMod_disp32_ne_3 src base
      have hmem := decodeMemDisp32_encodeMemDisp32 src base disp rest
      unfold encodeMemDisp32 at hmem
      simp only [encodeInstr, encodeMemDisp32, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, hne3]
      simp only [List.nil_append, List.cons_append] at hmem
      rw [hmem]
  | leaDisp32 dst base disp =>
      have hp := rex_w_prefix dst base
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeMemDisp32_encodeMemDisp32]
  | addRR dst src =>
      have hp := rex_w_prefix src dst
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | subRR dst src =>
      have hp := rex_w_prefix src dst
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | subRspImm32 imm =>
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        decodeU32LE_encodeU32LE]
      rfl
  | addRspImm32 imm =>
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        decodeU32LE_encodeU32LE]
      rfl
  | xorRR dst src =>
      have hp := rex_w_prefix src dst
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | andRR dst src =>
      have hp := rex_w_prefix src dst
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | orRR dst src =>
      have hp := rex_w_prefix src dst
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | imulRR dst src =>
      have hp := rex_w_prefix dst src
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | cmpRR lhs rhs =>
      have hp := rex_w_prefix rhs lhs
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | testRR lhs rhs =>
      have hp := rex_w_prefix rhs lhs
      simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr,
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
        Bool.false_eq_true, ite_false, ite_true, decodeRR_mkModRM]
  | movsdRR dst src =>
      simp only [encodeInstr, List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeInstr_sse_prefix dst src 0x10 rest]
      simp only [decodeSseBody, decodeXmmRR_mkModRM]
  | addsdRR dst src =>
      simp only [encodeInstr, List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeInstr_sse_prefix dst src 0x58 rest]
      simp only [decodeSseBody, decodeXmmRR_mkModRM]
  | subsdRR dst src =>
      simp only [encodeInstr, List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeInstr_sse_prefix dst src 0x5C rest]
      simp only [decodeSseBody, decodeXmmRR_mkModRM]
  | mulsdRR dst src =>
      simp only [encodeInstr, List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeInstr_sse_prefix dst src 0x59 rest]
      simp only [decodeSseBody, decodeXmmRR_mkModRM]
  | divsdRR dst src =>
      simp only [encodeInstr, List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeInstr_sse_prefix dst src 0x5E rest]
      simp only [decodeSseBody, decodeXmmRR_mkModRM]

/-- **Encoding Injectivity**: distinct `X64Instr` values never encode to the same byte list. -/
theorem encodeInstr_injective {ins1 ins2 : X64Instr}
    (h : encodeInstr ins1 = encodeInstr ins2) : ins1 = ins2 := by
  have h1 := decodeInstr_encodeInstr ins1 []
  have h2 := decodeInstr_encodeInstr ins2 []
  rw [h] at h1
  rw [h1] at h2
  exact (Prod.mk.inj (Option.some.inj h2)).1

/-! ## 6. Small-Step Register/Flag/Stack Machine Semantics & Laws -/

/-- Minimal x86-64 CPU state for semantic law proofs. -/
structure CpuState where
  regs   : Reg64 → UInt64
  xmm    : Xmm16 → UInt64
  mem    : UInt64 → UInt64
  zf     : Bool
  sf     : Bool
  rip    : UInt64
  halted : Bool

/-- Update a single GPR in `CpuState`. -/
def CpuState.setReg (s : CpuState) (r : Reg64) (v : UInt64) : CpuState :=
  { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- Update a 64-bit word in memory. -/
def CpuState.setMem (s : CpuState) (addr v : UInt64) : CpuState :=
  { s with mem := fun a => if a = addr then v else s.mem a }

/-- Update `ZF` and `SF` from a 64-bit ALU result. -/
def CpuState.setFlagsSZ (s : CpuState) (res : UInt64) : CpuState :=
  { s with zf := res == 0, sf := (res >>> 63) != 0 }

/-- Small-step semantics for `X64Instr`. -/
def stepInstr (s : CpuState) (ins : X64Instr) : CpuState :=
  let nextRip := s.rip + (encodeInstr ins).length.toUInt64
  let s' := { s with rip := nextRip }
  match ins with
  | .movRR dst src => s'.setReg dst (s.regs src)
  | .movImm64 dst imm => s'.setReg dst imm
  | .movLoadDisp32 dst base disp => s'.setReg dst (s.mem (s.regs base + disp.toUInt64))
  | .movStoreDisp32 base src disp => s'.setMem (s.regs base + disp.toUInt64) (s.regs src)
  | .leaDisp32 dst base disp => s'.setReg dst (s.regs base + disp.toUInt64)
  | .addRR dst src =>
      let res := s.regs dst + s.regs src
      (s'.setReg dst res).setFlagsSZ res
  | .subRR dst src =>
      let res := s.regs dst - s.regs src
      (s'.setReg dst res).setFlagsSZ res
  | .subRspImm32 imm => s'.setReg .rsp (s.regs .rsp - imm.toUInt64)
  | .addRspImm32 imm => s'.setReg .rsp (s.regs .rsp + imm.toUInt64)
  | .xorRR dst src =>
      let res := s.regs dst ^^^ s.regs src
      (s'.setReg dst res).setFlagsSZ res
  | .andRR dst src =>
      let res := s.regs dst &&& s.regs src
      (s'.setReg dst res).setFlagsSZ res
  | .orRR dst src =>
      let res := s.regs dst ||| s.regs src
      (s'.setReg dst res).setFlagsSZ res
  | .imulRR dst src =>
      let res := s.regs dst * s.regs src
      (s'.setReg dst res).setFlagsSZ res
  | .cmpRR lhs rhs => s'.setFlagsSZ (s.regs lhs - s.regs rhs)
  | .testRR lhs rhs => s'.setFlagsSZ (s.regs lhs &&& s.regs rhs)
  | .pushR r =>
      let rsp' := s.regs .rsp - 8
      (s'.setMem rsp' (s.regs r)).setReg .rsp rsp'
  | .popR r =>
      let rsp := s.regs .rsp
      let v := s.mem rsp
      (s'.setReg .rsp (rsp + 8)).setReg r v
  | .callRel32 rel =>
      let rsp' := s.regs .rsp - 8
      { (s'.setMem rsp' nextRip).setReg .rsp rsp' with rip := nextRip + rel.toUInt64 }
  | .jmpRel32 rel => { s' with rip := nextRip + rel.toUInt64 }
  | .jccRel32 _ rel => { s' with rip := nextRip + rel.toUInt64 }
  | .ret =>
      let rsp := s.regs .rsp
      { s'.setReg .rsp (rsp + 8) with rip := s.mem rsp }
  | .nop => s'
  | .ud2 => { s' with halted := true }
  | .syscall => s'
  | .movsdRR dst src =>
      { s' with xmm := fun x => if x = dst then s.xmm src else s.xmm x }
  | .addsdRR _ _ | .subsdRR _ _ | .mulsdRR _ _ | .divsdRR _ _ => s'

/-- `xor r, r` always zeroes register `r` and sets `ZF = true`. -/
theorem xor_self_zeroes_reg (s : CpuState) (r : Reg64) :
    let s' := stepInstr s (.xorRR r r)
    s'.regs r = 0 ∧ s'.zf = true := by
  simp only [stepInstr, CpuState.setFlagsSZ, CpuState.setReg, UInt64.xor_self,
    ite_true, beq_self_eq_true, and_self]

/-- `push r` followed by `pop r` restores both `RSP` and `r`. -/
theorem push_pop_roundtrip (s : CpuState) (r : Reg64) :
    let s' := stepInstr (stepInstr s (.pushR r)) (.popR r)
    s'.regs .rsp = s.regs .rsp ∧ s'.regs r = s.regs r := by
  by_cases h : r = .rsp
  · subst h
    simp only [stepInstr, CpuState.setReg, CpuState.setMem, ite_true, and_self]
  · simp only [stepInstr, CpuState.setReg, CpuState.setMem, ite_true, h,
      show ¬(Reg64.rsp = r) from fun heq => h heq.symm, ite_false]
    exact ⟨UInt64.sub_add_cancel (s.regs .rsp) 8, trivial⟩

/-- `sub rsp, n` followed by `add rsp, n` restores `RSP`. -/
theorem sub_add_rsp_roundtrip (s : CpuState) (n : UInt32) :
    (stepInstr (stepInstr s (.subRspImm32 n)) (.addRspImm32 n)).regs .rsp = s.regs .rsp := by
  simp only [stepInstr, CpuState.setReg, ite_true]
  exact UInt64.sub_add_cancel (s.regs .rsp) n.toUInt64

/-- `sub rsp, n` preserves 16-byte stack alignment whenever `n % 16 = 0`. -/
theorem sub_rsp_preserves_align16 (s : CpuState) (n : UInt32)
    (halign : (s.regs .rsp).toNat % 16 = 0)
    (hn : n.toNat % 16 = 0) :
    ((stepInstr s (.subRspImm32 n)).regs .rsp).toNat % 16 = 0 := by
  simp only [stepInstr, CpuState.setReg, ite_true]
  rw [UInt64.toNat_sub]
  have hnt : n.toUInt64.toNat = n.toNat := by simp [UInt32.toNat_toUInt64]
  rw [hnt]
  have hlt : n.toNat < 2 ^ 64 := by
    have := n.toNat_lt; omega
  have hmod16 : (2 ^ 64 : Nat) % 16 = 0 := by decide
  have h1 : (2 ^ 64 - n.toNat + (s.regs .rsp).toNat) % 2 ^ 64 % 16 =
      (2 ^ 64 - n.toNat + (s.regs .rsp).toNat) % 16 := by
    exact Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)
  rw [h1]
  omega

/-- `mov dst, src` preserves every register other than `dst`. -/
theorem mov_rr_preserves_other_regs (s : CpuState) (dst src r : Reg64) (hne : r ≠ dst) :
    (stepInstr s (.movRR dst src)).regs r = s.regs r := by
  simp only [stepInstr, CpuState.setReg, hne, ite_false]

/-! ## 7. Concrete x86-64 Byte-Encoding Anchors (`by decide`) -/

theorem enc_ret_anchor : encodeInstr .ret = [0xC3] := by decide
theorem enc_ud2_anchor : encodeInstr .ud2 = [0x0F, 0x0B] := by decide
theorem enc_syscall_anchor : encodeInstr .syscall = [0x0F, 0x05] := by decide
theorem enc_push_rbp_anchor : encodeInstr (.pushR .rbp) = [0x55] := by decide
theorem enc_mov_rbp_rsp_anchor : encodeInstr (.movRR .rbp .rsp) = [0x48, 0x89, 0xE5] := by decide
theorem enc_xor_rax_rax_anchor : encodeInstr (.xorRR .rax .rax) = [0x48, 0x31, 0xC0] := by decide
theorem enc_addsd_xmm0_xmm1_anchor :
    encodeInstr (.addsdRR .xmm0 .xmm1) = [0xF2, 0x0F, 0x58, 0xC1] := by decide

end FermixFormal.X86IsaSubset
