/-!
# `FermixFormal.BackendTV` — Native Backend Translation Validation Soundness (ADR-F04)

Pure-kernel Lean 4 soundness proofs for Fermix's native backend translation validation pipeline
(`CoreIR -> RTL -> RTL_Opt -> LTL (RegAlloc/SpillMap) -> Linear -> Mach -> Mach_Opt`):

1. **Exact 64-bit machine word semantics (`Word := BitVec 64`)**: replaces unbounded mathematical
   integers with exact two's-complement 64-bit bitvectors (`+`, `-`, `*`, unary `-`, `<<<`).
2. **Complete RTL rewrite & optimization soundness** (all 12 backend RTL rewrite rules plus
   commutative and shift strength-reduction variants):
   - Constant folding: `const_fold_add`, `const_fold_sub`, `const_fold_mul`, `const_fold_neg`
   - Algebraic identities: `alg_add_zero` (left/right), `alg_sub_zero`, `alg_sub_self`,
     `alg_mul_one` (left/right), `alg_mul_zero` (left/right)
   - Copy / dead-code elimination: `self_mov_elim`, `const_prop_mov`, `dce_pure_def`
   - Power-of-two shift strength reduction: `rtl_strength_reduce_shl` (`x * (1#64 <<< k) = x <<< k`)
3. **Real physical register + stack spill-slot semantics (`Loc.reg | Loc.spill`)**:
   - Models `MachState` with disjoint physical registers (`regs : PReg → Word`), stack spill memory
     (`stack : Slot → Word`), stack pointer (`sp : Word`), and frame pointer (`fp : Word`).
   - Proves injective register+spill allocation soundness (`regalloc_injective_sound`) and concrete
     scratch-register RTL-to-Mach lowering soundness (`lower_rtl_to_mach_sound`) across all RTL
     instructions, including `loadSpill` / `storeSpill` memory traffic.
4. **Mach peephole & N2/N4 optimization soundness**:
   - `mach_self_mov_elim_sound`, `mach_redundant_pair_elim_sound`, `mach_spill_reload_elim_sound`,
     `lea_rr_fusion_sound`, `lea_ri_fusion_sound`, `shl_pow2_sound`, `loop_inversion_sound`,
     and `tail_rec_loop_sound`.
5. **Non-tautological leaf frame-pointer omission (`leaf_omit_fp_sound` & `leaf_omit_fp_refines_framed`)**:
   - Models real prologue/epilogue stack pointer and frame pointer mutations (`pushFp`, `setFpSp`,
     `subSp`, `addSp`, `popFp`) inside `stepMach`, proving by structural induction on `body` that a
     zero-spill, callee-saved-clean leaf body preserves `sp`, `fp`, stack slots, and callee-saved
     registers, and refines the full framed execution on all caller-visible state.
-/

namespace FermixFormal.BackendTV

/-! ## 1. Exact 64-Bit Machine Word & Storage Model -/

/-- Exact 64-bit two's-complement machine word. -/
abbrev Word := BitVec 64

/-- Virtual register identifier in RTL. -/
abbrev VReg := Nat

/-- Physical register identifier in LTL/Mach. -/
abbrev PReg := Nat

/-- Stack spill slot index in LTL/Mach. -/
abbrev Slot := Nat

/-- Virtual register environment for RTL semantics. -/
abbrev VEnv := VReg → Word

/-- Physical register file for Mach semantics. -/
abbrev RegFile := PReg → Word

/-- Stack spill-slot memory for Mach semantics. -/
abbrev StackMem := Slot → Word

/-- Functional map update for environments, register files, and stack memory. -/
def upd {α : Type} [DecidableEq α] (f : α → Word) (k : α) (v : Word) : α → Word :=
  fun x => if x = k then v else f x

@[simp]
theorem upd_self {α : Type} [DecidableEq α] (f : α → Word) (k : α) (v : Word) :
    upd f k v k = v := by
  simp [upd]

@[simp]
theorem upd_ne {α : Type} [DecidableEq α] (f : α → Word) (k x : α) (v : Word) (h : x ≠ k) :
    upd f k v x = f x := by
  simp [upd, h]

theorem upd_idem_val {α : Type} [DecidableEq α] (f : α → Word) (k : α) :
    upd f k (f k) = f := by
  funext x
  by_cases h : x = k
  · subst h; simp [upd]
  · simp [upd, h]

/-- Physical storage location assigned by register allocation: either a physical register
or a stack spill slot. -/
inductive Loc where
  | reg (r : PReg)
  | spill (s : Slot)
  deriving DecidableEq, Repr

/-- Machine state with physical registers, stack spill memory, stack pointer, and frame pointer. -/
structure MachState where
  regs : RegFile
  stack : StackMem
  sp : Word
  fp : Word

/-- Read a 64-bit word from an allocated location (register or stack spill slot). -/
def readLoc (st : MachState) : Loc → Word
  | .reg r => st.regs r
  | .spill s => st.stack s

/-- Write a 64-bit word to an allocated location without disturbing `sp` or `fp`. -/
def writeLoc (st : MachState) (loc : Loc) (v : Word) : MachState :=
  match loc with
  | .reg r => { st with regs := upd st.regs r v }
  | .spill s => { st with stack := upd st.stack s v }

@[simp]
theorem readLoc_writeLoc_self (st : MachState) (loc : Loc) (v : Word) :
    readLoc (writeLoc st loc v) loc = v := by
  cases loc <;> simp [readLoc, writeLoc]

@[simp]
theorem readLoc_writeLoc_ne (st : MachState) (l1 l2 : Loc) (v : Word) (h : l2 ≠ l1) :
    readLoc (writeLoc st l1 v) l2 = readLoc st l2 := by
  cases l1 <;> cases l2 <;> simp [readLoc, writeLoc] at h ⊢
  · exact upd_ne st.regs _ _ v h
  · exact upd_ne st.stack _ _ v h

@[simp]
theorem writeLoc_sp (st : MachState) (loc : Loc) (v : Word) :
    (writeLoc st loc v).sp = st.sp := by
  cases loc <;> rfl

@[simp]
theorem writeLoc_fp (st : MachState) (loc : Loc) (v : Word) :
    (writeLoc st loc v).fp = st.fp := by
  cases loc <;> rfl

/-! ## 2. RTL Semantics & Complete Rewrite Soundness (All 12+ Rules) -/

/-- Pure value-producing RTL instructions on exact 64-bit machine words. -/
inductive RtlInstr where
  | nop
  | const (dst : VReg) (imm : Word)
  | mov (dst src : VReg)
  | add (dst lhs rhs : VReg)
  | sub (dst lhs rhs : VReg)
  | mul (dst lhs rhs : VReg)
  | neg (dst src : VReg)
  | shlI (dst src : VReg) (shift : Nat)
  deriving DecidableEq, Repr

/-- Exact 64-bit operational semantics for a single RTL instruction. -/
def stepRtl (env : VEnv) : RtlInstr → VEnv
  | .nop => env
  | .const d imm => upd env d imm
  | .mov d s => upd env d (env s)
  | .add d a b => upd env d (env a + env b)
  | .sub d a b => upd env d (env a - env b)
  | .mul d a b => upd env d (env a * env b)
  | .neg d s => upd env d (-env s)
  | .shlI d s k => upd env d (env s <<< k)

/-- Optional destination virtual register written by an RTL instruction. -/
def rtlDef : RtlInstr → Option VReg
  | .nop => none
  | .const d _ => some d
  | .mov d _ => some d
  | .add d _ _ => some d
  | .sub d _ _ => some d
  | .mul d _ _ => some d
  | .neg d _ => some d
  | .shlI d _ _ => some d

/-- Set of virtual registers referenced (defined or used) by an RTL instruction. -/
def rtlVars : RtlInstr → VReg → Prop
  | .nop, _ => False
  | .const d _, v => v = d
  | .mov d s, v => v = d ∨ v = s
  | .add d a b, v => v = d ∨ v = a ∨ v = b
  | .sub d a b, v => v = d ∨ v = a ∨ v = b
  | .mul d a b, v => v = d ∨ v = a ∨ v = b
  | .neg d s, v => v = d ∨ v = s
  | .shlI d s _, v => v = d ∨ v = s

/-- Exact 64-bit shift-left equals multiplication by `1#64 <<< k` for every `k : Nat`. -/
theorem bv64_mul_pow2_eq_shl (x : Word) (k : Nat) :
    x * (1#64 <<< k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : 1 % 2 ^ 64 = 1 := by decide
  rw [h1, Nat.one_mul, Nat.mul_mod_mod]

theorem rtl_const_fold_add (env : VEnv) (d a b : VReg) (c1 c2 : Word)
    (ha : env a = c1) (hb : env b = c2) :
    stepRtl env (.add d a b) = stepRtl env (.const d (c1 + c2)) := by
  simp [stepRtl, ha, hb]

theorem rtl_const_fold_sub (env : VEnv) (d a b : VReg) (c1 c2 : Word)
    (ha : env a = c1) (hb : env b = c2) :
    stepRtl env (.sub d a b) = stepRtl env (.const d (c1 - c2)) := by
  simp [stepRtl, ha, hb]

theorem rtl_const_fold_mul (env : VEnv) (d a b : VReg) (c1 c2 : Word)
    (ha : env a = c1) (hb : env b = c2) :
    stepRtl env (.mul d a b) = stepRtl env (.const d (c1 * c2)) := by
  simp [stepRtl, ha, hb]

theorem rtl_const_fold_neg (env : VEnv) (d s : VReg) (c : Word)
    (hs : env s = c) :
    stepRtl env (.neg d s) = stepRtl env (.const d (-c)) := by
  simp [stepRtl, hs]

theorem rtl_alg_add_zero (env : VEnv) (d a b : VReg) (hb : env b = 0#64) :
    stepRtl env (.add d a b) = stepRtl env (.mov d a) := by
  simp [stepRtl, hb]

theorem rtl_alg_add_zero_left (env : VEnv) (d a b : VReg) (ha : env a = 0#64) :
    stepRtl env (.add d a b) = stepRtl env (.mov d b) := by
  simp [stepRtl, ha]

theorem rtl_alg_sub_zero (env : VEnv) (d a b : VReg) (hb : env b = 0#64) :
    stepRtl env (.sub d a b) = stepRtl env (.mov d a) := by
  simp [stepRtl, hb]

theorem rtl_alg_sub_self (env : VEnv) (d a : VReg) :
    stepRtl env (.sub d a a) = stepRtl env (.const d 0#64) := by
  simp [stepRtl]

theorem rtl_alg_mul_one (env : VEnv) (d a b : VReg) (hb : env b = 1#64) :
    stepRtl env (.mul d a b) = stepRtl env (.mov d a) := by
  simp [stepRtl, hb]

theorem rtl_alg_mul_one_left (env : VEnv) (d a b : VReg) (ha : env a = 1#64) :
    stepRtl env (.mul d a b) = stepRtl env (.mov d b) := by
  simp [stepRtl, ha]

theorem rtl_alg_mul_zero (env : VEnv) (d a b : VReg) (hb : env b = 0#64) :
    stepRtl env (.mul d a b) = stepRtl env (.const d 0#64) := by
  simp [stepRtl, hb]

theorem rtl_alg_mul_zero_left (env : VEnv) (d a b : VReg) (ha : env a = 0#64) :
    stepRtl env (.mul d a b) = stepRtl env (.const d 0#64) := by
  simp [stepRtl, ha]

theorem rtl_self_mov_elim (env : VEnv) (d : VReg) :
    stepRtl env (.mov d d) = stepRtl env .nop := by
  simp [stepRtl, upd_idem_val]

theorem rtl_const_prop_mov (env : VEnv) (d s : VReg) (c : Word) (hs : env s = c) :
    stepRtl env (.mov d s) = stepRtl env (.const d c) := by
  simp [stepRtl, hs]

theorem rtl_dce_pure_def (env : VEnv) (live : VReg → Prop) (instr : RtlInstr)
    (h_dead : ∀ d, rtlDef instr = some d → ¬live d) :
    ∀ v, live v → stepRtl env instr v = stepRtl env .nop v := by
  intro v hv
  cases instr with
  | nop => rfl
  | const d imm =>
    have hne : v ≠ d := fun h => h_dead d rfl (h ▸ hv)
    simp [stepRtl, hne]
  | mov d s =>
    have hne : v ≠ d := fun h => h_dead d rfl (h ▸ hv)
    simp [stepRtl, hne]
  | add d a b =>
    have hne : v ≠ d := fun h => h_dead d rfl (h ▸ hv)
    simp [stepRtl, hne]
  | sub d a b =>
    have hne : v ≠ d := fun h => h_dead d rfl (h ▸ hv)
    simp [stepRtl, hne]
  | mul d a b =>
    have hne : v ≠ d := fun h => h_dead d rfl (h ▸ hv)
    simp [stepRtl, hne]
  | neg d s =>
    have hne : v ≠ d := fun h => h_dead d rfl (h ▸ hv)
    simp [stepRtl, hne]
  | shlI d s k =>
    have hne : v ≠ d := fun h => h_dead d rfl (h ▸ hv)
    simp [stepRtl, hne]

theorem rtl_strength_reduce_shl (env : VEnv) (d a b : VReg) (k : Nat)
    (hb : env b = 1#64 <<< k) :
    stepRtl env (.mul d a b) = stepRtl env (.shlI d a k) := by
  simp [stepRtl, hb, bv64_mul_pow2_eq_shl]

/-! ## 3. LTL Register + Spill-Slot Allocation Soundness -/

/-- LTL instruction operating directly on allocated `Loc`s (physical registers or spill slots). -/
inductive LtlInstr where
  | nop
  | const (dst : Loc) (imm : Word)
  | mov (dst src : Loc)
  | add (dst lhs rhs : Loc)
  | sub (dst lhs rhs : Loc)
  | mul (dst lhs rhs : Loc)
  | neg (dst src : Loc)
  | shlI (dst src : Loc) (shift : Nat)
  deriving DecidableEq, Repr

/-- Map an RTL instruction to LTL by replacing every virtual register with its allocated `Loc`. -/
def mapRtlToLtl (alloc : VReg → Loc) : RtlInstr → LtlInstr
  | .nop => .nop
  | .const d imm => .const (alloc d) imm
  | .mov d s => .mov (alloc d) (alloc s)
  | .add d a b => .add (alloc d) (alloc a) (alloc b)
  | .sub d a b => .sub (alloc d) (alloc a) (alloc b)
  | .mul d a b => .mul (alloc d) (alloc a) (alloc b)
  | .neg d s => .neg (alloc d) (alloc s)
  | .shlI d s k => .shlI (alloc d) (alloc s) k

/-- Operational semantics for an LTL instruction on `MachState` (registers + stack spill slots). -/
def stepLtl (st : MachState) : LtlInstr → MachState
  | .nop => st
  | .const d imm => writeLoc st d imm
  | .mov d s => writeLoc st d (readLoc st s)
  | .add d a b => writeLoc st d (readLoc st a + readLoc st b)
  | .sub d a b => writeLoc st d (readLoc st a - readLoc st b)
  | .mul d a b => writeLoc st d (readLoc st a * readLoc st b)
  | .neg d s => writeLoc st d (-readLoc st s)
  | .shlI d s k => writeLoc st d (readLoc st s <<< k)

private theorem writeLoc_alloc_agree (venv : VEnv) (st : MachState) (alloc : VReg → Loc)
    (live : VReg → Prop) (d : VReg) (val : Word)
    (hd : live d)
    (h_agree : ∀ v, live v → readLoc st (alloc v) = venv v)
    (h_inj : ∀ u v, live u → live v → alloc u = alloc v → u = v) :
    ∀ v, live v → readLoc (writeLoc st (alloc d) val) (alloc v) = upd venv d val v := by
  intro v hv
  by_cases hvd : v = d
  · subst hvd
    simp
  · have hne : alloc v ≠ alloc d := fun heq => hvd (h_inj v d hv hd heq)
    simp [hne, hvd, h_agree v hv]

/-- Register + spill-slot allocation injection soundness: if `alloc : VReg → Loc` is injective
on all live virtual registers (mapping each to a distinct physical register or stack spill slot),
then executing the allocated LTL instruction on `MachState` preserves exact 64-bit value agreement
with RTL on all live virtual registers, while leaving `sp` and `fp` untouched. -/
theorem regalloc_injective_sound (venv : VEnv) (st : MachState) (alloc : VReg → Loc)
    (live : VReg → Prop) (instr : RtlInstr)
    (h_live : ∀ v, rtlVars instr v → live v)
    (h_agree : ∀ v, live v → readLoc st (alloc v) = venv v)
    (h_inj : ∀ u v, live u → live v → alloc u = alloc v → u = v) :
    (∀ v, live v → readLoc (stepLtl st (mapRtlToLtl alloc instr)) (alloc v) = stepRtl venv instr v) ∧
    (stepLtl st (mapRtlToLtl alloc instr)).sp = st.sp ∧
    (stepLtl st (mapRtlToLtl alloc instr)).fp = st.fp := by
  cases instr with
  | nop =>
    exact ⟨fun v hv => h_agree v hv, rfl, rfl⟩
  | const d imm =>
    have hd : live d := h_live d (by simp [rtlVars])
    exact ⟨writeLoc_alloc_agree venv st alloc live d imm hd h_agree h_inj,
      writeLoc_sp st (alloc d) imm, writeLoc_fp st (alloc d) imm⟩
  | mov d s =>
    have hd : live d := h_live d (by simp [rtlVars])
    have hs : live s := h_live s (by simp [rtlVars])
    have hval : readLoc st (alloc s) = venv s := h_agree s hs
    refine ⟨?_, writeLoc_sp _ _ _, writeLoc_fp _ _ _⟩
    simpa [stepLtl, mapRtlToLtl, stepRtl, hval] using
      writeLoc_alloc_agree venv st alloc live d (venv s) hd h_agree h_inj
  | add d a b =>
    have hd : live d := h_live d (by simp [rtlVars])
    have ha : live a := h_live a (by simp [rtlVars])
    have hb : live b := h_live b (by simp [rtlVars])
    have hval : readLoc st (alloc a) + readLoc st (alloc b) = venv a + venv b := by
      rw [h_agree a ha, h_agree b hb]
    refine ⟨?_, writeLoc_sp _ _ _, writeLoc_fp _ _ _⟩
    simpa [stepLtl, mapRtlToLtl, stepRtl, hval] using
      writeLoc_alloc_agree venv st alloc live d (venv a + venv b) hd h_agree h_inj
  | sub d a b =>
    have hd : live d := h_live d (by simp [rtlVars])
    have ha : live a := h_live a (by simp [rtlVars])
    have hb : live b := h_live b (by simp [rtlVars])
    have hval : readLoc st (alloc a) - readLoc st (alloc b) = venv a - venv b := by
      rw [h_agree a ha, h_agree b hb]
    refine ⟨?_, writeLoc_sp _ _ _, writeLoc_fp _ _ _⟩
    simpa [stepLtl, mapRtlToLtl, stepRtl, hval] using
      writeLoc_alloc_agree venv st alloc live d (venv a - venv b) hd h_agree h_inj
  | mul d a b =>
    have hd : live d := h_live d (by simp [rtlVars])
    have ha : live a := h_live a (by simp [rtlVars])
    have hb : live b := h_live b (by simp [rtlVars])
    have hval : readLoc st (alloc a) * readLoc st (alloc b) = venv a * venv b := by
      rw [h_agree a ha, h_agree b hb]
    refine ⟨?_, writeLoc_sp _ _ _, writeLoc_fp _ _ _⟩
    simpa [stepLtl, mapRtlToLtl, stepRtl, hval] using
      writeLoc_alloc_agree venv st alloc live d (venv a * venv b) hd h_agree h_inj
  | neg d s =>
    have hd : live d := h_live d (by simp [rtlVars])
    have hs : live s := h_live s (by simp [rtlVars])
    have hval : -readLoc st (alloc s) = -venv s := by rw [h_agree s hs]
    refine ⟨?_, writeLoc_sp _ _ _, writeLoc_fp _ _ _⟩
    simpa [stepLtl, mapRtlToLtl, stepRtl, hval] using
      writeLoc_alloc_agree venv st alloc live d (-venv s) hd h_agree h_inj
  | shlI d s k =>
    have hd : live d := h_live d (by simp [rtlVars])
    have hs : live s := h_live s (by simp [rtlVars])
    have hval : readLoc st (alloc s) <<< k = venv s <<< k := by rw [h_agree s hs]
    refine ⟨?_, writeLoc_sp _ _ _, writeLoc_fp _ _ _⟩
    simpa [stepLtl, mapRtlToLtl, stepRtl, hval] using
      writeLoc_alloc_agree venv st alloc live d (venv s <<< k) hd h_agree h_inj

/-! ## 4. Concrete Mach Semantics, Spill Lowering & Peephole Soundness -/

/-- Two-address machine IR with explicit stack spill loads/stores and frame-pointer/SP operations. -/
inductive MachInstr where
  | nop
  | movRR (src dst : PReg)
  | movIR (imm : Word) (dst : PReg)
  | loadSpill (slot : Slot) (dst : PReg)
  | storeSpill (src : PReg) (slot : Slot)
  | addRR (src dst : PReg)
  | addIR (imm : Word) (dst : PReg)
  | subRR (src dst : PReg)
  | subIR (imm : Word) (dst : PReg)
  | imulRR (src dst : PReg)
  | imulIR (imm : Word) (dst : PReg)
  | negR (dst : PReg)
  | shlIR (shift : Nat) (dst : PReg)
  | leaRR (src1 src2 dst : PReg)
  | leaRI (src : PReg) (imm : Word) (dst : PReg)
  | pushFp (slot : Slot)
  | setFpSp
  | subSp (bytes : Word)
  | addSp (bytes : Word)
  | popFp (slot : Slot)
  deriving DecidableEq, Repr

/-- Exact 64-bit operational semantics for a single Mach instruction. -/
def stepMach (st : MachState) : MachInstr → MachState
  | .nop => st
  | .movRR src dst => { st with regs := upd st.regs dst (st.regs src) }
  | .movIR imm dst => { st with regs := upd st.regs dst imm }
  | .loadSpill slot dst => { st with regs := upd st.regs dst (st.stack slot) }
  | .storeSpill src slot => { st with stack := upd st.stack slot (st.regs src) }
  | .addRR src dst => { st with regs := upd st.regs dst (st.regs dst + st.regs src) }
  | .addIR imm dst => { st with regs := upd st.regs dst (st.regs dst + imm) }
  | .subRR src dst => { st with regs := upd st.regs dst (st.regs dst - st.regs src) }
  | .subIR imm dst => { st with regs := upd st.regs dst (st.regs dst - imm) }
  | .imulRR src dst => { st with regs := upd st.regs dst (st.regs dst * st.regs src) }
  | .imulIR imm dst => { st with regs := upd st.regs dst (st.regs dst * imm) }
  | .negR dst => { st with regs := upd st.regs dst (-st.regs dst) }
  | .shlIR k dst => { st with regs := upd st.regs dst (st.regs dst <<< k) }
  | .leaRR src1 src2 dst => { st with regs := upd st.regs dst (st.regs src1 + st.regs src2) }
  | .leaRI src imm dst => { st with regs := upd st.regs dst (st.regs src + imm) }
  | .pushFp slot => { st with sp := st.sp - 8#64, stack := upd st.stack slot st.fp }
  | .setFpSp => { st with fp := st.sp }
  | .subSp bytes => { st with sp := st.sp - bytes }
  | .addSp bytes => { st with sp := st.sp + bytes }
  | .popFp slot => { st with fp := st.stack slot, sp := st.sp + 8#64 }

/-- Sequential execution of a Mach instruction list. -/
def evalMach (st : MachState) (prog : List MachInstr) : MachState :=
  prog.foldl stepMach st

@[simp]
theorem evalMach_nil (st : MachState) : evalMach st [] = st := rfl

@[simp]
theorem evalMach_cons (st : MachState) (i : MachInstr) (rest : List MachInstr) :
    evalMach st (i :: rest) = evalMach (stepMach st i) rest := rfl

theorem evalMach_append (st : MachState) (p1 p2 : List MachInstr) :
    evalMach st (p1 ++ p2) = evalMach (evalMach st p1) p2 := by
  simp [evalMach, List.foldl_append]

/-! ### 4.1 Concrete RTL-to-Mach Lowering with Dedicated Scratch Registers & Spill Traffic -/

/-- Load an allocated `Loc` (register or stack spill slot) into scratch register `scr`. -/
def lowerLoad (scr : PReg) : Loc → MachInstr
  | .reg r => .movRR r scr
  | .spill s => .loadSpill s scr

/-- Store scratch register `src` into an allocated `Loc` (register or stack spill slot). -/
def lowerStore (src : PReg) : Loc → MachInstr
  | .reg r => .movRR src r
  | .spill s => .storeSpill src s

/-- Lower any RTL instruction to concrete Mach instructions using dedicated scratch registers
`scr1` and `scr2` (modeling `PREG_RET` / `PREG_SCR2` in `fcore_to_x86_64.fmx`). -/
def lowerRtlInstr (scr1 scr2 : PReg) (alloc : VReg → Loc) : RtlInstr → List MachInstr
  | .nop => []
  | .const d imm =>
    [.movIR imm scr1, lowerStore scr1 (alloc d)]
  | .mov d s =>
    [lowerLoad scr1 (alloc s), lowerStore scr1 (alloc d)]
  | .add d a b =>
    [lowerLoad scr1 (alloc a), lowerLoad scr2 (alloc b), .addRR scr2 scr1,
      lowerStore scr1 (alloc d)]
  | .sub d a b =>
    [lowerLoad scr1 (alloc a), lowerLoad scr2 (alloc b), .subRR scr2 scr1,
      lowerStore scr1 (alloc d)]
  | .mul d a b =>
    [lowerLoad scr1 (alloc a), lowerLoad scr2 (alloc b), .imulRR scr2 scr1,
      lowerStore scr1 (alloc d)]
  | .neg d s =>
    [lowerLoad scr1 (alloc s), .negR scr1, lowerStore scr1 (alloc d)]
  | .shlI d s k =>
    [lowerLoad scr1 (alloc s), .shlIR k scr1, lowerStore scr1 (alloc d)]

private theorem stepMach_lowerLoad_eq (st : MachState) (scr : PReg) (loc : Loc) :
    stepMach st (lowerLoad scr loc) = { st with regs := upd st.regs scr (readLoc st loc) } := by
  cases loc <;> rfl

private theorem stepMach_lowerStore_eq (st : MachState) (src : PReg) (loc : Loc) :
    stepMach st (lowerStore src loc) = writeLoc st loc (st.regs src) := by
  cases loc <;> rfl

private theorem readLoc_upd_reg_of_ne (st : MachState) (scr : PReg) (v : Word) (loc : Loc)
    (h : loc ≠ .reg scr) :
    readLoc { st with regs := upd st.regs scr v } loc = readLoc st loc := by
  cases loc with
  | reg r =>
    have hne : r ≠ scr := fun heq => h (congrArg Loc.reg heq)
    simp [readLoc, hne]
  | spill s =>
    rfl

private theorem lowerStore_preserves_live (venv : VEnv) (st : MachState) (scr : PReg)
    (alloc : VReg → Loc) (live : VReg → Prop) (d : VReg) (val : Word)
    (hd : live d)
    (h_scr_val : st.regs scr = val)
    (h_agree : ∀ v, live v → readLoc st (alloc v) = venv v)
    (h_inj : ∀ u v, live u → live v → alloc u = alloc v → u = v) :
    ∀ v, live v → readLoc (stepMach st (lowerStore scr (alloc d))) (alloc v) = upd venv d val v := by
  rw [stepMach_lowerStore_eq, h_scr_val]
  exact writeLoc_alloc_agree venv st alloc live d val hd h_agree h_inj

/-- Concrete RTL-to-Mach lowering soundness (including stack spill loads & stores):
assuming `scr1 ≠ scr2` are dedicated scratch registers disjoint from all live allocations and
`alloc` is injective on `live`, executing `lowerRtlInstr scr1 scr2 alloc instr` preserves exact
64-bit agreement on every live virtual register (whether in a physical register or spilled to stack)
and leaves `sp` and `fp` unchanged. -/
theorem lower_rtl_to_mach_sound (venv : VEnv) (st : MachState) (scr1 scr2 : PReg)
    (alloc : VReg → Loc) (live : VReg → Prop) (instr : RtlInstr)
    (h_scr_ne : scr1 ≠ scr2)
    (h_scr1_fresh : ∀ v, live v → alloc v ≠ .reg scr1)
    (h_scr2_fresh : ∀ v, live v → alloc v ≠ .reg scr2)
    (h_live : ∀ v, rtlVars instr v → live v)
    (h_agree : ∀ v, live v → readLoc st (alloc v) = venv v)
    (h_inj : ∀ u v, live u → live v → alloc u = alloc v → u = v) :
    (∀ v, live v →
      readLoc (evalMach st (lowerRtlInstr scr1 scr2 alloc instr)) (alloc v) =
        stepRtl venv instr v) ∧
    (evalMach st (lowerRtlInstr scr1 scr2 alloc instr)).sp = st.sp ∧
    (evalMach st (lowerRtlInstr scr1 scr2 alloc instr)).fp = st.fp := by
  cases instr with
  | nop =>
    exact ⟨fun v hv => h_agree v hv, rfl, rfl⟩
  | const d imm =>
    have hd : live d := h_live d (by simp [rtlVars])
    let st1 : MachState := { st with regs := upd st.regs scr1 imm }
    have h_eval : evalMach st (lowerRtlInstr scr1 scr2 alloc (.const d imm)) =
        stepMach st1 (lowerStore scr1 (alloc d)) := rfl
    have h_agree1 : ∀ v, live v → readLoc st1 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st scr1 imm (alloc v) (h_scr1_fresh v hv)]
      exact h_agree v hv
    rw [h_eval]
    refine ⟨lowerStore_preserves_live venv st1 scr1 alloc live d imm hd (by simp [st1]) h_agree1 h_inj,
      ?_, ?_⟩
    · rw [stepMach_lowerStore_eq, writeLoc_sp]
    · rw [stepMach_lowerStore_eq, writeLoc_fp]
  | mov d s =>
    have hd : live d := h_live d (by simp [rtlVars])
    have hs : live s := h_live s (by simp [rtlVars])
    let st1 : MachState := { st with regs := upd st.regs scr1 (readLoc st (alloc s)) }
    have h_eval : evalMach st (lowerRtlInstr scr1 scr2 alloc (.mov d s)) =
        stepMach st1 (lowerStore scr1 (alloc d)) := by
      simp only [lowerRtlInstr, evalMach_cons, evalMach_nil]
      rw [stepMach_lowerLoad_eq]
    have h_agree1 : ∀ v, live v → readLoc st1 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree v hv
    rw [h_eval]
    refine ⟨lowerStore_preserves_live venv st1 scr1 alloc live d (venv s) hd
        (by simp [st1, h_agree s hs]) h_agree1 h_inj, ?_, ?_⟩
    · rw [stepMach_lowerStore_eq, writeLoc_sp]
    · rw [stepMach_lowerStore_eq, writeLoc_fp]
  | add d a b =>
    have hd : live d := h_live d (by simp [rtlVars])
    have ha : live a := h_live a (by simp [rtlVars])
    have hb : live b := h_live b (by simp [rtlVars])
    let st1 : MachState := { st with regs := upd st.regs scr1 (readLoc st (alloc a)) }
    have h_agree1 : ∀ v, live v → readLoc st1 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree v hv
    let st2 : MachState := { st1 with regs := upd st1.regs scr2 (readLoc st1 (alloc b)) }
    have h_agree2 : ∀ v, live v → readLoc st2 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st1 scr2 _ (alloc v) (h_scr2_fresh v hv)]
      exact h_agree1 v hv
    let st3 : MachState := { st2 with regs := upd st2.regs scr1 (st2.regs scr1 + st2.regs scr2) }
    have h_agree3 : ∀ v, live v → readLoc st3 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st2 scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree2 v hv
    have h_eval : evalMach st (lowerRtlInstr scr1 scr2 alloc (.add d a b)) =
        stepMach st3 (lowerStore scr1 (alloc d)) := by
      simp only [lowerRtlInstr, evalMach_cons, evalMach_nil]
      rw [stepMach_lowerLoad_eq, stepMach_lowerLoad_eq]
      rfl
    have h_val : st3.regs scr1 = venv a + venv b := by
      have h1 : st2.regs scr1 = venv a := by simp [st2, st1, h_scr_ne, h_agree a ha]
      have h2 : st2.regs scr2 = venv b := by simp [st2, h_agree1 b hb]
      simp [st3, h1, h2]
    rw [h_eval]
    refine ⟨lowerStore_preserves_live venv st3 scr1 alloc live d (venv a + venv b) hd
        h_val h_agree3 h_inj, ?_, ?_⟩
    · rw [stepMach_lowerStore_eq, writeLoc_sp]
    · rw [stepMach_lowerStore_eq, writeLoc_fp]
  | sub d a b =>
    have hd : live d := h_live d (by simp [rtlVars])
    have ha : live a := h_live a (by simp [rtlVars])
    have hb : live b := h_live b (by simp [rtlVars])
    let st1 : MachState := { st with regs := upd st.regs scr1 (readLoc st (alloc a)) }
    have h_agree1 : ∀ v, live v → readLoc st1 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree v hv
    let st2 : MachState := { st1 with regs := upd st1.regs scr2 (readLoc st1 (alloc b)) }
    have h_agree2 : ∀ v, live v → readLoc st2 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st1 scr2 _ (alloc v) (h_scr2_fresh v hv)]
      exact h_agree1 v hv
    let st3 : MachState := { st2 with regs := upd st2.regs scr1 (st2.regs scr1 - st2.regs scr2) }
    have h_agree3 : ∀ v, live v → readLoc st3 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st2 scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree2 v hv
    have h_eval : evalMach st (lowerRtlInstr scr1 scr2 alloc (.sub d a b)) =
        stepMach st3 (lowerStore scr1 (alloc d)) := by
      simp only [lowerRtlInstr, evalMach_cons, evalMach_nil]
      rw [stepMach_lowerLoad_eq, stepMach_lowerLoad_eq]
      rfl
    have h_val : st3.regs scr1 = venv a - venv b := by
      have h1 : st2.regs scr1 = venv a := by simp [st2, st1, h_scr_ne, h_agree a ha]
      have h2 : st2.regs scr2 = venv b := by simp [st2, h_agree1 b hb]
      simp [st3, h1, h2]
    rw [h_eval]
    refine ⟨lowerStore_preserves_live venv st3 scr1 alloc live d (venv a - venv b) hd
        h_val h_agree3 h_inj, ?_, ?_⟩
    · rw [stepMach_lowerStore_eq, writeLoc_sp]
    · rw [stepMach_lowerStore_eq, writeLoc_fp]
  | mul d a b =>
    have hd : live d := h_live d (by simp [rtlVars])
    have ha : live a := h_live a (by simp [rtlVars])
    have hb : live b := h_live b (by simp [rtlVars])
    let st1 : MachState := { st with regs := upd st.regs scr1 (readLoc st (alloc a)) }
    have h_agree1 : ∀ v, live v → readLoc st1 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree v hv
    let st2 : MachState := { st1 with regs := upd st1.regs scr2 (readLoc st1 (alloc b)) }
    have h_agree2 : ∀ v, live v → readLoc st2 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st1 scr2 _ (alloc v) (h_scr2_fresh v hv)]
      exact h_agree1 v hv
    let st3 : MachState := { st2 with regs := upd st2.regs scr1 (st2.regs scr1 * st2.regs scr2) }
    have h_agree3 : ∀ v, live v → readLoc st3 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st2 scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree2 v hv
    have h_eval : evalMach st (lowerRtlInstr scr1 scr2 alloc (.mul d a b)) =
        stepMach st3 (lowerStore scr1 (alloc d)) := by
      simp only [lowerRtlInstr, evalMach_cons, evalMach_nil]
      rw [stepMach_lowerLoad_eq, stepMach_lowerLoad_eq]
      rfl
    have h_val : st3.regs scr1 = venv a * venv b := by
      have h1 : st2.regs scr1 = venv a := by simp [st2, st1, h_scr_ne, h_agree a ha]
      have h2 : st2.regs scr2 = venv b := by simp [st2, h_agree1 b hb]
      simp [st3, h1, h2]
    rw [h_eval]
    refine ⟨lowerStore_preserves_live venv st3 scr1 alloc live d (venv a * venv b) hd
        h_val h_agree3 h_inj, ?_, ?_⟩
    · rw [stepMach_lowerStore_eq, writeLoc_sp]
    · rw [stepMach_lowerStore_eq, writeLoc_fp]
  | neg d s =>
    have hd : live d := h_live d (by simp [rtlVars])
    have hs : live s := h_live s (by simp [rtlVars])
    let st1 : MachState := { st with regs := upd st.regs scr1 (readLoc st (alloc s)) }
    have h_agree1 : ∀ v, live v → readLoc st1 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree v hv
    let st2 : MachState := { st1 with regs := upd st1.regs scr1 (-st1.regs scr1) }
    have h_agree2 : ∀ v, live v → readLoc st2 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st1 scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree1 v hv
    have h_eval : evalMach st (lowerRtlInstr scr1 scr2 alloc (.neg d s)) =
        stepMach st2 (lowerStore scr1 (alloc d)) := by
      simp only [lowerRtlInstr, evalMach_cons, evalMach_nil]
      rw [stepMach_lowerLoad_eq]
      rfl
    have h_val : st2.regs scr1 = -venv s := by
      simp [st2, st1, h_agree s hs]
    rw [h_eval]
    refine ⟨lowerStore_preserves_live venv st2 scr1 alloc live d (-venv s) hd
        h_val h_agree2 h_inj, ?_, ?_⟩
    · rw [stepMach_lowerStore_eq, writeLoc_sp]
    · rw [stepMach_lowerStore_eq, writeLoc_fp]
  | shlI d s k =>
    have hd : live d := h_live d (by simp [rtlVars])
    have hs : live s := h_live s (by simp [rtlVars])
    let st1 : MachState := { st with regs := upd st.regs scr1 (readLoc st (alloc s)) }
    have h_agree1 : ∀ v, live v → readLoc st1 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree v hv
    let st2 : MachState := { st1 with regs := upd st1.regs scr1 (st1.regs scr1 <<< k) }
    have h_agree2 : ∀ v, live v → readLoc st2 (alloc v) = venv v := fun v hv => by
      rw [readLoc_upd_reg_of_ne st1 scr1 _ (alloc v) (h_scr1_fresh v hv)]
      exact h_agree1 v hv
    have h_eval : evalMach st (lowerRtlInstr scr1 scr2 alloc (.shlI d s k)) =
        stepMach st2 (lowerStore scr1 (alloc d)) := by
      simp only [lowerRtlInstr, evalMach_cons, evalMach_nil]
      rw [stepMach_lowerLoad_eq]
      rfl
    have h_val : st2.regs scr1 = venv s <<< k := by
      simp [st2, st1, h_agree s hs]
    rw [h_eval]
    refine ⟨lowerStore_preserves_live venv st2 scr1 alloc live d (venv s <<< k) hd
        h_val h_agree2 h_inj, ?_, ?_⟩
    · rw [stepMach_lowerStore_eq, writeLoc_sp]
    · rw [stepMach_lowerStore_eq, writeLoc_fp]

/-! ### 4.2 Mach Peephole & N2/N4 Backend Optimization Soundness -/

theorem mach_self_mov_elim_sound (st : MachState) (r : PReg) :
    stepMach st (.movRR r r) = stepMach st .nop := by
  cases st
  simp [stepMach, upd_idem_val]

theorem mach_redundant_pair_elim_sound (st : MachState) (a b : PReg) :
    evalMach st [.movRR a b, .movRR b a] = evalMach st [.movRR a b] := by
  cases st with
  | mk regs stack sp fp =>
    simp only [evalMach_cons, evalMach_nil, stepMach, MachState.mk.injEq, and_true]
    funext x
    by_cases hxa : x = a
    · subst hxa
      by_cases hab : x = b
      · subst hab; simp [upd]
      · simp [upd, hab]
    · simp [upd, hxa]

theorem mach_spill_reload_elim_sound (st : MachState) (r : PReg) (s : Slot) :
    evalMach st [.storeSpill r s, .loadSpill s r] = evalMach st [.storeSpill r s] := by
  cases st with
  | mk regs stack sp fp =>
    simp only [evalMach_cons, evalMach_nil, stepMach, MachState.mk.injEq, and_true]
    simp [upd_idem_val]

theorem lea_rr_fusion_sound (st : MachState) (src1 src2 dst : PReg) (h_ne : src2 ≠ dst) :
    evalMach st [.movRR src1 dst, .addRR src2 dst] =
    evalMach st [.leaRR src1 src2 dst] := by
  cases st with
  | mk regs stack sp fp =>
    simp only [evalMach_cons, evalMach_nil, stepMach, MachState.mk.injEq, and_true]
    funext x
    by_cases hxd : x = dst
    · subst hxd; simp [upd, h_ne]
    · simp [upd, hxd]

theorem lea_ri_fusion_sound (st : MachState) (src dst : PReg) (imm : Word) :
    evalMach st [.movRR src dst, .addIR imm dst] =
    evalMach st [.leaRI src imm dst] := by
  cases st with
  | mk regs stack sp fp =>
    simp only [evalMach_cons, evalMach_nil, stepMach, MachState.mk.injEq, and_true]
    funext x
    by_cases hxd : x = dst
    · subst hxd; simp [upd]
    · simp [upd, hxd]

/-- Exact 64-bit power-of-two shift strength reduction (`* 2`, `* 4`, `* 8`, and general `1 <<< k`). -/
theorem shl_pow2_sound (x : Word) :
    (x * 2#64 = x <<< 1) ∧
    (x * 4#64 = x <<< 2) ∧
    (x * 8#64 = x <<< 3) ∧
    (∀ k : Nat, x * (1#64 <<< k) = x <<< k) := by
  refine ⟨?_, ?_, ?_, fun k => bv64_mul_pow2_eq_shl x k⟩
  · simpa using bv64_mul_pow2_eq_shl x 1
  · simpa using bv64_mul_pow2_eq_shl x 2
  · simpa using bv64_mul_pow2_eq_shl x 3

/-- Bounded fuel-indexed `while` loop semantics. -/
def evalWhile {α : Type} (cond : α → Bool) (body : α → α) : Nat → α → α
  | 0, s => s
  | fuel + 1, s =>
    if cond s then
      evalWhile cond body fuel (body s)
    else
      s

/-- Bounded fuel-indexed `do-while` loop semantics. -/
def evalDoWhile {α : Type} (cond : α → Bool) (body : α → α) : Nat → α → α
  | 0, s => s
  | fuel + 1, s =>
    let s' := body s
    if cond s' then
      evalDoWhile cond body fuel s'
    else
      s'

/-- Loop-inverted `while` semantics (`if cond then do-while`). -/
def evalInvertedWhile {α : Type} (cond : α → Bool) (body : α → α) (fuel : Nat) (s : α) : α :=
  if cond s then
    evalDoWhile cond body fuel s
  else
    s

theorem loop_inversion_sound {α : Type} (cond : α → Bool) (body : α → α)
    (fuel : Nat) (s : α) :
    evalWhile cond body fuel s = evalInvertedWhile cond body fuel s := by
  induction fuel generalizing s with
  | zero =>
    unfold evalWhile evalInvertedWhile evalDoWhile
    cases cond s <;> rfl
  | succ k ih =>
    unfold evalWhile evalInvertedWhile evalDoWhile
    cases cond s with
    | false =>
      simp
    | true =>
      simp
      simpa [evalInvertedWhile] using ih (body s)

/-- Fuel-indexed 64-bit tail-recursive accumulator function. -/
def evalTailRec (done : Word → Bool) (nextN : Word → Word) (nextAcc : Word → Word → Word)
    (ret : Word → Word) : Nat → Word → Word → Word
  | 0, _, acc => ret acc
  | fuel + 1, n, acc =>
    if done n then
      ret acc
    else
      evalTailRec done nextN nextAcc ret fuel (nextN n) (nextAcc n acc)

/-- Equivalent loop-lowered 64-bit tail-call execution. -/
def evalTailLoop (done : Word → Bool) (nextN : Word → Word) (nextAcc : Word → Word → Word)
    (ret : Word → Word) (fuel : Nat) (n acc : Word) : Word :=
  let finalState :=
    evalWhile (fun p : Word × Word => !done p.1)
              (fun p : Word × Word => (nextN p.1, nextAcc p.1 p.2))
              fuel (n, acc)
  ret finalState.2

theorem tail_rec_loop_sound (done : Word → Bool) (nextN : Word → Word)
    (nextAcc : Word → Word → Word) (ret : Word → Word) (fuel : Nat) (n acc : Word) :
    evalTailRec done nextN nextAcc ret fuel n acc =
    evalTailLoop done nextN nextAcc ret fuel n acc := by
  induction fuel generalizing n acc with
  | zero =>
    rfl
  | succ k ih =>
    unfold evalTailRec evalTailLoop evalWhile
    cases done n with
    | true =>
      simp
    | false =>
      simp
      exact ih (nextN n) (nextAcc n acc)

/-! ## 5. Non-Tautological Leaf Frame-Pointer Omission Soundness -/

/-- Destination physical register written by a pure register-writing Mach instruction. -/
def machDestReg : MachInstr → Option PReg
  | .nop => none
  | .movRR _ dst => some dst
  | .movIR _ dst => some dst
  | .loadSpill _ dst => some dst
  | .storeSpill _ _ => none
  | .addRR _ dst => some dst
  | .addIR _ dst => some dst
  | .subRR _ dst => some dst
  | .subIR _ dst => some dst
  | .imulRR _ dst => some dst
  | .imulIR _ dst => some dst
  | .negR dst => some dst
  | .shlIR _ dst => some dst
  | .leaRR _ _ dst => some dst
  | .leaRI _ _ dst => some dst
  | .pushFp _ => none
  | .setFpSp => none
  | .subSp _ => none
  | .addSp _ => none
  | .popFp _ => none

/-- Predicate characterizing a zero-spill, register-only leaf instruction:
touches neither `sp`, `fp`, nor stack memory (no spill loads/stores, no frame ops). -/
def isPureRegLeafInstr : MachInstr → Prop
  | .nop => True
  | .movRR _ _ => True
  | .movIR _ _ => True
  | .addRR _ _ => True
  | .addIR _ _ => True
  | .subRR _ _ => True
  | .subIR _ _ => True
  | .imulRR _ _ => True
  | .imulIR _ _ => True
  | .negR _ => True
  | .shlIR _ _ => True
  | .leaRR _ _ _ => True
  | .leaRI _ _ _ => True
  | .loadSpill _ _ => False
  | .storeSpill _ _ => False
  | .pushFp _ => False
  | .setFpSp => False
  | .subSp _ => False
  | .addSp _ => False
  | .popFp _ => False

/-- A leaf function body is eligible for frame-pointer omission when every instruction is a
zero-spill pure register instruction that never clobbers any callee-saved register. -/
def LeafBodySafe (calleeSaved : PReg → Prop) (body : List MachInstr) : Prop :=
  ∀ instr ∈ body,
    isPureRegLeafInstr instr ∧
    (∀ d, machDestReg instr = some d → ¬calleeSaved d)

/-- Execute a leaf body directly without frame-pointer prologue/epilogue. -/
def runLeafNoFp (st : MachState) (body : List MachInstr) : MachState :=
  evalMach st body

/-- Execute a function body wrapped in a full SysV-style frame-pointer prologue and epilogue:
`push fp; fp := sp; sp -= frameBytes; body; sp += frameBytes; pop fp`. -/
def runWithFpFrame (st : MachState) (frameBytes : Word) (savedFpSlot : Slot)
    (body : List MachInstr) : MachState :=
  evalMach st ([.pushFp savedFpSlot, .setFpSp, .subSp frameBytes] ++
               body ++
               [.addSp frameBytes, .popFp savedFpSlot])

private theorem stepMach_pureLeaf_invariants (st : MachState) (instr : MachInstr)
    (h_pure : isPureRegLeafInstr instr) :
    (stepMach st instr).sp = st.sp ∧
    (stepMach st instr).fp = st.fp ∧
    (stepMach st instr).stack = st.stack := by
  cases instr <;> simp [isPureRegLeafInstr] at h_pure <;> simp [stepMach]

private theorem stepMach_pureLeaf_regs_indep (st1 st2 : MachState) (instr : MachInstr)
    (h_pure : isPureRegLeafInstr instr) (h_regs : st1.regs = st2.regs) :
    (stepMach st1 instr).regs = (stepMach st2 instr).regs := by
  cases instr <;> simp [isPureRegLeafInstr] at h_pure <;> simp [stepMach, h_regs]

private theorem stepMach_preserves_unwritten_reg (st : MachState) (instr : MachInstr) (r : PReg)
    (h : ∀ d, machDestReg instr = some d → r ≠ d) :
    (stepMach st instr).regs r = st.regs r := by
  cases instr with
  | nop => rfl
  | movRR _ d => simp [stepMach, h d rfl]
  | movIR _ d => simp [stepMach, h d rfl]
  | loadSpill _ d => simp [stepMach, h d rfl]
  | storeSpill _ _ => rfl
  | addRR _ d => simp [stepMach, h d rfl]
  | addIR _ d => simp [stepMach, h d rfl]
  | subRR _ d => simp [stepMach, h d rfl]
  | subIR _ d => simp [stepMach, h d rfl]
  | imulRR _ d => simp [stepMach, h d rfl]
  | imulIR _ d => simp [stepMach, h d rfl]
  | negR d => simp [stepMach, h d rfl]
  | shlIR _ d => simp [stepMach, h d rfl]
  | leaRR _ _ d => simp [stepMach, h d rfl]
  | leaRI _ _ d => simp [stepMach, h d rfl]
  | pushFp _ => rfl
  | setFpSp => rfl
  | subSp _ => rfl
  | addSp _ => rfl
  | popFp _ => rfl

private theorem evalMach_pureLeaf_invariants (st : MachState) (body : List MachInstr)
    (calleeSaved : PReg → Prop) (h_safe : LeafBodySafe calleeSaved body) :
    (evalMach st body).sp = st.sp ∧
    (evalMach st body).fp = st.fp ∧
    (evalMach st body).stack = st.stack ∧
    (∀ r, calleeSaved r → (evalMach st body).regs r = st.regs r) := by
  induction body generalizing st with
  | nil =>
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons instr rest ih =>
    have h_head := h_safe instr (by simp)
    have h_rest : LeafBodySafe calleeSaved rest := fun i hi => h_safe i (by simp [hi])
    have h_inv := stepMach_pureLeaf_invariants st instr h_head.1
    have h_ih := ih (stepMach st instr) h_rest
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [evalMach_cons, h_ih.1, h_inv.1]
    · rw [evalMach_cons, h_ih.2.1, h_inv.2.1]
    · rw [evalMach_cons, h_ih.2.2.1, h_inv.2.2]
    · intro r hr
      have h_reg : (stepMach st instr).regs r = st.regs r := by
        apply stepMach_preserves_unwritten_reg
        intro d hd heq
        subst heq
        exact h_head.2 r hd hr
      rw [evalMach_cons, h_ih.2.2.2 r hr, h_reg]

private theorem evalMach_pureLeaf_regs_indep (st1 st2 : MachState) (body : List MachInstr)
    (calleeSaved : PReg → Prop) (h_safe : LeafBodySafe calleeSaved body)
    (h_regs : st1.regs = st2.regs) :
    (evalMach st1 body).regs = (evalMach st2 body).regs := by
  induction body generalizing st1 st2 with
  | nil =>
    exact h_regs
  | cons instr rest ih =>
    have h_head := h_safe instr (by simp)
    have h_rest : LeafBodySafe calleeSaved rest := fun i hi => h_safe i (by simp [hi])
    exact ih (stepMach st1 instr) (stepMach st2 instr) h_rest
      (stepMach_pureLeaf_regs_indep st1 st2 instr h_head.1 h_regs)

/-- Non-tautological leaf frame-pointer omission soundness:
executing a `LeafBodySafe` body through `evalMach` (with real `sp`/`fp`/`stack` state transitions)
preserves `sp`, `fp`, every stack slot, and every callee-saved register. -/
theorem leaf_omit_fp_sound (st : MachState) (body : List MachInstr)
    (calleeSaved : PReg → Prop) (h_safe : LeafBodySafe calleeSaved body) :
    (runLeafNoFp st body).sp = st.sp ∧
    (runLeafNoFp st body).fp = st.fp ∧
    (runLeafNoFp st body).stack = st.stack ∧
    (∀ r, calleeSaved r → (runLeafNoFp st body).regs r = st.regs r) :=
  evalMach_pureLeaf_invariants st body calleeSaved h_safe

/-- Full caller-visible refinement theorem: for any zero-spill, callee-saved-clean leaf body,
omitting the frame-pointer prologue/epilogue (`runLeafNoFp`) yields the exact same register file,
exact same `sp`, exact same `fp`, and exact same non-frame stack slots as executing with the full
`pushFp / setFpSp / subSp / addSp / popFp` frame (`runWithFpFrame`). -/
theorem leaf_omit_fp_refines_framed (st : MachState) (frameBytes : Word)
    (savedFpSlot : Slot) (body : List MachInstr)
    (calleeSaved : PReg → Prop) (h_safe : LeafBodySafe calleeSaved body) :
    (runLeafNoFp st body).regs = (runWithFpFrame st frameBytes savedFpSlot body).regs ∧
    (runLeafNoFp st body).sp = (runWithFpFrame st frameBytes savedFpSlot body).sp ∧
    (runLeafNoFp st body).fp = (runWithFpFrame st frameBytes savedFpSlot body).fp ∧
    (∀ s, s ≠ savedFpSlot →
      (runLeafNoFp st body).stack s = (runWithFpFrame st frameBytes savedFpSlot body).stack s) := by
  let stPro : MachState :=
    evalMach st [.pushFp savedFpSlot, .setFpSp, .subSp frameBytes]
  have hPro_regs : stPro.regs = st.regs := rfl
  have hPro_sp : stPro.sp = st.sp - 8#64 - frameBytes := rfl
  have hPro_stack : stPro.stack = upd st.stack savedFpSlot st.fp := rfl
  have hNoFp := evalMach_pureLeaf_invariants st body calleeSaved h_safe
  have hFramedBody := evalMach_pureLeaf_invariants stPro body calleeSaved h_safe
  have hRegsEq : (evalMach st body).regs = (evalMach stPro body).regs :=
    evalMach_pureLeaf_regs_indep st stPro body calleeSaved h_safe hPro_regs.symm
  have hSpCancel : (st.sp - 8#64 - frameBytes) + frameBytes + 8#64 = st.sp := by
    rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have hFramedUnfold :
      runWithFpFrame st frameBytes savedFpSlot body =
        evalMach (evalMach stPro body) [.addSp frameBytes, .popFp savedFpSlot] := by
    simp only [runWithFpFrame, evalMach_append, stPro]
  rw [hFramedUnfold]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [runLeafNoFp, evalMach_cons, evalMach_nil, stepMach] using hRegsEq
  · simp only [runLeafNoFp, evalMach_cons, evalMach_nil, stepMach]
    rw [hNoFp.1, hFramedBody.1, hPro_sp, hSpCancel]
  · simp only [runLeafNoFp, evalMach_cons, evalMach_nil, stepMach]
    rw [hNoFp.2.1, hFramedBody.2.2.1, hPro_stack, upd_self]
  · intro s hs
    simp only [runLeafNoFp, evalMach_cons, evalMach_nil, stepMach]
    rw [hNoFp.2.2.1, hFramedBody.2.2.1, hPro_stack, upd_ne st.stack savedFpSlot s st.fp hs]

end FermixFormal.BackendTV
