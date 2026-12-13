import verification.RV32Wipe
import LeanKey.Fast.Sponge

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeSetup

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Spill (fetch : Fetch) (pc : UInt32) (src : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = some ⟨true, src, off⟩

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600657ea = some (.compact .add 20 0 10) ∧
  fetchInst fetch 0x600657ec = some (.equality false true 24 0 0x168) ∧
  fetchInst fetch 0x600657f0 = some (.compact .add 12 0 24) ∧
  fetchInst fetch 0x600657f2 = some (.li 24 0) ∧
  fetchInst fetch 0x600657f4 = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch 0x600657f8 = some (.immediate 13 10 0) ∧
  fetchInst fetch 0x600657fc = some (.alu .add 25 13 18) ∧
  fetchInst fetch 0x60065800 = some (.li 10 0xffff0000) ∧
  fetchInst fetch 0x60065802 = some (.compact .add 10 10 18) ∧
  fetchInst fetch 0x60065804 = some (.srli 11 18 16) ∧
  fetchInst fetch 0x60065808 = some (.compact .add 18 0 13) ∧
  fetchInst fetch 0x6006580a = some (.alu .sltu 11 0 11) ∧
  fetchInst fetch 0x6006580e = some (.addi 11 0xffffffff) ∧
  fetchInst fetch 0x60065810 = some (.compact .and 10 10 11) ∧
  Spill fetch 0x60065812 10 20 ∧
  Spill fetch 0x60065814 12 12 ∧
  fetchInst fetch 0x60065816 = some (.alu .sub 10 0 12) ∧
  Spill fetch 0x6006581a 10 16 ∧
  fetchInst fetch 0x6006581c = some (.li 9 1) ∧
  fetchInst fetch 0x6006581e = some (.jump 0x20)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code Spill; infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 20) = true ∧ wordAllowed allowed (sp + 12) = true ∧
  wordAllowed allowed (sp + 16) = true

def saved (data : RV32Memory.Bytes) (sp : UInt32) (dst : Region) : RV32Memory.Bytes :=
  let data := RV32Word.store data (sp + 20) (0xffff0000 + dst.off)
  let data := RV32Word.store data (sp + 12) dst.len
  RV32Word.store data (sp + 16) (0 - dst.len)

def registers (live : Reg → UInt32) (dst : Region) (r : Reg) : UInt32 :=
  if r = 9 then 1 else if r = 10 then 0 - dst.len else if r = 11 then 0xffffffff
  else if r = 18 ∨ r = 13 ∨ r = 20 then Wipe.base
  else if r = 25 then Wipe.base + dst.off else if r = 24 then 0 else if r = 12 then dst.len
  else live r

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : RV32Memory.Bytes) (dst : Region) (positive : 0 < dst.len)
    (offset : live 18 = dst.off) (size : live 24 = dst.len)
    (base : live 10 = Wipe.base) (access : Access allowed (live 2)) :
    RV32Memory.run fetch allowed 20 ⟨⟨0x600657ea, live⟩, data⟩ =
      some ⟨⟨0x6006583e, registers live dst⟩, saved data (live 2) dst⟩ := by
  have nz : dst.len ≠ 0 := (UInt32.ne_of_lt positive).symm
  have shiftZero : dst.off >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change dst.off.toNat / 65536 = 0
    have fits : dst.off.toNat + dst.len.toNat ≤ 65536 := dst.fits
    change 0 < dst.len.toNat at positive
    omega
  have maskOn (v : UInt32) : v &&& 0xffffffff = v := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    change (_ && (BitVec.allOnes 32).getLsbD bit) = _
    iterate 32
      cases bit
      · exact Bool.and_true _
      rename_i bit
    omega
  obtain ⟨moveBase, branch, length, clear, lui, copyBase, pointer, high, addOffset, shift,
    setBase, nonzero, mask, masked, spill20, spill12, negate, spill16, one, jump⟩ := code
  rw [reg_next _ moveBase, reg_next _ branch]
  simp [execute, State.read, State.write, Op.eval, size, base, nz]
  rw [reg_next _ length, reg_next _ clear, reg_next _ lui, reg_next _ copyBase, reg_next _ pointer]
  simp [execute, State.read, State.write, Op.eval, size, offset]
  rw [reg_next _ high, reg_next _ addOffset, reg_next _ shift, reg_next _ setBase]
  simp [execute, State.read, State.write, Op.eval, offset, show UInt32.ofNat (16 : Fin 32).val = 16 from rfl, shiftZero]
  rw [reg_next _ nonzero, reg_next _ mask, reg_next _ masked]
  simp [execute, State.read, State.write, Op.eval, maskOn]
  rw [stack_next _ spill20.1 spill20.2.1 spill20.2.2 (by exact access.1),
    stack_next _ spill12.1 spill12.2.1 spill12.2.2 (by exact access.2.1), reg_next _ negate,
    stack_next _ spill16.1 spill16.2.1 spill16.2.2 (by exact access.2.2), reg_next _ one, reg_next _ jump]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write, saved]
  funext r
  by_cases r0 : r = 0
  · subst r; rfl
  by_cases r9 : r = 9
  · subst r; rfl
  by_cases r10 : r = 10
  · subst r; rfl
  by_cases r11 : r = 11
  · subst r; rfl
  by_cases r12 : r = 12
  · subst r; rfl
  by_cases r13 : r = 13
  · subst r; rfl
  by_cases r18 : r = 18
  · subst r; rfl
  by_cases r20 : r = 20
  · subst r; rfl
  by_cases r24 : r = 24
  · subst r; rfl
  by_cases r25 : r = 25
  · subst r; rfl
  simp [registers, *]

end LeanKey.Machine.SqueezeSetup

#print axioms LeanKey.Machine.SqueezeSetup.Code
#print axioms LeanKey.Machine.SqueezeSetup.run
