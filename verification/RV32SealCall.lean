import verification.RV32FinishReturn

set_option autoImplicit false

namespace LeanKey.Machine.SealCall

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable stackExec StackOp)
open FinishFrame (Regs)

def entry : UInt32 := 0x6007403c
def target : UInt32 := 0x60065fbc

def image : List UInt8 := [
  0x37, 0x05, 0x00, 0x61, 0x13, 0x05, 0x05, 0x00,
  0xf2, 0x40, 0x62, 0x44, 0xd2, 0x44, 0x42, 0x49, 0xb2, 0x49, 0x05, 0x61,
  0x17, 0x23, 0xff, 0xff, 0x67, 0x00, 0xc3, 0xf6]

def finalRegs (regs last : Regs) : Regs := fun reg =>
  if reg = 6 then 0x60066050 else if reg = 10 then Wipe.base else FinishFrame.restored regs last reg

local macro "stackInsn " op:term " with " bytes:ident " via " access:ident : tactic =>
  `(tactic| (rw [RV32Memory.stack_next $op]
             case notReg =>
               try simp [stackExec, execute, State.write]
               simp only [fetchInst, halfword, UInt32.reduceAdd,
                 UInt32.add_assoc, ($bytes)]; rfl
             case notByte =>
               try simp [stackExec, execute, State.write]
               simp only [RV32Memory.storeAt, halfword,
                 UInt32.reduceAdd, UInt32.add_assoc, ($bytes)]; rfl
             case decoded =>
               try simp [stackExec, execute, State.write]
               simp only [RV32Memory.stackAt, halfword,
                 UInt32.reduceAdd, UInt32.add_assoc, ($bytes)]; rfl
             case permitted =>
               simpa [stackExec, StackOp.address, execute, State.read, State.write, FinishFrame.sp, *] using $access))

set_option maxRecDepth 4096

local macro "regInsn " pc:num inst:term " with " bytes:ident : tactic =>
  `(tactic| (rw [RV32Memory.reg_next $inst (by
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

theorem call {fetch : Fetch} (loaded : Loaded fetch entry image)
    (regs last : Regs) (data : RV32Memory.Bytes) (allowed : Writable)
    (access : FinishFrame.Accessible allowed regs) (slots : FinishFrame.Intact regs data)
    (same : last 2 = FinishFrame.sp regs) :
    RV32Memory.run fetch allowed 10 ⟨⟨entry, last⟩, data⟩ =
      some ⟨⟨target, finalRegs regs last⟩, data⟩ := by
  obtain ⟨ra, save0, save1, save2, save3⟩ := access
  obtain ⟨link, old0, old1, old2, old3⟩ := slots
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  unfold entry
  regInsn 0x6007403c (.immediate 10 0 0x61000000) with loaded
  regInsn 0x60074040 (.immediate 10 10 0) with loaded
  stackInsn ⟨false, 1, 28⟩ with loaded via ra
  stackInsn ⟨false, 8, 24⟩ with loaded via save0
  stackInsn ⟨false, 9, 20⟩ with loaded via save1
  stackInsn ⟨false, 18, 16⟩ with loaded via save2
  stackInsn ⟨false, 19, 12⟩ with loaded via save3
  regInsn 0x6007404e (.addi 2 32) with loaded
  regInsn 0x60074050 (.auipc 6 0xffff2000) with loaded
  regInsn 0x60074054 (.jalr 0 6 0xffffff6c) with loaded
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write,
    same, link, old0, old1, old2, old3, target]
  funext reg
  by_cases scratch : reg = 6
  · simp [scratch, finalRegs]
  by_cases arg : reg = 10
  · simp [arg, finalRegs, Wipe.base]
  by_cases stack : reg = 2
  · simp [stack, finalRegs, FinishFrame.restored, FinishFrame.sp, UInt32.add_assoc]
  by_cases ret : reg = 1
  · simp [ret, finalRegs, FinishFrame.restored]
  by_cases s0 : reg = 8
  · simp [s0, finalRegs, FinishFrame.restored]
  by_cases s1 : reg = 9
  · simp [s1, finalRegs, FinishFrame.restored]
  by_cases s2 : reg = 18
  · simp [s2, finalRegs, FinishFrame.restored]
  by_cases s3 : reg = 19 <;>
    simp [finalRegs, FinishFrame.restored, scratch, arg, stack, ret, s0, s1, s2, s3]

theorem abi (regs last : Regs)
    (kept : ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 20 ≤ reg ∧ reg ≤ 27 → last reg = regs reg) :
    finalRegs regs last 1 = regs 1 ∧ finalRegs regs last 8 = regs 8 ∧
      finalRegs regs last 9 = regs 9 ∧ Preserved regs (finalRegs regs last) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro reg member
  have scratch : reg ≠ 6 := fun h => by subst reg; revert member; decide
  have arg : reg ≠ 10 := fun h => by subst reg; revert member; decide
  simpa only [finalRegs, ite_eq_right scratch, ite_eq_right arg] using
    FinishFrame.restored_preserved regs last kept reg member

end LeanKey.Machine.SealCall

#print axioms LeanKey.Machine.SealCall.call
#print axioms LeanKey.Machine.SealCall.abi
