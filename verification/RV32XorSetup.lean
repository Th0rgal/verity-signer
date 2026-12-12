import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.XorSetup

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable Bytes wordAllowed stackExec StackOp)

def entry : UInt32 := 0x6006410a

def image : List UInt8 := [
  0xc1, 0x44, 0x3e, 0x84, 0x32, 0xd8, 0xe3, 0xe2, 0x04, 0x4b, 0xc2, 0x8d,
  0xba, 0x8c, 0x36, 0x89, 0x2e, 0x8b, 0xaa, 0x8a, 0x01, 0x45, 0x81, 0x45,
  0x97, 0xe0, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x32, 0x37, 0x05, 0x00, 0x61,
  0x93, 0x04, 0x05, 0x00, 0xe3, 0x11, 0x94, 0x4a, 0xee, 0xd2]

def ready (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 9 then Wipe.base else if r = 10 then Wipe.base else if r = 11 then 0
  else if r = 1 then 0x6006412a else if r = 21 then regs 10 else if r = 22 then regs 11
  else if r = 18 then regs 13 else if r = 25 then regs 14 else if r = 27 then regs 16
  else if r = 8 then regs 15 else regs r

def saved (regs : Reg → UInt32) (data : Bytes) : Bytes :=
  RV32Word.store (RV32Word.store data (regs 2 + 48) (regs 12)) (regs 2 + 100) (regs 16)

local macro "regInsn " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| rw [RV32Memory.reg_next $inst (by
    change fetchInst _ $pc = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)])

local macro "saveInsn " pc:num reg:num offset:num " using " bytes:ident access:ident : tactic =>
  `(tactic| rw [RV32Memory.stack_next ⟨true, $reg, $offset⟩
    (by change fetchInst _ $pc = _; simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change RV32Memory.storeAt _ $pc = _; simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change RV32Memory.stackAt _ $pc = _; simp only [RV32Memory.stackAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by exact $access)])

set_option maxRecDepth 8192 in
theorem run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (active : regs 16 ≤ 16) (base : regs 15 = Wipe.base)
    (slot48 : wordAllowed allowed (regs 2 + 48) = true)
    (slot100 : wordAllowed allowed (regs 2 + 100) = true) :
    RV32Memory.run fetch allowed 21 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60064138, ready regs⟩, saved regs data⟩ := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  have code : BoxCall.Code fetch 0x6006411e 0xffffe000 0x322 := by
    unfold BoxCall.Code
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    decide +kernel
  regInsn 0x6006410a (.li 9 16) using loaded
  regInsn 0x6006410c (.compact .add 8 0 15) using loaded
  saveInsn 0x6006410e 12 48 using loaded slot48
  regInsn 0x60064110 (.branch true 9 16 0xca4) using loaded
  simp [execute, State.read, State.write, Op.eval, stackExec, StackOp.address, UInt32.not_lt.mpr active]
  regInsn 0x60064114 (.compact .add 27 0 16) using loaded
  regInsn 0x60064116 (.compact .add 25 0 14) using loaded
  regInsn 0x60064118 (.compact .add 18 0 13) using loaded
  regInsn 0x6006411a (.compact .add 22 0 11) using loaded
  regInsn 0x6006411c (.compact .add 21 0 10) using loaded
  simp [execute, State.read, State.write, Op.eval, entry]
  rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call runtime code _) allowed _) 4]
  regInsn 0x6006412a (.immediate 10 0 0x61000000) using loaded
  regInsn 0x6006412e (.immediate 9 10 0) using loaded
  regInsn 0x60064132 (.equality false false 8 9 0xca2) using loaded
  simp [execute, State.read, State.write, Wipe.called, base, Wipe.base]
  saveInsn 0x60064136 27 100 using loaded slot100
  simp [RV32Memory.run, stackExec, StackOp.address, State.read, saved]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  simp [ready, Wipe.base, base, zero]
  split <;> simp_all

end LeanKey.Machine.XorSetup

#print axioms LeanKey.Machine.XorSetup.run
