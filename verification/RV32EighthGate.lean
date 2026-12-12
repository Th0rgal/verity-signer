import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.EighthGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  Loaded fetch 0x6006444a [0x56, 0x5a, 0x46, 0x55, 0x2a, 0x9a, 0x66, 0x55, 0x63, 0x70, 0xaa, 0x04]

instance (fetch : Fetch) : Decidable (Code fetch) := by
  simp only [Code, Loaded]
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 116) = true ∧
  wordAllowed allowed (sp + 112) = true ∧
  wordAllowed allowed (sp + 120) = true

def registers (regs : Frame.Regs) (data : RV32Memory.Bytes) : Frame.Regs := fun reg =>
  if reg = 10 then RV32Word.load data (regs 2 + 120)
  else if reg = 20 then RV32Word.load data (regs 2 + 116) + RV32Word.load data (regs 2 + 112)
  else regs reg

local macro "stackInsn " pc:num op:term " using " bytes:ident access:ident : tactic =>
  `(tactic| rw [stack_next $op
    (by change fetchInst _ $pc = _; simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change storeAt _ $pc = _; simp only [storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change stackAt _ $pc = _; simp only [stackAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by exact $access)])

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x6006444a, regs⟩, data⟩ = some
      ⟨⟨if RV32Word.load data (regs 2 + 116) + RV32Word.load data (regs 2 + 112) < RV32Word.load data (regs 2 + 120)
        then 0x60064456 else 0x60064492, registers regs data⟩, data⟩ := by
  obtain ⟨slot116, slot112, slot120⟩ := access
  simp only [Code, Loaded, UInt32.reduceAdd] at code
  stackInsn 0x6006444a ⟨false, 20, 116⟩ using code slot116
  stackInsn 0x6006444c ⟨false, 10, 112⟩ using code slot112
  rw [reg_next (.compact .add 20 20 10) (by
    change fetchInst _ 0x6006444e = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  stackInsn 0x60064450 ⟨false, 10, 120⟩ using code slot120
  rw [reg_next (.branch false 20 10 0x40) (by
    change fetchInst _ 0x60064452 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  by_cases inside : RV32Word.load data (regs 2 + 116) + RV32Word.load data (regs 2 + 112) < RV32Word.load data (regs 2 + 120) <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
      inside] <;> funext reg <;>
    by_cases zero : reg = 0 <;> by_cases dest : reg = 10 <;> by_cases acc : reg = 20 <;>
      simp_all [registers]

end LeanKey.Machine.EighthGate

#print axioms LeanKey.Machine.EighthGate.run
