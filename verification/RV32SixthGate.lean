import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.SixthGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  Loaded fetch 0x600642ba [0xd6, 0x5c, 0xb6, 0x59, 0xe6, 0x99, 0x56, 0xca, 0x63, 0xe0, 0x69, 0x13]

instance (fetch : Fetch) : Decidable (Code fetch) := by
  simp only [Code, Loaded]
  infer_instance

def Access (allowed : Writable) (top : UInt32) : Prop :=
  wordAllowed allowed (top + 116) = true ∧ wordAllowed allowed (top + 108) = true ∧
    wordAllowed allowed (top + 20) = true

def registers (regs : Frame.Regs) (data : RV32Memory.Bytes) : Frame.Regs := fun reg =>
  let x25 := RV32Word.load data (regs 2 + 116)
  if reg = 19 then RV32Word.load data (regs 2 + 108) + x25
  else if reg = 25 then x25 else regs reg

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  RV32Word.store data (regs 2 + 20) (regs 21)

local macro "stackInsn " pc:num op:term " using " bytes:ident access:ident : tactic =>
  `(tactic| rw [stack_next $op
    (by change fetchInst _ $pc = _; simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change storeAt _ $pc = _; simp only [storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change stackAt _ $pc = _; simp only [stackAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by exact $access)])

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x600642ba, regs⟩, data⟩ = some
      ⟨⟨if RV32Word.load data (regs 2 + 108) + RV32Word.load data (regs 2 + 116) < regs 22
        then 0x600643e2 else 0x600642c6, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨slot116, slot108, slot20⟩ := access
  simp only [Code, Loaded, UInt32.reduceAdd] at code
  stackInsn 0x600642ba ⟨false, 25, 116⟩ using code slot116
  stackInsn 0x600642bc ⟨false, 19, 108⟩ using code slot108
  rw [reg_next (.compact .add 19 19 25) (by
    change fetchInst _ 0x600642be = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  stackInsn 0x600642c0 ⟨true, 21, 20⟩ using code slot20
  rw [reg_next (.branch true 19 22 0x120) (by
    change fetchInst _ 0x600642c2 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  by_cases inside : RV32Word.load data (regs 2 + 108) + RV32Word.load data (regs 2 + 116) < regs 22 <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
      saved, inside] <;> funext reg <;>
    by_cases zero : reg = 0 <;> by_cases sum : reg = 19 <;> simp [registers, zero, sum]

end LeanKey.Machine.SixthGate

#print axioms LeanKey.Machine.SixthGate.run
