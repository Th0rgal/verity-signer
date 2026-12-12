import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.SeventhGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  Loaded fetch 0x6006440c [0x26, 0x5c, 0x66, 0x9c, 0x66, 0x55, 0x52, 0xc2, 0x63, 0x7a, 0xac, 0x02]

instance (fetch : Fetch) : Decidable (Code fetch) := by
  simp only [Code, Loaded]
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 104) = true ∧
  wordAllowed allowed (sp + 120) = true ∧
  wordAllowed allowed (sp + 4) = true

def registers (regs : Frame.Regs) (data : RV32Memory.Bytes) : Frame.Regs := fun reg =>
  if reg = 10 then RV32Word.load data (regs 2 + 120)
  else if reg = 24 then RV32Word.load data (regs 2 + 104) + regs 25
  else regs reg

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  RV32Word.store data (regs 2 + 4) (regs 20)

local macro "stackInsn " pc:num op:term " using " bytes:ident access:ident : tactic =>
  `(tactic| rw [stack_next $op
    (by change fetchInst _ $pc = _; simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change storeAt _ $pc = _; simp only [storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change stackAt _ $pc = _; simp only [stackAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by exact $access)])

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x6006440c, regs⟩, data⟩ = some
      ⟨⟨if RV32Word.load data (regs 2 + 104) + regs 25 < RV32Word.load data (regs 2 + 120)
        then 0x60064418 else 0x60064448, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨slot104, slot120, slot4⟩ := access
  simp only [Code, Loaded, UInt32.reduceAdd] at code
  stackInsn 0x6006440c ⟨false, 24, 104⟩ using code slot104
  rw [reg_next (.compact .add 24 24 25) (by
    change fetchInst _ 0x6006440e = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  stackInsn 0x60064410 ⟨false, 10, 120⟩ using code slot120
  stackInsn 0x60064412 ⟨true, 20, 4⟩ using code slot4
  rw [reg_next (.branch false 24 10 0x34) (by
    change fetchInst _ 0x60064414 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  by_cases inside : RV32Word.load data (regs 2 + 104) + regs 25 < RV32Word.load data (regs 2 + 120) <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
      saved, inside] <;> funext reg <;>
    by_cases zero : reg = 0 <;> by_cases dest : reg = 10 <;> by_cases acc : reg = 24 <;>
      simp_all [registers]

end LeanKey.Machine.SeventhGate

#print axioms LeanKey.Machine.SeventhGate.run
