import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.WriteShifts

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600646cc = some (.srli 18 22 8) ∧
  fetchInst fetch 0x600646d0 = some (.srli 19 8 8) ∧
  fetchInst fetch 0x600646e6 = some (.srli 19 22 16) ∧
  fetchInst fetch 0x600646ea = some (.srli 20 8 16) ∧
  fetchInst fetch 0x60064700 = some (.srli 20 22 24) ∧
  fetchInst fetch 0x60064704 = some (.cshift false 8 24)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def firstRegs (regs : Reg → UInt32) (reg : Reg) : UInt32 :=
  if reg = 19 then regs 8 >>> 8
  else if reg = 18 then regs 22 >>> 8
  else regs reg

theorem first {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 2 ⟨⟨0x600646cc, regs⟩, data⟩ =
      some ⟨⟨0x600646d4, firstRegs regs⟩, data⟩ := by
  obtain ⟨hi, lo, _, _, _, _⟩ := code
  rw [reg_next (.srli 18 22 8) hi, reg_next (.srli 19 8 8) lo]
  simp [RV32Memory.run, execute, State.read, State.write]
  funext reg
  by_cases dst : reg = 19 <;> by_cases prior : reg = 18 <;>
    simp_all [firstRegs] <;> rfl

def secondRegs (regs : Reg → UInt32) (reg : Reg) : UInt32 :=
  if reg = 20 then regs 8 >>> 16
  else if reg = 19 then regs 22 >>> 16
  else regs reg

theorem second {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 2 ⟨⟨0x600646e6, regs⟩, data⟩ =
      some ⟨⟨0x600646ee, secondRegs regs⟩, data⟩ := by
  obtain ⟨_, _, hi, lo, _, _⟩ := code
  rw [reg_next (.srli 19 22 16) hi, reg_next (.srli 20 8 16) lo]
  simp [RV32Memory.run, execute, State.read, State.write]
  funext reg
  by_cases dst : reg = 20 <;> by_cases prior : reg = 19 <;>
    simp_all [secondRegs] <;> rfl

def thirdRegs (regs : Reg → UInt32) (reg : Reg) : UInt32 :=
  if reg = 8 then regs 8 >>> 24
  else if reg = 20 then regs 22 >>> 24
  else regs reg

theorem third {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 2 ⟨⟨0x60064700, regs⟩, data⟩ =
      some ⟨⟨0x60064706, thirdRegs regs⟩, data⟩ := by
  obtain ⟨_, _, _, _, hi, lo⟩ := code
  rw [reg_next (.srli 20 22 24) hi, reg_next (.cshift false 8 24) lo]
  simp [RV32Memory.run, execute, State.read, State.write]
  funext reg
  by_cases dst : reg = 8 <;> by_cases prior : reg = 20 <;>
    simp_all [thirdRegs] <;> rfl

end LeanKey.Machine.WriteShifts

#print axioms LeanKey.Machine.WriteShifts.first
#print axioms LeanKey.Machine.WriteShifts.second
#print axioms LeanKey.Machine.WriteShifts.third
