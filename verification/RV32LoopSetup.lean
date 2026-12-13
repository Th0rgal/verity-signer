import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.LoopSetup

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064772 = some (.immediate 11 20 0xfffffff0) ∧
  fetchInst fetch 0x60064776 = none ∧ storeAt fetch 0x60064776 = none ∧
  stackAt fetch 0x60064776 = some ⟨false, 22, 120⟩ ∧
  fetchInst fetch 0x60064778 = some (.alu .sub 27 25 22) ∧
  fetchInst fetch 0x6006477c = some (.compact .add 21 21 25) ∧
  fetchInst fetch 0x6006477e = some (.immediate 26 10 0) ∧
  fetchInst fetch 0x60064782 = some (.alu .add 18 26 21) ∧
  fetchInst fetch 0x60064786 = none ∧ storeAt fetch 0x60064786 = none ∧
  stackAt fetch 0x60064786 = some ⟨true, 26, 44⟩ ∧
  fetchInst fetch 0x60064788 = some (.immediate 9 26 15) ∧
  fetchInst fetch 0x6006478c = some (.immediate 20 0 120) ∧
  fetchInst fetch 0x60064790 = some (.jump 0x1b2)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 120) = true ∧ wordAllowed allowed (sp + 44) = true

def registers (regs : Frame.Regs) (data : RV32Memory.Bytes) (r : Reg) : UInt32 :=
  let word := RV32Word.load data (regs 2 + 120)
  let sum := regs 21 + regs 25
  if r = 20 then 120 else if r = 9 then regs 10 + 15 else
  if r = 18 then regs 10 + sum else if r = 26 then regs 10 else
  if r = 21 then sum else if r = 27 then regs 25 - word else
  if r = 22 then word else if r = 11 then regs 20 + 0xfffffff0 else regs r

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  RV32Word.store data (regs 2 + 44) (regs 10)

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 10 ⟨⟨0x60064772, regs⟩, data⟩ =
      some ⟨⟨0x60064942, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨offset, nr, ns, load, sub, add, move, addr, nr', ns', store, last, limit, jump⟩ := code
  obtain ⟨read, write⟩ := access
  rw [reg_next _ offset, stack_next ⟨false, 22, 120⟩ nr ns load (by exact read),
    reg_next _ sub, reg_next _ add, reg_next _ move, reg_next _ addr,
    stack_next ⟨true, 26, 44⟩ nr' ns' store (by exact write),
    reg_next _ last, reg_next _ limit, reg_next _ jump]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write, saved]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  simp [registers, zero]

end LeanKey.Machine.LoopSetup

#print axioms LeanKey.Machine.LoopSetup.run
