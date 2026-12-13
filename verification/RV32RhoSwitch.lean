import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.RhoSwitch

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600635d6 = some (.immediate 10 18 0xffffffff) ∧
  fetchInst fetch 0x600635da = some (.li 11 21) ∧
  fetchInst fetch 0x600635dc = some (.branch true 11 10 0x72) ∧
  fetchInst fetch 0x600635e0 = some (.cshift true 10 2) ∧
  fetchInst fetch 0x600635e2 = none ∧ storeAt fetch 0x600635e2 = none ∧
  stackAt fetch 0x600635e2 = some ⟨false, 11, 20⟩ ∧
  fetchInst fetch 0x600635e4 = some (.compact .add 10 10 11) ∧
  fetchInst fetch 0x600635e6 = none ∧ storeAt fetch 0x600635e6 = none ∧
  stackAt fetch 0x600635e6 = none ∧ loadAt fetch 0x600635e6 = none ∧
  wordAt fetch 0x600635e6 = none ∧ compactAt fetch 0x600635e6 = some ⟨10, 10, 0⟩ ∧
  fetchInst fetch 0x600635e8 = some (.li 27 1) ∧ fetchInst fetch 0x600635ea = some (.jr 10)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def temps (regs : Reg → UInt32) (first second : UInt32) (reg : Reg) :=
  if reg = 11 then second else if reg = 10 then first else regs reg

def address (index : UInt32) := (index <<< 2) + 0x60074354

theorem branch {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (index : UInt32)
    (lane : regs 18 + 0xffffffff = index) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x600635d6, regs⟩, data⟩ =
      some ⟨⟨if 21 < index then 0x6006364e else 0x600635e0, temps regs index 21⟩, data⟩ := by
  obtain ⟨sub, limit, test, _⟩ := code
  rw [reg_next _ sub, reg_next _ limit, reg_next _ test]
  simp [RV32Memory.run, execute, State.read, State.write, lane]
  constructor
  · split <;> rfl
  funext reg
  by_cases zero : reg = 0 <;> simp [temps, zero]

theorem lookup {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (index : UInt32)
    (access : wordAllowed allowed (regs 2 + 20) = true)
    (base : RV32Word.load data (regs 2 + 20) = 0x60074354) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x600635e0, temps regs index 21⟩, data⟩ =
      some ⟨⟨0x600635e6, temps regs (address index) 0x60074354⟩, data⟩ := by
  obtain ⟨_, _, _, shift, nr, ns, load, add, _⟩ := code
  rw [reg_next _ shift, stack_next _ nr ns load (by
    simpa [StackOp.address, execute, State.read, State.write, temps] using access), reg_next _ add]
  simp [RV32Memory.run, execute, stackExec, StackOp.address, State.read, State.write, temps,
    base, Op.eval, address]
  funext reg
  by_cases zero : reg = 0 <;> by_cases ten : reg = 10 <;> by_cases eleven : reg = 11 <;>
    simp_all [temps]

def jumped (regs : Reg → UInt32) (target : UInt32) (reg : Reg) :=
  if reg = 27 then 1 else temps regs target 0x60074354 reg

theorem jump {fetch rom : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (index target : UInt32)
    (read : readOnlyWord rom allowed (address index) = some target)
    (aligned : target &&& 0xfffffffe = target) :
    mappedRun fetch rom allowed 3 ⟨⟨0x600635e6, temps regs (address index) 0x60074354⟩, data⟩ =
      some ⟨⟨target, jumped regs target⟩, data⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, nr, ns, nt, nl, nw, compact, one, jr⟩ := code
  rw [compact_next _ target (by simp [RV32Memory.step, RV32Leaf.step, nr, ns, nt, nl, nw])
    compact (by simpa [Load.address, State.read, temps] using read)]
  apply lift_mapped
  rw [reg_next _ one, reg_next _ jr]
  simp [RV32Memory.run, execute, State.read, State.write, aligned]
  funext reg
  by_cases zero : reg = 0 <;> by_cases ten : reg = 10 <;> by_cases eleven : reg = 11 <;>
    simp_all [jumped, temps]

end LeanKey.Machine.RhoSwitch

#print axioms LeanKey.Machine.RhoSwitch.branch
#print axioms LeanKey.Machine.RhoSwitch.lookup
#print axioms LeanKey.Machine.RhoSwitch.jump
