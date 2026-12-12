import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LaneLoad

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Save (fetch : Fetch) (pc : UInt32) (src : Reg) (slot : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧
  stackAt fetch pc = some ⟨true, src, slot⟩

def Code (fetch : Fetch) (pc : UInt32) (src : Reg) (pointer value : UInt32) : Prop :=
  Save fetch pc src pointer ∧ fetchInst fetch (pc + 2) = none ∧
  storeAt fetch (pc + 2) = none ∧ stackAt fetch (pc + 2) = none ∧
  loadAt fetch (pc + 2) = some ⟨src, 10, 0⟩ ∧ Save fetch (pc + 2 + 4) 10 value

instance (fetch : Fetch) (pc : UInt32) (src : Reg) (pointer value : UInt32) :
    Decidable (Code fetch pc src pointer value) := by
  unfold Code Save; infer_instance

def result (regs : Reg → UInt32) (byte : UInt8) (reg : Reg) : UInt32 :=
  if reg = 10 then byte.toUInt32 else regs reg

def saved (data : Bytes) (sp pointer value addr : UInt32) : Bytes :=
  RV32Word.store (RV32Word.store data (sp + pointer) addr) (sp + value) (data addr).toUInt32

def Layout (fetch : Fetch) : Prop :=
  Code fetch 0x6006413e 10 96 60 ∧ Code fetch 0x6006415e 10 92 56 ∧
  Code fetch 0x6006417a 10 88 44 ∧ Code fetch 0x60064196 10 84 40 ∧
  Code fetch 0x600641b2 10 80 36 ∧ Code fetch 0x600641d0 10 72 32 ∧
  Code fetch 0x600641ee 10 68 28 ∧ Code fetch 0x6006420a 9 64 24

instance (fetch : Fetch) : Decidable (Layout fetch) := by
  unfold Layout; infer_instance

theorem run {fetch : Fetch} {pc : UInt32} {src : Reg} {pointer value : UInt32}
    (code : Code fetch pc src pointer value) (regs : Reg → UInt32) (data : Bytes)
    (allowed : Writable) (nonzero : src ≠ 0) (readable : allowed (regs src) = true)
    (first : wordAllowed allowed (regs 2 + pointer) = true)
    (second : wordAllowed allowed (regs 2 + value) = true)
    (apart : ∀ offset : UInt32, offset < 4 → regs src ≠ regs 2 + pointer + offset) :
    RV32Memory.run fetch allowed 3 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨pc + 2 + 4 + 2, result regs (data (regs src))⟩,
        saved data (regs 2) pointer value (regs src)⟩ := by
  obtain ⟨⟨nr, ns, st⟩, nr', ns', nt', ld, nr'', ns'', st''⟩ := code
  have same : RV32Word.store data (regs 2 + pointer) (regs src) (regs src) = data (regs src) := by
    apply RV32Word.store_other
    · simpa using apart 0 (by decide)
    all_goals exact apart _ (by decide)
  rw [RV32Memory.stack_next ⟨true, src, pointer⟩]
  case notReg => exact nr
  case notByte => exact ns
  case decoded => exact st
  case permitted => exact first
  rw [RV32Memory.load_next ⟨src, 10, 0⟩]
  case notReg => exact nr'
  case notByte => exact ns'
  case notStack => exact nt'
  case decoded => exact ld
  case permitted => simpa [Load.address, stackExec, State.read, nonzero] using readable
  rw [RV32Memory.stack_next ⟨true, 10, value⟩]
  case notReg => exact nr''
  case notByte => exact ns''
  case decoded => exact st''
  case permitted => exact second
  simp [RV32Memory.run, stackExec, StackOp.address, readByte, Load.address, State.read,
    State.write, nonzero, same, saved]
  funext reg
  by_cases zero : reg = 0
  · subst reg; rfl
  simp [result, zero]

end LeanKey.Machine.LaneLoad

#print axioms LeanKey.Machine.LaneLoad.run
