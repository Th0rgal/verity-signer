import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LevelsCall

open LeanNative LeanNative.RV32Leaf

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60070df0 = some (.li 11 2) ∧
  fetchInst fetch 0x60070df2 = some (.immediate 14 0 1024) ∧
  fetchInst fetch 0x60070df6 = some (.li 15 10) ∧
  fetchInst fetch 0x60070df8 = some (.li 12 0) ∧
  fetchInst fetch 0x60070dfa = some (.compact .add 13 0 9) ∧
  fetchInst fetch 0x60070dfc = some (.li 16 0) ∧
  fetchInst fetch 0x60070dfe = some (.auipc 1 0xffff8000) ∧
  fetchInst fetch 0x60070e02 = some (.jalr 1 1 0x7cc)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x60070e06 else if r = 16 then 0 else if r = 13 then live 9
  else if r = 12 then 0 else if r = 15 then 10 else if r = 14 then 1024
  else if r = 11 then 2 else live r

theorem call {fetch} (code : Code fetch) (live : Reg → UInt32) :
    RV32Leaf.run fetch 8 ⟨0x60070df0, live⟩ = some ⟨0x600695ca, registers live⟩ := by
  obtain ⟨layer, count, height, tree, base, index, upper, jump⟩ := code
  rw [run_next layer, run_next count, run_next height, run_next tree, run_next base,
    run_next index, run_next upper, run_next jump]
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write]
  funext r
  by_cases zero : r = 0 <;> simp [registers, zero]
  by_cases link : r = 1 <;> simp [link]

theorem run {fetch} (code : Code fetch) (allowed : RV32Memory.Writable) (live : Reg → UInt32)
    (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x60070df0, live⟩, data⟩ =
      some ⟨⟨0x600695ca, registers live⟩, data⟩ :=
  RV32Memory.lift_run (call code live) allowed data

end LeanKey.Machine.LevelsCall

#print axioms LeanKey.Machine.LevelsCall.Code
#print axioms LeanKey.Machine.LevelsCall.call
#print axioms LeanKey.Machine.LevelsCall.run
