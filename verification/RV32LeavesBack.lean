import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LeavesBack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006a814 = some (.addi 25 1) ∧
  fetchInst fetch 0x6006a816 = some (.addi 21 18) ∧
  fetchInst fetch 0x6006a818 = some (.equality false false 18 25 (0 - 0x986))

instance (fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 21 then live 21 + 18 else if r = 25 then live 25 + 1 else live r

def target (live : Reg → UInt32) : UInt32 :=
  if live 18 = live 25 + 1 then 0x6006a81c else 0x60069e92

theorem run {fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x6006a814, live⟩, data⟩ =
      some ⟨⟨target live, registers live⟩, data⟩ := by
  obtain ⟨index, ptr, branch⟩ := code
  rw [reg_next _ index, reg_next _ ptr, reg_next _ branch]
  by_cases done : live 18 = live 25 + 1 <;>
    simp [RV32Memory.run, execute, State.read, State.write, target, done]
  all_goals try exact And.intro rfl (by
    funext r
    by_cases zero : r = 0 <;> simp [registers, zero])
  all_goals
    funext r
    by_cases zero : r = 0 <;> simp [registers, zero]

end LeanKey.Machine.LeavesBack

#print axioms LeanKey.Machine.LeavesBack.Code
#print axioms LeanKey.Machine.LeavesBack.run
