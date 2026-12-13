import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.LeavesCall

open LeanNative LeanNative.RV32Leaf

def Code (fetch : Fetch) :=
  fetchInst fetch 0x60070dd8 = some (.li 9 0x7000) ∧
  fetchInst fetch 0x60070dda = some (.addi 9 0xffffffe8) ∧
  fetchInst fetch 0x60070ddc = some (.li 11 2) ∧
  fetchInst fetch 0x60070dde = some (.immediate 14 0 1024) ∧
  fetchInst fetch 0x60070de2 = some (.li 12 0) ∧
  fetchInst fetch 0x60070de4 = some (.compact .add 13 0 9) ∧
  fetchInst fetch 0x60070de6 = some (.li 15 0) ∧
  fetchInst fetch 0x60070de8 = some (.auipc 1 0xffff9000) ∧
  fetchInst fetch 0x60070dec = some (.jalr 1 1 0x3a)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Args (regs : Frame.Regs) :=
  regs 1 = 0x60070df0 ∧ regs 9 = 28648 ∧ regs 10 = Wipe.base ∧ regs 11 = 2 ∧
  regs 12 = 0 ∧ regs 13 = 28648 ∧ regs 14 = 1024 ∧ regs 15 = 0

theorem run {fetch : Fetch} (code : Code fetch) (regs : Frame.Regs) (ptr : regs 10 = Wipe.base) :
    ∃ final, RV32Leaf.run fetch 9 ⟨0x60070dd8, regs⟩ = some ⟨0x60069e22, final⟩ ∧
      Args final ∧ final 8 = regs 8 ∧ Preserved regs final := by
  obtain ⟨high, low, layer, count, tree, base, index, upper, jump⟩ := code
  rw [run_next high, run_next low, run_next layer, run_next count, run_next tree,
    run_next base, run_next index, run_next upper, run_next jump]
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write, Args, ptr]
  provePreserved

end LeanKey.Machine.LeavesCall

#print axioms LeanKey.Machine.LeavesCall.run
