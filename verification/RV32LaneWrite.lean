import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LaneWrite

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) (pc slot : UInt32) (src : Reg) : Prop :=
  CopyBlock.Call fetch pc ∧
  fetchInst fetch (pc + 12) = none ∧ storeAt fetch (pc + 12) = none ∧
  stackAt fetch (pc + 12) = some ⟨false, 10, slot⟩ ∧
  fetchInst fetch (pc + 14) = none ∧ storeAt fetch (pc + 14) = some ⟨10, src, 0⟩

instance (fetch : Fetch) (pc slot : UInt32) (src : Reg) : Decidable (Code fetch pc slot src) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (data : Bytes) (pc slot : UInt32) (r : Reg) : UInt32 :=
  if r = 10 then RV32Word.load data (regs 2 + slot) else Wipe.called regs (pc + 12) r

theorem run {fetch : Fetch} {pc slot : UInt32} {src : Reg} (code : Code fetch pc slot src)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable)
    (source : src ≠ 0 ∧ src ≠ 1 ∧ src ≠ 10 ∧ src ≠ 11)
    (stackOK : wordAllowed allowed (regs 2 + slot) = true)
    (destOK : allowed (RV32Word.load data (regs 2 + slot)) = true) :
    RV32Memory.run fetch allowed 10 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 18, registers regs data pc slot⟩,
        put data (RV32Word.load data (regs 2 + slot)) (regs src).toUInt8⟩ := by
  obtain ⟨call, nr, ns, stack, nr', store⟩ := code
  obtain ⟨nonzero, link, arg, arg'⟩ := source
  unfold CopyBlock.Call at call
  dsimp only at call
  change RV32Memory.run fetch allowed (8 + 2) _ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call regs) allowed data) 2]
  let called : Machine := ⟨⟨pc + 12, Wipe.called regs (pc + 12)⟩, data⟩
  refine (stack_next (state := called) (fuel := 1) (allowed := allowed)
    ⟨false, 10, slot⟩ nr ns stack (by exact stackOK)).trans ?_
  have pc14 : pc + 12 + 2 = pc + 14 := by rw [UInt32.add_assoc]; rfl
  refine (store_next (state := stackExec called ⟨false, 10, slot⟩) (fuel := 0)
    (allowed := allowed) ⟨10, src, 0⟩ (by change fetchInst fetch (pc + 12 + 2) = _; rwa [pc14])
    (by change storeAt fetch (pc + 12 + 2) = _; rwa [pc14]) (by
      simpa [called, stackExec, Store.address, StackOp.address, State.read, State.write, Wipe.called]
        using destOK)).trans ?_
  simp [called, RV32Memory.run, write, stackExec, Store.address, StackOp.address, State.read,
    State.write, Wipe.called, nonzero, link, arg, arg', UInt32.add_assoc]
  funext r
  by_cases dst : r = 10 <;> simp [registers, Wipe.called, dst]

end LeanKey.Machine.LaneWrite

#print axioms LeanKey.Machine.LaneWrite.run
