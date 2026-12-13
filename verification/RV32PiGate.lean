import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.PiGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x6006368a ∧
  fetchInst fetch 0x60063696 = none ∧ storeAt fetch 0x60063696 = none ∧
  stackAt fetch 0x60063696 = some ⟨false, 10, 24⟩ ∧
  fetchInst fetch 0x60063698 = some (.branch false 24 10 0xa54) ∧
  fetchInst fetch 0x6006369c = none ∧ storeAt fetch 0x6006369c = none ∧
  stackAt fetch 0x6006369c = some ⟨true, 18, 28⟩ ∧
  fetchInst fetch 0x6006369e = none ∧ storeAt fetch 0x6006369e = none ∧
  stackAt fetch 0x6006369e = some ⟨true, 23, 32⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def saved (live : (Reg → UInt32)) (data : RV32Memory.Bytes) :=
  RV32Word.store (RV32Word.store data (live 2 + 28) (live 18)) (live 2 + 32) (live 23)

def registers (live : (Reg → UInt32)) (r : Reg) :=
  if r = 10 then 8167 else Wipe.called live 0x60063696 r

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : (Reg → UInt32)) (data : RV32Memory.Bytes) (small : live 24 < 8167)
    (bound : RV32Word.load data (live 2 + 24) = 8167)
    (read : wordAllowed allowed (live 2 + 24) = true)
    (first : wordAllowed allowed (live 2 + 28) = true)
    (second : wordAllowed allowed (live 2 + 32) = true) :
    RV32Memory.run fetch allowed 12 ⟨⟨0x6006368a, live⟩, data⟩ =
      some ⟨⟨0x600636a0, registers live⟩, saved live data⟩ := by
  obtain ⟨call, nr, ns, load, branch, ar, as_, store, br, bs, store2⟩ := code
  refine (RV32Memory.run_append (lift_run (BoxCall.call runtime call live) allowed data) 4).trans ?_
  rw [stack_next _ nr ns load (by exact read), reg_next _ branch]
  simp [stackExec, StackOp.address, execute, State.read, State.write, Wipe.called, bound, small]
  rw [stack_next _ ar as_ store (by exact first), stack_next _ br bs store2 (by exact second)]
  simp [RV32Memory.run, stackExec, StackOp.address, State.read, saved]
  funext r
  by_cases zero : r = 0 <;> simp [registers, Wipe.called, zero]

end LeanKey.Machine.PiGate

#print axioms LeanKey.Machine.PiGate.run
