import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.IotaLoad

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x60063f14 ∧
  CopyBlock.Call fetch 0x60063f20 ∧
  CopyBlock.Call fetch 0x60063f2c ∧
  CopyBlock.Call fetch 0x60063f38 ∧
  CopyBlock.Call fetch 0x60063f44 ∧
  CopyBlock.Call fetch 0x60063f50 ∧
  CopyBlock.Call fetch 0x60063f5c ∧
  CopyBlock.Call fetch 0x60063f68 ∧
  fetchInst fetch 0x60063f74 = none ∧ storeAt fetch 0x60063f74 = none ∧
  stackAt fetch 0x60063f74 = some ⟨false, 19, 16⟩ ∧
  fetchInst fetch 0x60063f76 = some (.li 10 21) ∧
  fetchInst fetch 0x60063f78 = some (.branch true 10 19 0x104)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 10 then 21 else if r = 19 then RV32Word.load data (regs 2 + 16)
  else Wipe.called regs 0x60063f74 r

theorem preserved (regs : Reg → UInt32) (data : Bytes) :
    registers regs data 2 = regs 2 ∧ registers regs data 24 = regs 24 ∧
    registers regs data 19 = RV32Word.load data (regs 2 + 16) := ⟨rfl, rfl, rfl⟩

private theorem next {fetch : Fetch} {pc : UInt32} (code : CopyBlock.Call fetch pc)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (regs : Reg → UInt32) (data : Bytes) (fuel : Nat) :
    RV32Memory.run fetch allowed (8 + fuel) ⟨⟨pc, regs⟩, data⟩ =
      RV32Memory.run fetch allowed fuel ⟨⟨pc + 12, Wipe.called regs (pc + 12)⟩, data⟩ :=
  RV32Memory.run_append (lift_run (BoxCall.call runtime code regs) allowed data) fuel

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes)
    (access : wordAllowed allowed (regs 2 + 16) = true) :
    RV32Memory.run fetch allowed 67 ⟨⟨0x60063f14, regs⟩, data⟩ =
      some ⟨⟨if 21 < RV32Word.load data (regs 2 + 16) then 0x6006407c else 0x60063f7c,
        registers regs data⟩, data⟩ := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, nr, ns, load, limit, branch⟩ := code
  rw [next c0 runtime allowed _ _ 59]
  simp only [UInt32.reduceAdd]
  rw [next c1 runtime allowed _ _ 51]
  simp only [UInt32.reduceAdd]
  rw [next c2 runtime allowed _ _ 43]
  simp only [UInt32.reduceAdd]
  rw [next c3 runtime allowed _ _ 35]
  simp only [UInt32.reduceAdd]
  rw [next c4 runtime allowed _ _ 27]
  simp only [UInt32.reduceAdd]
  rw [next c5 runtime allowed _ _ 19]
  simp only [UInt32.reduceAdd]
  rw [next c6 runtime allowed _ _ 11]
  simp only [UInt32.reduceAdd]
  rw [next c7 runtime allowed _ _ 3]
  simp only [UInt32.reduceAdd]
  rw [stack_next _ nr ns load (by exact access), reg_next _ limit, reg_next _ branch]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, Wipe.called]
  constructor
  · split <;> rfl
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  by_cases ten : r = 10
  · subst r; rfl
  by_cases eleven : r = 11
  · subst r; rfl
  by_cases link : r = 1
  · subst r; rfl
  simp [registers, Wipe.called, zero, ten, eleven, link]

end LeanKey.Machine.IotaLoad

#print axioms LeanKey.Machine.IotaLoad.Code
#print axioms LeanKey.Machine.IotaLoad.run
#print axioms LeanKey.Machine.IotaLoad.preserved
