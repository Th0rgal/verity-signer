import verification.RV32CopyBlock
import verification.RV32XorFrame

set_option autoImplicit false

namespace LeanKey.Machine.LoopReadStart

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064942 = none ∧ storeAt fetch 0x60064942 = none ∧
  stackAt fetch 0x60064942 = some ⟨true, 11, 104⟩ ∧
  fetchInst fetch 0x60064944 = none ∧ storeAt fetch 0x60064944 = none ∧
  stackAt fetch 0x60064944 = some ⟨true, 20, 108⟩ ∧
  fetchInst fetch 0x60064946 = none ∧ storeAt fetch 0x60064946 = none ∧
  stackAt fetch 0x60064946 = some ⟨true, 27, 112⟩ ∧
  CopyBlock.Call fetch 0x60064948 ∧
  fetchInst fetch 0x60064954 = none ∧ storeAt fetch 0x60064954 = none ∧
  stackAt fetch 0x60064954 = some ⟨false, 8, 76⟩ ∧
  fetchInst fetch 0x60064956 = none ∧ storeAt fetch 0x60064956 = none ∧
  stackAt fetch 0x60064956 = some ⟨true, 9, 100⟩ ∧
  fetchInst fetch 0x60064958 = some (.alu .add 19 9 8)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 104) = true ∧
  wordAllowed allowed (sp + 108) = true ∧
  wordAllowed allowed (sp + 112) = true ∧
  wordAllowed allowed (sp + 76) = true ∧
  wordAllowed allowed (sp + 100) = true

def registers (regs : Frame.Regs) (data : RV32Memory.Bytes) (r : Reg) : UInt32 :=
  let word := RV32Word.load data (regs 2 + 76)
  if r = 19 then regs 9 + word else if r = 8 then word else Wipe.called regs 0x60064954 r

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let data := RV32Word.store data (regs 2 + 104) (regs 11)
  let data := RV32Word.store data (regs 2 + 108) (regs 20)
  let data := RV32Word.store data (regs 2 + 112) (regs 27)
  RV32Word.store data (regs 2 + 100) (regs 9)

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Frame.Regs) (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 14 ⟨⟨0x60064942, regs⟩, data⟩ =
      some ⟨⟨0x6006495c, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨nr104, ns104, op104, nr108, ns108, op108, nr112, ns112, op112, call,
    nr76, ns76, op76, nr100, ns100, op100, add⟩ := code
  obtain ⟨slot104, slot108, slot112, slot76, slot100⟩ := access
  rw [stack_next ⟨true, 11, 104⟩ nr104 ns104 op104 (by exact slot104),
    stack_next ⟨true, 20, 108⟩ nr108 ns108 op108 (by exact slot108),
    stack_next ⟨true, 27, 112⟩ nr112 ns112 op112 (by exact slot112)]
  change RV32Memory.run fetch allowed (8 + 3) ⟨⟨0x60064948, regs⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call regs) allowed _) 3]
  rw [stack_next ⟨false, 8, 76⟩ nr76 ns76 op76 (by exact slot76),
    stack_next ⟨true, 9, 100⟩ nr100 ns100 op100 (by exact slot100), reg_next _ add]
  simp (disch := decide +kernel) [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval,
    State.read, State.write, Wipe.called, XorFrame.load_other, saved]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  simp [registers, Wipe.called, zero]

end LeanKey.Machine.LoopReadStart

#print axioms LeanKey.Machine.LoopReadStart.run
