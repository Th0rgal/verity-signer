import verification.RV32Complete
import verification.RV32FinishFrame
import verification.RV32Admission

set_option autoImplicit false

namespace LeanKey.Machine.Admission

open LeanNative LeanNative.RV32Leaf LeanKey.Fast.Journal

theorem stack_witness :
    let regs := Frame.sampleRegs 0x611ffff0
    FinishFrame.Accessible Frame.sampleRam regs ∧ FinishFrame.Separate regs := by
  intro regs
  refine ⟨by unfold FinishFrame.Accessible; decide +kernel, ?_⟩
  intro offset _ hi
  have frameAddr : (FinishFrame.sp regs).toNat = 1629487056 := by decide +kernel
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, frameAddr]
  rw [UInt32.lt_iff_toNat_lt] at hi
  change offset.toNat < 32 at hi
  change 1627455488 ≤ (1629487056 + offset.toNat) % 4294967296
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Nat.le_trans (by decide : 1627455488 ≤ 1629487056) (Nat.le_add_right _ _)

theorem checked {fetch : Fetch} (layout : Frame.Layout fetch)
    (header : Loaded fetch Frame.finishPC FinishFrame.header) (gate : Loaded fetch entry image)
    (allowed : RV32Memory.Writable) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : Frame.Accessible allowed regs) (apart : Frame.Separate regs)
    (deeper : FinishFrame.Accessible allowed regs) (separate : FinishFrame.Separate regs)
    (input : Fast.Buf) (represented : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (valid : coherent (regs 13) (regs 14) = true) :
    ∃ final : RV32Memory.Machine,
      RV32Memory.run fetch allowed
        ((4 + (Coherent.cost (regs 13) (regs 14) + (18 + 6))) + (6 + cost (regs 11) (regs 12)))
        ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = nextPC (regs 11) (regs 12) (recover (regs 13) (regs 14)) ∧
      final.cpu.regs 8 = Wipe.base ∧ final.cpu.regs 13 = recover (regs 13) (regs 14) ∧
      final.cpu.regs 14 = acknowledge standardLimit (regs 13) (regs 14) (regs 15) (regs 16) ∧
      final.cpu.regs 2 = FinishFrame.sp regs ∧ Frame.Represents final.data input ∧
      final.data = FinishFrame.saved regs (Frame.saved regs data) ∧
      Preserved (FinishFrame.pushed regs) final.cpu.regs := by
  obtain ⟨middle, ran, abi, pointer, length, button, charged, ticket⟩ :=
    Frame.dispatch layout allowed regs data access valid
  have stack : FinishFrame.sp middle = FinishFrame.sp regs := by
    unfold FinishFrame.sp
    rw [abi.2.2.2 2 (.inl rfl)]
  have permitted : FinishFrame.Accessible allowed middle := by
    unfold FinishFrame.Accessible; rw [stack]; exact deeper
  have safe : FinishFrame.Separate middle := by
    unfold FinishFrame.Separate; rw [stack]; exact separate
  have began := FinishFrame.enter header middle (Frame.saved regs data) allowed permitted
  obtain ⟨last, tested, pc, savedPtr, _, _, high, acknowledged, kept⟩ :=
    refines fetch (FinishFrame.pushed middle) gate
  let memory := FinishFrame.saved middle (Frame.saved regs data)
  refine ⟨⟨last, memory⟩, ?_, ?_, savedPtr.trans (pointer.trans ptr), high.trans charged,
    acknowledged.trans ticket, (kept 2 (.inl rfl)).trans stack, ?_, ?_, ?_⟩
  · rw [RV32Memory.run_append ran, RV32Memory.run_append began, ← length, ← button]
    exact RV32Memory.lift_run tested allowed memory
  · rw [← length, ← button, ← charged]; exact pc
  · intro pos inside
    have bound := Frame.arena_bound pos inside
    exact (FinishFrame.saved_below middle _ safe _ bound).trans
      ((Frame.saved_below regs data apart _ bound).trans (represented pos inside))
  · simp only [memory, FinishFrame.saved, stack, abi.1, abi.2.1, abi.2.2.1,
      abi.2.2.2 18 (.inr (.inr (.inr (by decide)))), abi.2.2.2 19 (.inr (.inr (.inr (by decide))))]
  · intro reg member
    rw [kept reg member]
    simp only [FinishFrame.pushed, stack, abi.2.2.2 reg member]

end LeanKey.Machine.Admission

#print axioms LeanKey.Machine.Admission.checked
#print axioms LeanKey.Machine.Admission.stack_witness
