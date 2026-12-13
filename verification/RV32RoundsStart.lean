import verification.RV32RoundsStack
import verification.RV32RoundsSetup
import verification.RV32RoundsGate

set_option autoImplicit false

namespace LeanKey.Machine.RoundsStart

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack

def absorbed (input : Buf) := xorLanes KeygenSponge.src 31 true 0 (LaneDispatch.state input) 0

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x600625ac ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    final.cpu.regs 18 = (_root_.Spec.Fast.at_ (absorbed input) 0).toUInt32 ∧
    Frame.Represents final.data (absorbed input) ∧
    LaneResume.afterAbsorb (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, RoundsEntry.Ready regs input prior ∧
      final.data = RoundsGate.saved (RoundsSetup.registers prior.cpu.regs)
        (RoundsSetup.saved (sp regs) prior.data) ∧
      final.cpu.regs = RoundsGate.registers (RoundsSetup.registers prior.cpu.regs)
        (RoundsSetup.saved (sp regs) prior.data)

theorem advance {fetch : Fetch} (setup : RoundsSetup.Code fetch) (gate : RoundsGate.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : RoundsEntry.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 41 mid = some final ∧ Ready regs input final := by
  have witness := ready
  obtain ⟨pc, _, top, base, zero, _, rep, keygen, _⟩ := ready
  change mid.cpu.regs 2 = sp regs at top
  have access : RoundsSetup.Access allowed (mid.cpu.regs 2) := by
    rw [top]
    exact ⟨stack.words ⟨93, by decide⟩, stack.words ⟨6, by decide⟩, stack.words ⟨0, by decide⟩,
      stack.words ⟨2, by decide⟩, stack.words ⟨3, by decide⟩, stack.words ⟨1, by decide⟩,
      stack.words ⟨5, by decide⟩, stack.words ⟨94, by decide⟩⟩
  have first := RoundsSetup.run setup allowed mid.cpu.regs mid.data access base zero
  rw [← pc, top] at first
  let live := RoundsSetup.registers mid.cpu.regs
  let data := RoundsSetup.saved (sp regs) mid.data
  have slot : live 2 = sp regs := top
  have second := RoundsGate.run gate runtime allowed live data rfl
    (by rw [slot]; exact stack.words ⟨4, by decide⟩) (permits _ (by decide) (by decide))
  have intact : Frame.Represents (RoundsGate.saved live data) (absorbed input) := by
    intro pos fits
    have below := Frame.arena_bound pos fits
    unfold RoundsGate.saved data RoundsSetup.saved
    rw [slot]
    repeat rw [unchanged stack.apart (by decide) below]
    exact rep pos fits
  refine ⟨_, (RV32Memory.run_append first 13).trans second, rfl, slot, rfl, ?_, intact, ?_,
    mid, witness, rfl, rfl⟩
  · exact congrArg UInt8.toUInt32 (intact 0 (by decide))
  · rw [LaneResume.recover rep] at keygen
    exact (congrArg LaneResume.afterAbsorb (LaneResume.recover intact)).trans keygen

end LeanKey.Machine.RoundsStart

#print axioms LeanKey.Machine.RoundsStart.advance
