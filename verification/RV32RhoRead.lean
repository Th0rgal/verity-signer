import verification.RV32RhoBase
import verification.RV32RhoByte

set_option autoImplicit false

namespace LeanKey.Machine.RhoRead

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062f74 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 27 = Wipe.base ∧
  RV32Word.load final.data (sp regs + 368) =
    (_root_.Spec.Fast.at_ (ThetaWrite.written (absorbed input)) 8).toUInt32 ∧
  RV32Word.load final.data (sp regs + 20) = 0x60074354 ∧
  Frame.Represents final.data (ThetaWrite.written (absorbed input)) ∧
  ThetaWrite.resume (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ prior, RhoEntry.Ready regs input prior ∧
    final.data = RV32Word.store prior.data (sp regs + 368) (prior.data (Wipe.base + 8)).toUInt32 ∧
    final.cpu.regs = RhoByte.registers (fun reg => if reg = 27 then Wipe.base else
      Wipe.called prior.cpu.regs 0x60062f68 reg) (prior.data (Wipe.base + 8)).toUInt32

theorem advance {fetch : Fetch} (code : RhoByte.First fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : RhoEntry.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 11 mid = some final ∧ Ready regs input final := by
  have table := RhoBase.entry stack ready
  have witness := ready
  obtain ⟨pc, top, base, _, zero, _, _, _, _, rep, keygen, _⟩ := ready
  have ran := RhoByte.first code runtime allowed mid.cpu.regs mid.data
    (by rw [base, zero, UInt32.add_zero]; exact permits _ (by decide) (by decide))
    (by rw [top]; exact stack.words 92)
  dsimp only at ran
  rw [← pc, base, zero, UInt32.add_zero, top] at ran
  have intact : Frame.Represents
      (RV32Word.store mid.data (sp regs + 368) (mid.data (Wipe.base + 8)).toUInt32)
      (ThetaWrite.written (absorbed input)) := by
    intro pos fits
    rw [unchanged stack.apart (by decide) (Frame.arena_bound pos fits), rep pos fits]
  refine ⟨_, ran, rfl, top, rfl, ?_, ?_, intact, ?_, mid, witness, rfl, rfl⟩
  · exact (RV32Word.load_store ..).trans (congrArg UInt8.toUInt32 (rep 8 (by decide)))
  · exact (XorFrame.load_other _ _ 368 20 _ (by decide)).trans table
  · rw [LaneResume.recover rep] at keygen
    exact (congrArg ThetaWrite.resume (LaneResume.recover intact)).trans keygen

end LeanKey.Machine.RhoRead

#print axioms LeanKey.Machine.RhoRead.advance
