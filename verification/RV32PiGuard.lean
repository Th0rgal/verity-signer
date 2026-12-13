import verification.RV32PiGate
import verification.RV32PiIndex
import verification.RV32PiBound
import verification.RV32RhoValues

set_option autoImplicit false

namespace LeanKey.Machine.PiGuard

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory RoundsStack RoundsStart LeanKey.Fast

open PiGate

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x600636a0 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = piDst 1 ∧
    final.cpu.regs 27 = (rhoF 1).toUInt32 ∧
    Frame.Represents final.data (ThetaWrite.written (absorbed input)) ∧
    ThetaWrite.resume (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, RhoSelected.Ready regs input prior ∧ final.data = saved prior.cpu.regs prior.data ∧
      final.cpu.regs = registers (PiIndex.registers prior.cpu.regs)

theorem advance {fetch : Fetch} (index : PiIndex.Code fetch) (code : Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable}
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : RhoSelected.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 26 mid = some final ∧ Ready regs input final := by
  have witness := ready
  obtain ⟨magic, twice⟩ := RhoValues.operands stack ready
  have bound := PiBound.selected stack ready
  obtain ⟨pc, top, lane, rotation, rep, resume, _⟩ := ready
  have dst := PiIndex.piDst mid.cpu.regs (by rw [lane]; decide) magic (by rw [lane]; exact twice)
  rw [lane] at dst
  have computed := PiIndex.run index allowed mid.cpu.regs mid.data
  rw [← pc] at computed
  have guardRun := PiGate.run code runtime allowed (PiIndex.registers mid.cpu.regs) mid.data
    (by rw [dst]; decide) (by rw [PiIndex.sp, top]; exact bound)
    (by rw [PiIndex.sp, top]; exact stack.words 6) (by rw [PiIndex.sp, top]; exact stack.words 7)
    (by rw [PiIndex.sp, top]; exact stack.words 8)
  have intact : Frame.Represents (saved mid.cpu.regs mid.data) (ThetaWrite.written (absorbed input)) := by
    intro pos fits
    rw [saved, top, unchanged stack.apart (by decide) (Frame.arena_bound pos fits),
      unchanged stack.apart (by decide) (Frame.arena_bound pos fits), rep pos fits]
  refine ⟨_, (RV32Memory.run_append computed 12).trans guardRun, rfl, top, dst, rotation,
    intact, ?_, mid, witness, rfl, rfl⟩
  rw [LaneResume.recover rep] at resume
  exact (congrArg ThetaWrite.resume (LaneResume.recover intact)).trans resume

end LeanKey.Machine.PiGuard

#print axioms LeanKey.Machine.PiGuard.advance
