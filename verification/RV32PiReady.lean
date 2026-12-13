import verification.RV32PiTheta

set_option autoImplicit false

namespace LeanKey.Machine.PiReady

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60063900 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = piDst 1 ∧
    final.cpu.regs 27 = (rhoF 1).toUInt32 ∧ final.cpu.regs 13 = 0 ∧
    final.cpu.regs 10 = final.cpu.regs 12 ∧
    LaneXor.pair (final.cpu.regs 11) (final.cpu.regs 12) =
      theta (ThetaWrite.written (absorbed input)) 1 (by decide) ∧
    Frame.Represents final.data (ThetaWrite.written (absorbed input)) ∧
    ThetaWrite.resume (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, PiGuard.Ready regs input prior ∧ final.data = prior.data ∧
      final.cpu.regs = PiBlock.result prior.cpu.regs prior.data

set_option maxRecDepth 4096 in
theorem advance {fetch : Fetch} (code : PiBlock.Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : PiGuard.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 246 mid = some final ∧ Ready regs input final := by
  have output : PiValue.Output (PiBlock.result mid.cpu.regs mid.data) mid.cpu.regs
      (ThetaParity.bytes mid.data) := PiValue.compute _ _ _ (PiInputs.inputs stack ready)
  obtain ⟨top, dst, rot, flag, copy, lo, hi⟩ := output
  have witness := ready
  obtain ⟨pc, spEq, index, rotation, rep, resume, _⟩ := ready
  have ran := PiBlock.run code mid.cpu.regs mid.data
    (PiBlock.access (allowed := allowed) (regs := mid.cpu.regs) (by rw [spEq]; exact stack.words))
  rw [← pc] at ran
  rw [rotation] at flag
  exact ⟨_, ran, rfl, top.trans spEq, dst.trans index, rot.trans rotation, flag.trans (by decide),
    copy.trans hi.symm, (congrArg₂ LaneXor.pair lo hi).trans (PiTheta.computed rep), rep, resume,
    mid, witness, rfl, rfl⟩

end LeanKey.Machine.PiReady

#print axioms LeanKey.Machine.PiReady.advance
