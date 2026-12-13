import verification.RV32RoundsFrame
import verification.RV32Absorbed

set_option autoImplicit false

namespace LeanKey.Machine.RoundsEntry

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x6006248e ∧ final.cpu.regs 1 = 0x600657ea ∧
    final.cpu.regs 2 = sp regs + 176 - 432 ∧ final.cpu.regs 10 = Wipe.base ∧
    final.cpu.regs 11 = 0 ∧ final.cpu.regs 12 = 23 ∧
    Frame.Represents final.data (xorLanes KeygenSponge.src 31 true 0 (state input) 0) ∧
    LaneResume.afterAbsorb (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, Absorbed.AtRounds regs input prior ∧ final.data = XorFrame.saved prior.cpu.regs prior.data ∧
      XorFrame.Intact prior.cpu.regs final.data

theorem advance {fetch : Fetch} (code : RoundsFrame.Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : Absorbed.AtRounds regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 16 mid = some final ∧ Ready regs input final := by
  have witness := ready
  obtain ⟨pc, link, top, base, zero, rep, keygen, _⟩ := ready
  have frame := stack.prior.prior.prior.prior.prior.first.inner
  have same : XorFrame.sp mid.cpu.regs = sp regs := by
    rw [XorFrame.sp, top, UInt32.add_assoc, show (176 : UInt32) + 0xffffff50 = 0 from rfl, UInt32.add_zero]
  have access : XorFrame.Accessible allowed mid.cpu.regs := by
    unfold XorFrame.Accessible; rw [same]; exact frame.1
  have apart : XorFrame.Separate mid.cpu.regs := by
    intro offset _ small; rw [same]; exact frame.2.2.2.2.2 offset small
  have ran := RoundsFrame.run code mid.cpu.regs mid.data access zero
  rw [← pc] at ran
  have intact : Frame.Represents (XorFrame.saved mid.cpu.regs mid.data)
      (xorLanes KeygenSponge.src 31 true 0 (state input) 0) := by
    intro pos fits
    rw [XorFrame.saved_below _ _ apart _ (Frame.arena_bound pos fits), rep pos fits]
  refine ⟨_, ran, rfl, link, ?_, base, zero, rfl, intact, ?_, mid, witness, rfl, XorFrame.saved_intact ..⟩
  · change mid.cpu.regs 2 + 0xfffffe50 = _
    rw [top, UInt32.sub_eq_add_neg]; rfl
  · rw [LaneResume.recover rep] at keygen
    exact (congrArg LaneResume.afterAbsorb (LaneResume.recover intact)).trans keygen

end LeanKey.Machine.RoundsEntry

#print axioms LeanKey.Machine.RoundsEntry.advance
