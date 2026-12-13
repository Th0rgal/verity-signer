import verification.RV32Loop
import verification.RV32LaneLink
import verification.RV32LoopReturn
import verification.RV32RoundsCall

set_option autoImplicit false

namespace LeanKey.Machine.Absorbed

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : LoopReturn.Access allowed (sp regs) := by
  simp only [LoopReturn.Access, LoopReturn.reloads, RV32Block.Permits, true_and, and_true]
  exact ⟨(LoopEntry.access stack).2, stack.prior.prior.prior.prior.prior.first.inner.1⟩

def Returned (regs : Frame.Regs) (outputRegion : Region) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x600657e0 ∧ final.cpu.regs 1 = 0x600657e0 ∧
    final.cpu.regs 2 = sp regs + 176 ∧ final.cpu.regs 10 = Wipe.base ∧
    Frame.Represents final.data input ∧
    final.cpu.regs 18 = outputRegion.off ∧ final.cpu.regs 24 = outputRegion.len

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (gate : LoopGate.Code fetch) (setup : LoopSetup.Code fetch)
    (code : Loop.Code fetch) (ret : LoopReturn.Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {outputRegion : Region} {input : Buf} {written : RV32Memory.Machine}
    (stored : WriteLane.Stored profile regs outputRegion input written) :
    ∃ final, RV32Memory.run fetch allowed (14 + Loop.cost profile 1 + 17) written = some final ∧
      Returned regs outputRegion (xorLanes profile.src profile.tag true 0 (state input) 0) final := by
  obtain ⟨mid, enter, ready, memory, _⟩ := LoopEntry.advance gate setup stack stored
  have apart : LaneSweep.Apart (sp regs) := stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2
  obtain ⟨exit, loopRun, ⟨pc, rep, top, base⟩, kept⟩ := Loop.refines code permits stack ready (by decide)
  have preserved (slot : LaneLink.Slot) :
      RV32Word.load exit.data (sp regs + LaneLink.offset slot) = LaneLink.expected outputRegion slot := by
    rw [kept _ (by cases slot <;> decide) (by cases slot <;> decide)]
    have top : LoopGate.registers written.cpu.regs written.data 2 = sp regs := (LoopRegs.live stored).1
    rw [memory, LoopSetup.saved, top, XorFrame.load_other _ _ _ _ _ (by cases slot <;> decide +kernel)]
    exact LaneLink.saved slot stored apart
  have saved : RV32Word.load exit.data (sp regs + 172) = 0x600657e0 := preserved .link
  have epilogue := LoopReturn.run ret allowed exit.cpu.regs exit.data (by rw [top]; exact access stack)
  rw [← pc, top, saved] at epilogue
  have through := (RV32Memory.run_append enter (Loop.cost profile 1)).trans loopRun
  refine ⟨_, (RV32Memory.run_append through 17).trans epilogue, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change RV32Word.load exit.data (exit.cpu.regs 2 + 172) = _; rw [top, saved]
  · exact congrArg (· + 176) top
  · change RV32Word.load exit.data (exit.cpu.regs 2 + 44) = _; rw [top, base]
  · rw [xorLanes, dite_eq_left (by decide)]; exact rep
  · change RV32Word.load exit.data (exit.cpu.regs 2 + 160) = _; rw [top]; exact preserved .dst
  · change RV32Word.load exit.data (exit.cpu.regs 2 + 136) = _; rw [top]; exact preserved .len

def AtRounds (regs : Frame.Regs) (outputRegion : Region) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = RoundsCall.target ∧ final.cpu.regs 1 = 0x600657ea ∧
    final.cpu.regs 2 = sp regs + 176 ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 11 = 0 ∧
    Frame.Represents final.data input ∧
    final.cpu.regs 18 = outputRegion.off ∧ final.cpu.regs 24 = outputRegion.len

theorem call {fetch : Fetch} (loaded : Loaded fetch RoundsCall.entry RoundsCall.image)
    (allowed : RV32Memory.Writable) {regs : Frame.Regs} {outputRegion : Region} {input : Buf} {mid : RV32Memory.Machine}
    (returned : Returned regs outputRegion input mid) :
    ∃ final, RV32Memory.run fetch allowed 3 mid = some final ∧ AtRounds regs outputRegion input final := by
  obtain ⟨pc, _, top, ptr, rep, dst, len⟩ := returned
  have ran := RV32Memory.lift_run (RoundsCall.run loaded mid.cpu.regs) allowed mid.data
  rw [RoundsCall.entry, ← pc] at ran
  exact ⟨_, ran, rfl, rfl, top, ptr, rfl, rep, dst, len⟩

end LeanKey.Machine.Absorbed

#print axioms LeanKey.Machine.Absorbed.access
#print axioms LeanKey.Machine.Absorbed.advance
#print axioms LeanKey.Machine.Absorbed.call
