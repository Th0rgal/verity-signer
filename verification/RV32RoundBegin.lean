import verification.RV32RoundState
import verification.RV32RoundsSetup
import verification.RV32RoundsGate

set_option autoImplicit false

namespace LeanKey.Machine.RoundBegin

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundState

def Entry (top : UInt32) (input : Input) (mid : RV32Memory.Machine) :=
  mid.cpu.pc = 0x6006258e ∧ mid.cpu.regs 2 = top ∧ mid.cpu.regs 24 = Wipe.base ∧
  mid.cpu.regs 8 = 1 ∧ mid.cpu.regs 19 = input.round.val.toUInt32 ∧
  Frame.Represents mid.data input.buf ∧ FrameWords top input.caller mid.data

def Ready (top : UInt32) (input : Input) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x600625ac ∧ final.cpu.regs 2 = top ∧ final.cpu.regs 24 = Wipe.base ∧
  final.cpu.regs 18 = (_root_.Spec.Fast.at_ input.buf 0).toUInt32 ∧
  Frame.Represents final.data input.buf ∧ Words top input final.data

theorem gate {fetch : Fetch} (code : RoundsGate.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : Input} {mid : RV32Memory.Machine} (entry : Entry (sp regs) input mid) :
    ∃ final, RV32Memory.run fetch allowed 13 mid = some final ∧ Ready (sp regs) input final := by
  obtain ⟨pc, top, base, tag, count, rep, words⟩ := entry
  have ran := RoundsGate.run code runtime allowed mid.cpu.regs mid.data tag
    (by rw [top]; exact stack.words 4) (permits _ (by decide) (by decide))
  rw [← pc] at ran
  have intact : Frame.Represents (RoundsGate.saved mid.cpu.regs mid.data) input.buf := by
    intro pos fits
    rw [RoundsGate.saved, top, unchanged stack.apart (by decide) (Frame.arena_bound pos fits)]
    exact rep pos fits
  refine ⟨_, ran, rfl, top, base, congrArg UInt8.toUInt32 (intact 0 (by decide)), intact, ?_⟩
  unfold FrameWords Pointers Constants RoundsSaves.Saved at words
  simp (disch := decide) only [Words, FrameWords, Pointers, Constants, RoundsSaves.Saved,
    RoundsGate.saved, top, XorFrame.load_other, RV32Word.load_store, count, and_true]
  exact words

theorem setup {fetch : Fetch} (code : RoundsSetup.Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : Stack allowed regs) {mid : RV32Memory.Machine} {buf : Buf}
    {caller : Frame.Regs} (pc : mid.cpu.pc = 0x6006248e) (top : mid.cpu.regs 2 = sp regs)
    (base : mid.cpu.regs 10 = Wipe.base) (zero : mid.cpu.regs 11 = 0)
    (rep : Frame.Represents mid.data buf) (saved : RoundsSaves.Saved (sp regs) mid.data caller) :
    ∃ final, RV32Memory.run fetch allowed 28 mid = some final ∧ Entry (sp regs) ⟨buf, 0, caller⟩ final := by
  have access : RoundsSetup.Access allowed (mid.cpu.regs 2) := by
    rw [top]
    exact ⟨stack.words 93, stack.words 6, stack.words 0, stack.words 2, stack.words 3, stack.words 1,
      stack.words 5, stack.words 94⟩
  have ran := RoundsSetup.run code allowed mid.cpu.regs mid.data access base zero
  rw [← pc, top] at ran
  refine ⟨_, ran, rfl, top, rfl, rfl, rfl, ?_, ?_⟩
  · intro pos fits
    simp (disch := decide) only [RoundsSetup.saved, unchanged stack.apart _ (Frame.arena_bound pos fits)]
    exact rep pos fits
  · simp (disch := decide) only [FrameWords, Pointers, Constants, RoundsSaves.Saved, RoundsSetup.saved,
      XorFrame.load_other, RV32Word.load_store, and_self, true_and]
    exact saved

end LeanKey.Machine.RoundBegin

#print axioms LeanKey.Machine.RoundBegin.gate
#print axioms LeanKey.Machine.RoundBegin.setup
