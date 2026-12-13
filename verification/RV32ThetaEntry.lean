import verification.RV32RoundsBytes
import verification.RV32RoundsPointer
import verification.RV32RoundsTailRead

set_option autoImplicit false

namespace LeanKey.Machine.ThetaEntry

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062c6e ∧ final.cpu.regs 2 = sp regs ∧
    RV32Word.load final.data (sp regs + 376) = Wipe.base ∧
    Frame.Represents final.data (absorbed input) ∧
    LaneResume.afterAbsorb (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, RoundsBytes.Ready regs input prior ∧ final.data = prior.data ∧
      final.cpu.regs = Wipe.called (RoundsTailRead.registers prior.cpu.regs prior.data) 0x60062c6e

theorem advance {fetch : Fetch} (loads : RoundsTailRead.Code fetch) (call : CopyBlock.Call fetch 0x60062c62)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : RoundsBytes.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 125 mid = some final ∧ Ready regs input final := by
  have witness := ready
  obtain ⟨pc, top, base, _, rep, keygen, prior, column, _, saved⟩ := ready
  have pointer := (saved 376 (by decide) (by decide)).trans (RoundsPointer.column column)
  have read := RoundsTailRead.run loads runtime allowed mid.cpu.regs mid.data base
    (by rw [top]; exact pointer) (by rw [top]; exact stack.words ⟨94, by decide⟩) permits
  rw [← pc] at read
  have boxed := RV32Memory.lift_run (BoxCall.call runtime call
    (RoundsTailRead.registers mid.cpu.regs mid.data)) allowed mid.data
  exact ⟨_, (RV32Memory.run_append read 8).trans boxed, rfl, top, pointer, rep, keygen,
    mid, witness, rfl, rfl⟩

end LeanKey.Machine.ThetaEntry

#print axioms LeanKey.Machine.ThetaEntry.advance
