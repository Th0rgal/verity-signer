import verification.RV32RoundsReturn
import verification.RV32RoundsSaves

set_option autoImplicit false

namespace LeanKey.Machine.RoundsExit

open LeanNative LeanNative.RV32Leaf RoundsStack

def Restored (live caller : Frame.Regs) : Prop :=
  live 1 = caller 1 ∧ live 8 = caller 8 ∧ live 9 = caller 9 ∧
  live 18 = caller 18 ∧ live 19 = caller 19 ∧ live 20 = caller 20 ∧
  live 21 = caller 21 ∧ live 22 = caller 22 ∧ live 23 = caller 23 ∧
  live 24 = caller 24 ∧ live 25 = caller 25 ∧ live 26 = caller 26 ∧ live 27 = caller 27

theorem advance {fetch : Fetch} (code : RoundsReturn.Code fetch) {allowed : RV32Memory.Writable}
    {regs caller : Frame.Regs} (stack : Stack allowed regs) {mid : RV32Memory.Machine} {base : UInt32}
    (pc : mid.cpu.pc = 0x6006258a) (top : mid.cpu.regs 2 = sp regs)
    (frame : sp regs = caller 2 - 432) (result : mid.cpu.regs 24 = base)
    (saved : RoundsSaves.Saved (sp regs) mid.data caller) :
    ∃ final, RV32Memory.run fetch allowed 17 mid = some final ∧
      final.cpu.pc = caller 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = base ∧
      final.cpu.regs 2 = caller 2 ∧ Restored final.cpu.regs caller ∧ final.data = mid.data := by
  have access : RoundsReturn.Access allowed (sp regs) :=
    ⟨trivial, stack.words 107, stack.words 106, stack.words 105, stack.words 104,
      stack.words 103, stack.words 102, stack.words 101, stack.words 100, stack.words 99,
      stack.words 98, stack.words 97, stack.words 96, stack.words 95, trivial⟩
  rw [← top] at saved access
  have ran := RoundsReturn.run code allowed mid.cpu.regs mid.data access
  rw [← pc] at ran
  refine ⟨_, ran, congrArg (· &&& 0xfffffffe) saved.1, result, ?_, ?_, rfl⟩
  · change mid.cpu.regs 2 + 432 = caller 2
    rw [top, frame, UInt32.sub_add_cancel]
  · exact saved

end LeanKey.Machine.RoundsExit

#print axioms LeanKey.Machine.RoundsExit.advance
