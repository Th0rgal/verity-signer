import verification.RV32PiPointer
import verification.RV32PiBound
import verification.RV32RhoIndex
import verification.RV32RhoStart
import verification.RV32ThetaWrite

set_option autoImplicit false

namespace LeanKey.Machine.PiLoop

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RhoPointers

def Counters (top i : UInt32) (live : Frame.Regs) :=
  live 2 = top ∧ live 18 = i ∧ live 21 = 8 * (i - 1) ∧ live 23 = i + 1 ∧
  live 24 = Wipe.base ∧ live 25 = i + 4 ∧ live 26 = 2 * i

def Entry (top : UInt32) (index : Lane) (buf : Buf) (state : RV32Memory.Machine) :=
  state.cpu.pc = 0x60062f34 ∧ Counters top (lane index) state.cpu.regs ∧
    RoundState.Pointers top state.data ∧ Frame.Represents state.data buf

theorem enter {fetch : Fetch} (code : RhoStart.InitCode fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} {input : RoundState.Input} {mid : RV32Memory.Machine}
    (ready : ThetaWrite.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 5 mid = some final ∧ final.data = mid.data ∧
      Entry (sp regs) 0 (ThetaWrite.written input.buf) final := by
  obtain ⟨pc, top, base, zero, rep, frame, _⟩ := ready
  have ran := RhoStart.init code allowed mid.cpu.regs mid.data
  rw [← pc] at ran
  exact ⟨_, ran, rfl, rfl, ⟨top, rfl, zero, rfl, base, rfl, rfl⟩, frame.1.1, rep⟩

end LeanKey.Machine.PiLoop

#print axioms LeanKey.Machine.PiLoop.enter
