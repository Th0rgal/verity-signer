import verification.RV32LoopSweep
import verification.RV32LoopReadGate

set_option autoImplicit false

namespace LeanKey.Machine.LoopReadRegs

open LeanNative LeanKey.Fast

def before (lane : UInt32) (input : Buf) (mid : RV32Memory.Machine) : Frame.Regs :=
  LoopSweep.indices.foldl (LoopSweep.assign (LaneDispatch.bytes input lane))
    (LoopReadStart.registers mid.cpu.regs mid.data)

theorem prior {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready profile top lane input mid) :
    before lane input mid 25 = 8 * (lane - 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, x25, _⟩ := ready
  exact x25

structure Live (profile : ShortAbsorb.Profile) (top lane : UInt32) (input : Buf) (regs : Frame.Regs) : Prop where
  x2 : regs 2 = top
  x8 : regs 8 = 0
  x10 : regs 10 = 8 * (lane - 1) + 8
  x11 : regs 11 = 1
  x18 : regs 18 = Wipe.base + (700 + 8 * (lane - 1))
  x19 : regs 19 = LoopWindow.lastAddr lane
  x20 : regs 20 = (LaneDispatch.bytes input lane 0).toUInt32
  x21 : regs 21 = 700 + 8 * (lane - 1)
  x22 : regs 22 = profile.src.len
  x23 : regs 23 = 8 * (lane - 1)
  x25 : regs 25 = 8 * (lane - 1)
  x26 : regs 26 = (LaneDispatch.bytes input lane 2).toUInt32
  x27 : regs 27 = (LaneDispatch.bytes input lane 1).toUInt32

theorem live {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready profile top lane input mid) (data : RV32Memory.Bytes)
    (flag : RV32Word.load data (top + 52) = 1) :
    Live profile top lane input (LoopReadGate.registers (before lane input mid) data) := by
  obtain ⟨_, _, sp, x9, _, x18, _, x21, x22, x25, _, _, _, _, slot76, _⟩ := ready
  have zero : RV32Word.load mid.data (mid.cpu.regs 2 + 76) = 0 := by
    rw [sp]; exact slot76
  constructor
  · exact sp
  · exact zero
  · change RV32Word.load mid.data (mid.cpu.regs 2 + 76) + mid.cpu.regs 25 + 8 = _
    rw [zero, UInt32.zero_add, x25]
  · change RV32Word.load data (mid.cpu.regs 2 + 52) = 1
    rw [sp]; exact flag
  · exact x18
  · change mid.cpu.regs 9 + RV32Word.load mid.data (mid.cpu.regs 2 + 76) = _
    rw [zero, UInt32.add_zero]; exact x9
  · rfl
  · exact x21
  · exact x22
  · change RV32Word.load mid.data (mid.cpu.regs 2 + 76) + mid.cpu.regs 25 = _
    rw [zero, UInt32.zero_add]; exact x25
  · exact x25
  · rfl
  · rfl

end LeanKey.Machine.LoopReadRegs

#print axioms LeanKey.Machine.LoopReadRegs.prior
#print axioms LeanKey.Machine.LoopReadRegs.live
