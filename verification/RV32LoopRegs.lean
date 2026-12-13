import verification.RV32WriteLane

set_option autoImplicit false

namespace LeanKey.Machine.LoopRegs

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast LaneDispatch

theorem restored (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    let packed := PackBlock.result regs data
    packed 25 = RV32Word.load data (regs 2 + 116) ∧ packed 21 = RV32Word.load data (regs 2 + 20) := by
  simp [PackBlock.result, PackBlock.block, PackBlock.lower, PackBlock.upper, PackBlock.last, update, value]

theorem live {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (stored : WriteLane.Stored profile regs outputRegion input final) :
    final.cpu.regs 2 = sp regs ∧ final.cpu.regs 25 = 0 ∧ final.cpu.regs 21 = profile.src.off := by
  obtain ⟨_, _, mid, computed, writes, _⟩ := stored
  have top := (LanePointers.live computed).1
  obtain ⟨_, _, _, packed, pack, _, xorRegs⟩ := computed
  obtain ⟨_, _, _, _, prepared, ready, _, packRegs⟩ := pack
  obtain ⟨_, _, eight, read, mem, head⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sp8, six, sixth, _, mem8⟩ := read
  obtain ⟨_, _, _, _, _, _, _, _, _, sp6, _, src, saved, _⟩ := sixth
  rw [writes]
  refine ⟨top, ?_⟩
  change mid.cpu.regs 25 = 0 ∧ mid.cpu.regs 21 = profile.src.off
  rw [xorRegs]
  change packed.cpu.regs 25 = 0 ∧ packed.cpu.regs 21 = profile.src.off
  have initial : prepared.cpu.regs 2 = sp regs := by rw [head]; exact sp8
  have loaded := restored prepared.cpu.regs prepared.data
  rw [packRegs, loaded.1, loaded.2, initial, mem, mem8]
  simp (disch := decide +kernel) only [SeventhGate.saved, sp6, XorFrame.load_other]
  exact ⟨saved.2.1, src⟩

end LeanKey.Machine.LoopRegs

#print axioms LeanKey.Machine.LoopRegs.restored
#print axioms LeanKey.Machine.LoopRegs.live
