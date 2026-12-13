import verification.RV32ChainLoop

set_option autoImplicit false

namespace LeanKey.Machine.WotsRepeat

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Chain (fetch rom : Fetch) :=
  ∀ {caller : Machine}, ChainEntry.Args caller →
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps caller = some final ∧
      ChainResume.Result caller final

structure Done (start : Machine) (buf : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x60066ab4
  stack : final.cpu.regs 2 = 0x611fff00
  base : final.cpu.regs 10 = Wipe.base
  rep : Frame.Represents final.data (chainF wotsRegion (by decide) buf 0 15)
  saved : ChainFrame.Restored final.cpu.regs (WotsInvoke.registers 0x60066ab4 start.cpu.regs start.data)
  high : ∀ addr, 0x611fff00 ≤ addr → final.data addr = start.data addr

theorem invoke {fetch rom : Fetch} (site : WotsInvoke.NextCode fetch) (chain : Chain fetch rom)
    {start : Machine} (pc : start.cpu.pc = 0x60066a9e) (stack : start.cpu.regs 2 = 0x611fff00)
    (base : start.cpu.regs 18 = Wipe.base) (stop : RV32Word.load start.data (0x611fff00 + 72) = 15)
    {buf : Buf} (rep : Frame.Represents start.data buf) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps start = some final ∧ Done start buf final := by
  have ran := WotsInvoke.call site (.inr ⟨rfl, rfl⟩) Frame.sampleRam start.cpu.regs start.data
    (by rw [stack]; decide)
  let caller : Machine := ⟨⟨0x60065976, WotsInvoke.registers 0x60066ab4 start.cpu.regs start.data⟩, start.data⟩
  change RV32Memory.run fetch Frame.sampleRam 7 ⟨⟨0x60066a9e, start.cpu.regs⟩, start.data⟩ = some caller at ran
  rw [← pc] at ran
  have args : ChainEntry.Args caller := by
    refine ⟨rfl, stack, rfl, rfl, base, rfl, ?_, ?_⟩
    · change RV32Word.load start.data (start.cpu.regs 2 + 72) = 15
      rw [stack, stop]
    · change Frame.Represents start.data (LaneResume.snapshot start.data)
      rw [LaneResume.recover rep]; exact rep
  obtain ⟨steps, final, traced, exit, ptr, top, represented, value, saved, high⟩ := chain args
  refine ⟨_, final, (mapped_append (lift_mapped ran rom) steps).trans traced, ?_, top, ptr, ?_, saved, high⟩
  · rw [exit, show caller.cpu.regs 1 = 0x60066ab4 by rfl]; decide
  change LaneResume.snapshot final.data = ChainEntry.remaining (LaneResume.snapshot start.data) 0 at value
  rw [value, LaneResume.recover rep] at represented
  exact represented

end LeanKey.Machine.WotsRepeat

#print axioms LeanKey.Machine.WotsRepeat.invoke
