import verification.RV32ChainEntry
import verification.RV32ChainWord
import verification.RV32ChainCall

set_option autoImplicit false

namespace LeanKey.Machine.ChainHash

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def src := inR wotsRegion (by decide)
def dst := valR wotsRegion (by decide)

def AtSponge (regs : Frame.Regs) (input : Buf) (index : UInt32) (final : Machine) :=
  final.cpu.pc = 0x60064dd6 ∧ final.cpu.regs 1 = 0x60065a38 ∧
  final.cpu.regs 10 = 1 ∧ final.cpu.regs 11 = src.off ∧ final.cpu.regs 12 = src.len ∧
  final.cpu.regs 13 = dst.off ∧ final.cpu.regs 14 = dst.len ∧ final.cpu.regs 15 = Wipe.base ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  ChainEntry.remaining (sponge 1 src dst (LaneResume.snapshot final.data)) (index + 1) = keygenF input ∧
  ∃ prior caller, ChainEntry.Ready regs input index prior ∧ WotsWindow.Ready regs input caller ∧
    ChainEntry.Live caller.cpu.regs final.cpu.regs index ∧
    ChainFrame.Intact 0x611ffed0 caller.cpu.regs prior.data ∧
    (∀ addr, 0x611fff00 ≤ addr → prior.data addr = caller.data addr) ∧
    (∀ addr, Wipe.limit ≤ addr → final.data addr = prior.data addr) ∧
    LaneResume.snapshot final.data = putBE (wordR wotsRegion (by decide)) index.toUInt64
      (LaneResume.snapshot prior.data) 0

theorem invoke {fetch : Fetch} (word : ChainWord.Code fetch) (call : ChainCall.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {regs : Frame.Regs} {mid : Machine} {input : Buf}
    {index : UInt32} (ready : ChainEntry.Ready regs input index mid) (active : index < 15) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 51 mid = some final ∧ AtSponge regs input index final := by
  have witness := ready
  obtain ⟨pc, rep, source, caller, parent, live, intact, high⟩ := ready
  obtain ⟨stack, ptr, current, stop, dest, base, start, field, region, cmp1, cmp2, cmp3, kept⟩ := live
  obtain ⟨step, stored, above⟩ := ChainWord.run word runtime Frame.stack_witness.2.2.1 mid.cpu.regs mid.data
    ptr base start field region cmp1 cmp2 cmp3 (by rw [current]; exact active) _ rep
  rw [← pc] at step
  have enter := ChainCall.run call Frame.sampleRam (ChainWord.registers mid.cpu.regs)
    (ChainWord.written mid.data (mid.cpu.regs 9))
  refine ⟨_, (RV32Memory.run_append step 8).trans enter, rfl, rfl, rfl, start, rfl, dest, rfl, base,
    ?_, ?_, mid, caller, witness, parent, ?_, intact, high, above, ?_⟩
  · rw [LaneResume.recover stored]; exact stored
  · rw [LaneResume.recover stored, current]
    unfold ChainEntry.remaining at source
    rw [chainF, dite_eq_left active] at source
    exact source
  · exact ⟨stack, ptr, current, stop, dest, base, start, field, region, cmp1, cmp2, cmp3, kept⟩
  · rw [LaneResume.recover stored, current]

end LeanKey.Machine.ChainHash

#print axioms LeanKey.Machine.ChainHash.invoke
