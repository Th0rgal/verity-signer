import verification.RV32ResidualReturn
import verification.RV32LeafSqueeze

set_option autoImplicit false

namespace LeanKey.Machine.LeafDigest

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Returned (regs : Frame.Regs) (input : Buf) (final : Machine) : Prop :=
  final.cpu.pc = 0x6006a814 ∧ final.cpu.regs 10 = Wipe.base ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  LeafFinal.afterHash (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ caller, LeafFinal.Entered regs input caller ∧ final.cpu.regs 2 = caller.cpu.regs 2 ∧
    SpongeReturn.Restored final.cpu.regs caller.cpu.regs ∧
    LaneResume.snapshot final.data = sponge 1 LeafFinal.src LeafFinal.dst (LaneResume.snapshot caller.data) ∧
    ∀ addr, 0x611fff80 ≤ addr → final.data addr = caller.data addr

theorem advance {fetch rom : Fetch} (code : ResidualReturn.Code fetch)
    (call : Loaded fetch RoundsCall.entry RoundsCall.image) (squeeze : SqueezeFull.Code fetch rom)
    (pop : SpongeReturn.Code fetch) (space : FullBlock.Space rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {regs : Frame.Regs} (top : regs 2 = 0x611ffff0) {input : Buf} {origin : Machine}
    (reached : FullBlocks.Reached regs input origin) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps origin = some final ∧ Returned regs input final := by
  obtain ⟨caller, tail, entered, entry, eq, saved⟩ := reached
  have position : SpongeFrame.sp caller.cpu.regs = 0x611fff30 := by
    simp [SpongeFrame.sp, entered.2.2.1, LeavesEntry.sp, Address.caller, KeygenFrame.pushed,
      KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  obtain ⟨cost, mid, ran, linked⟩ := ResidualReturn.advance code call squeeze.restart entry
  have same (addr) (outside : LeafSeed.inner addr = false) :=
    (mappedRun_frame ran addr outside).trans (saved addr outside)
  obtain ⟨steps, final, body, done, keep⟩ := LeafSqueeze.fromFrame squeeze pop space protectedBytes
    (caller := caller) (tail := tail) position entered.2.1.1 linked
    (fun off lo hi => same _ (LeafSeed.space.2 off lo hi))
  have digest := LaneResume.recover done.rep
  rw [LeafSqueeze.output, eq] at digest
  have full := (mapped_append (mappedRun_widen LeafSeed.region.2.2.2 protectedBytes ran) _).trans body
  refine ⟨_, final, full, done.pc, done.base, ?_, ?_, caller, entered, done.stack, done.abi, digest, ?_⟩
  · rw [LaneResume.recover done.rep]; exact done.rep
  · rw [digest]; exact entered.2.2.2.2.1
  · intro addr high
    have outside : LeafSeed.inner addr = false := decide_eq_false (fun h =>
      UInt32.not_lt.mpr high (UInt32.lt_trans h.2 (by decide)))
    rw [keep addr outside, same addr outside, LeafSeed.above position _ addr high]

end LeanKey.Machine.LeafDigest

#print axioms LeanKey.Machine.LeafDigest.advance
