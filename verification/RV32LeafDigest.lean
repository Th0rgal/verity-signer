import verification.RV32ResidualReturn
import verification.RV32LeafSqueeze

set_option autoImplicit false

namespace LeanKey.Machine.LeafDigest

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Returned (dst : Region) (caller final : Machine) : Prop where
  pc : final.cpu.pc = caller.cpu.regs 1 &&& 0xfffffffe
  base : final.cpu.regs 10 = Wipe.base
  rep : Frame.Represents final.data (LaneResume.snapshot final.data)
  stack : final.cpu.regs 2 = caller.cpu.regs 2
  abi : SpongeReturn.Restored final.cpu.regs caller.cpu.regs
  digest : LaneResume.snapshot final.data = sponge 1 LeafFinal.src dst (LaneResume.snapshot caller.data)
  high : ∀ addr, 0x611fff80 ≤ addr → final.data addr = caller.data addr

theorem advance {fetch rom : Fetch} (code : ResidualReturn.Code fetch)
    (call : Loaded fetch RoundsCall.entry RoundsCall.image) (squeeze : SqueezeFull.Code fetch rom)
    (pop : SpongeReturn.Code fetch) (space : FullBlock.Space rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {dst : Region} {caller origin : Machine}
    (reached : FullBlocks.Reached dst caller origin) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps origin = some final ∧ Returned dst caller final := by
  obtain ⟨tail, entered, entry, eq, saved⟩ := reached
  have position : SpongeFrame.sp caller.cpu.regs = 0x611fff30 := by
    rw [SpongeFrame.sp, entered.stack]; rfl
  obtain ⟨cost, mid, ran, linked⟩ := ResidualReturn.advance code call squeeze.restart entry
  have same (addr) (outside : LeafSeed.inner addr = false) :=
    (mappedRun_frame ran addr outside).trans (saved addr outside)
  obtain ⟨steps, final, body, done, keep⟩ := LeafSqueeze.fromFrame squeeze pop space protectedBytes
    (caller := caller) (tail := tail) position entered.size linked
    (fun off lo hi => same _ (LeafSeed.space.2 off lo hi))
  have digest := LaneResume.recover done.rep
  rw [LeafSqueeze.output, eq] at digest
  have full := (mapped_append (mappedRun_widen LeafSeed.region.2.2.2 protectedBytes ran) _).trans body
  refine ⟨_, final, full, done.pc, done.base, ?_, done.stack, done.abi, digest, ?_⟩
  · rw [LaneResume.recover done.rep]; exact done.rep
  · intro addr high
    have outside : LeafSeed.inner addr = false := decide_eq_false (fun h =>
      UInt32.not_lt.mpr high (UInt32.lt_trans h.2 (by decide)))
    rw [keep addr outside, same addr outside, LeafSeed.above position _ addr high]

theorem run {fetch rom : Fetch} (clear : SpongeClear.Code fetch) (gate : WholeCall.Code fetch)
    (invoke : WholeCall.Invoke fetch) (blocks : FullBlocks.Code fetch rom) (residual : ResidualReturn.Code fetch)
    (call : Loaded fetch RoundsCall.entry RoundsCall.image) (squeeze : SqueezeFull.Code fetch rom)
    (pop : SpongeReturn.Code fetch) (space : FullBlock.Space rom)
    (protectedBytes : ∀ a, rom a ≠ none → Frame.sampleRam a = false)
    {dst caller} (entry : LeafRequest.Entered dst caller) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps caller = some final ∧ Returned dst caller final := by
  obtain ⟨first,setup,ready⟩ := WholeCall.enter clear gate invoke entry
  obtain ⟨cost,mid,body,reached⟩ := FullBlocks.first blocks space ready
  obtain ⟨steps,final,tail,done⟩ := advance residual call squeeze pop space protectedBytes reached
  have prefixRun := (mapped_append (lift_mapped setup rom) cost).trans
    (mappedRun_widen LeafSeed.region.2.2.2 protectedBytes body)
  exact ⟨_,final,(mapped_append prefixRun steps).trans tail,done⟩

end LeanKey.Machine.LeafDigest

#print axioms LeanKey.Machine.LeafDigest.advance
#print axioms LeanKey.Machine.LeafDigest.run
