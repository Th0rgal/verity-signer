import verification.RV32LeafValues
import verification.RV32LeafDigest
import verification.RV32LeafPublicCopy

set_option autoImplicit false

namespace LeanKey.Machine.LeafBody

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LeafIndex LeafCalls

def input (index : UInt32) (buf : Buf) :=
  copy (address (wotsValues buf 2 0 index false) 2 0 1 index 0 0) 700 3200 40

theorem enter {fetch : Fetch} (code : LeafFinal.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {index : UInt32} (active : index < 1024)
    {buf : Buf} {mid : Machine} (pc : mid.cpu.pc = 0x6006a2e2) (base : mid.cpu.regs 10 = Wipe.base)
    (context : Live index mid.cpu.regs) (rep : Frame.Represents mid.data (wotsValues buf 2 0 index false))
    (saved : RV32Word.load mid.data (0x611fff80 + 8) = 0xffff0011) :
    ∃ caller, RV32Memory.run fetch Frame.sampleRam 1303 mid = some caller ∧
      LeafRequest.Entered (dst index active) caller ∧ caller.cpu.regs 1 = 0x6006a814 ∧
      Live index caller.cpu.regs ∧ LaneResume.snapshot caller.data = input index buf ∧ Above mid.data caller.data := by
  have setup := ThirdAddress.run code.third Frame.sampleRam mid.cpu.regs mid.data
  rw [← pc] at setup
  let prior : Machine := ⟨⟨KeygenInit.target, ThirdAddress.registers mid.cpu.regs⟩, mid.data⟩
  have live : Live index prior.cpu.regs := by
    obtain ⟨stack, ptr, count, tree, layer, dest, seeds, chunk, leaf, addr, limit⟩ := context
    exact ⟨stack, ptr, count, tree, layer, dest, seeds, chunk, leaf, addr, limit⟩
  obtain ⟨last, data, body, kept, output, high⟩ := LeafAddress.invoke code.address layout
    (prior := prior) (link := 0x6006a2f6) (kind := 1) live rfl rep rfl
    ⟨base, context.layer, context.tree, rfl, context.leaf, rfl, rfl⟩
  obtain ⟨next, mem, copyRun, ptr, _, stable, arena, above, sum⟩ := LeafPublicCopy.run code.copy runtime
    Frame.stack_witness.2.2.1 last kept.ptr kept.base (by rw [kept.stack]; decide) data _ output
  have nextLive : Live index next := by
    apply LeafAddress.live kept
    intro reg keep
    apply stable <;> intro eq <;> subst reg <;> revert keep <;> decide
  have check := sum (by rw [kept.stack]; unfold LeafPublicCopy.StackAbove; decide +kernel)
  rw [kept.stack, slot high, show prior.data = mid.data from rfl, saved, kept.dst] at check
  have hashCall := LeafHashCall.run code.hash Frame.sampleRam next mem (by
    rw [check, nextLive.limit]; exact guard active)
  have addressed := (RV32Memory.run_append setup 564).trans body
  have copied := (RV32Memory.run_append addressed 722).trans copyRun
  have ran := (RV32Memory.run_append copied 9).trans hashCall
  refine ⟨_, ran, ⟨rfl, rfl, nextLive.chunk, rfl, ?_, ?_, ptr, ?_, nextLive.stack, ?_⟩,
    rfl, ?_, LaneResume.recover arena, high.trans ?_⟩
  · rw [dst, Region.off_mk']; exact nextLive.dst
  · rw [dst, Region.len_mk']; rfl
  · rw [dst, Region.len_mk']
  · change Frame.Represents mem (LaneResume.snapshot mem); rw [LaneResume.recover arena]; exact arena
  · obtain ⟨sp, addr, count, tree, layer, dest, seed, chunk, leaf, bias, limit⟩ := nextLive
    exact ⟨sp, addr, count, tree, layer, dest, seed, chunk, leaf, bias, limit⟩
  · exact fun addr bound => above addr (UInt32.le_trans (by decide) bound)

def Digest (fetch rom : Fetch) :=
  ∀ {region : Region} {caller : Machine}, LeafRequest.Entered region caller →
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps caller = some final ∧
      LeafDigest.Returned region caller final

theorem run {fetch rom : Fetch} (code : LeavesEntry.Code fetch) (seed : LeafSeed.Code fetch)
    (short : LeafExpand.Short fetch rom) (pop : SpongeReturn.Code fetch)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    (call : SecondAddress.Code fetch) (invoke : WotsChains.Code fetch) {regs : Frame.Regs}
    (layout : regs 2 = 0x611ffff0) (chains : LeafValues.Chains fetch rom regs)
    (finalCode : LeafFinal.Code fetch) (digest : Digest fetch rom) : LeavesLoop.Body fetch rom := by
  intro index buf mid active ready
  obtain ⟨_, out, expanded, pc, base, context, rep, same⟩ := LeafValues.run code seed short pop
    protectedBytes call invoke layout chains ready
  obtain ⟨caller, setup, entry, link, live, value, high⟩ := enter finalCode seed.block.clear.runtime layout active
    pc base context rep ((slot same).trans ready.slot)
  obtain ⟨steps, final, body, done⟩ := digest entry
  have prior := (mapped_append expanded 1303).trans (lift_mapped setup rom)
  refine ⟨_, final, (mapped_append prior steps).trans body, ?_, done.base,
    restored live done.stack done.abi, ?_, same.trans (high.trans done.high)⟩
  · rw [done.pc, link]; rfl
  · change Frame.Represents final.data (hashAt (input index buf) 3200 688 (offset index))
    rw [hash _ active, ← value]
    have result := done.rep
    rw [done.digest] at result
    exact result

end LeanKey.Machine.LeafBody

#print axioms LeanKey.Machine.LeafBody.enter
#print axioms LeanKey.Machine.LeafBody.run
