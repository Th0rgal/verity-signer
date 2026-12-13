import verification.RV32LeafExpand
import verification.RV32WotsEntry

set_option autoImplicit false

namespace LeanKey.Machine.LeafValues

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LeafIndex LeafCalls

def Chains (fetch rom : Fetch) (regs : Frame.Regs) :=
  ∀ {buf : Buf} {mid : Machine}, WotsEntry.Linked regs buf mid →
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      WotsEntry.Returned regs buf mid final

def prepared (index : UInt32) (buf : Buf) := address (LeafExpand.expanded index buf) 2 0 0 index 0 0

theorem enter {fetch : Fetch} (call : SecondAddress.Code fetch) (code : Address.Code fetch)
    (chains : WotsChains.Code fetch) {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0)
    {index : UInt32} {buf : Buf} {mid : Machine} (pc : mid.cpu.pc = 0x6006a2c0)
    (base : mid.cpu.regs 10 = Wipe.base) (context : Live index mid.cpu.regs)
    (rep : Frame.Represents mid.data (LeafExpand.expanded index buf)) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 577 mid = some final ∧
      WotsEntry.Linked regs (prepared index buf) final ∧ Live index final.cpu.regs ∧ Above mid.data final.data := by
  have setup := SecondAddress.run call Frame.sampleRam mid.cpu.regs mid.data
  rw [← pc] at setup
  let prior : Machine := ⟨⟨KeygenInit.target, SecondAddress.registers mid.cpu.regs⟩, mid.data⟩
  have live : Live index prior.cpu.regs := by
    obtain ⟨stack, ptr, count, tree, layer, dst, seeds, chunk, leaf, addr, limit⟩ := context
    exact ⟨stack, ptr, count, tree, layer, dst, seeds, chunk, leaf, addr, limit⟩
  obtain ⟨last, data, body, kept, output, high⟩ := LeafAddress.invoke code layout
    (prior := prior) (link := 0x6006a2d4) (kind := 0) live rfl rep rfl
    ⟨base, context.layer, context.tree, rfl, context.leaf, rfl, rfl⟩
  have addressed := (RV32Memory.run_append setup 564).trans body
  have ran := (RV32Memory.run_append addressed 5).trans (WotsChains.run chains Frame.sampleRam last data)
  refine ⟨_, ran, ⟨rfl, rfl, kept.ptr, rfl, rfl, kept.stack.trans (LeavesAll.position layout).symm, output⟩, ?_, high⟩
  obtain ⟨stack, ptr, count, tree, layer, dst, seeds, chunk, leaf, addr, limit⟩ := kept
  exact ⟨stack, ptr, count, tree, layer, dst, seeds, chunk, leaf, addr, limit⟩

theorem values (index : UInt32) (buf : Buf) : wotsValues buf 2 0 index false =
    wotsChains (prepared index buf) false 0 := by
  unfold wotsValues shakeAt hashWork
  dsimp only
  rw [dite_eq_left (by decide)]
  rfl

theorem run {fetch rom : Fetch} (code : LeavesEntry.Code fetch) (seed : LeafSeed.Code fetch)
    (short : LeafExpand.Short fetch rom) (pop : SpongeReturn.Code fetch)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    (call : SecondAddress.Code fetch) (invoke : WotsChains.Code fetch) {regs : Frame.Regs}
    (layout : regs 2 = 0x611ffff0) (chains : Chains fetch rom regs) {index buf mid} (ready : Ready index buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = 0x6006a2e2 ∧ final.cpu.regs 10 = Wipe.base ∧ Live index final.cpu.regs ∧
      Frame.Represents final.data (wotsValues buf 2 0 index false) ∧ Above mid.data final.data := by
  obtain ⟨_, out, expanded, pc, base, context, rep, same⟩ := LeafExpand.run code.addressCall seed short pop
    protectedBytes layout ready
  obtain ⟨start, setup, linked, live, high⟩ := enter call code.addressBody invoke layout pc base context rep
  obtain ⟨steps, final, body, done⟩ := chains linked
  have prior := (mapped_append expanded 577).trans (lift_mapped setup rom)
  refine ⟨_, final, (mapped_append prior steps).trans body, done.pc, done.base,
    restored live done.stack done.restored, ?_, same.trans (high.trans done.high)⟩
  rw [values, ← done.value]; exact done.rep

end LeanKey.Machine.LeafValues

#print axioms LeanKey.Machine.LeafValues.enter
#print axioms LeanKey.Machine.LeafValues.values
#print axioms LeanKey.Machine.LeafValues.run
