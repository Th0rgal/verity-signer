import verification.RV32LeafAddress

set_option autoImplicit false
set_option maxRecDepth 3500

namespace LeanKey.Machine.LeafExpand

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LeafIndex

def prepared (index : UInt32) (buf : Buf) := copy (address buf 2 0 5 index 0 0) 400 740 32

structure Entered (index : UInt32) (buf : Buf) (mid caller : Machine) : Prop where
  pc : caller.cpu.pc = SpongeFrame.entry
  live : Live index caller.cpu.regs
  args : caller.cpu.regs 1 = 0x6006a2c0 ∧ caller.cpu.regs 10 = 31 ∧ caller.cpu.regs 11 = 700 ∧
    caller.cpu.regs 12 = 72 ∧ caller.cpu.regs 13 = 3240 ∧ caller.cpu.regs 14 = 648 ∧ caller.cpu.regs 15 = Wipe.base
  rep : Frame.Represents caller.data (prepared index buf)
  same : Above mid.data caller.data

theorem enter {fetch : Fetch} (call : LeavesSetup.CallCode fetch) (code : LeafSeed.Code fetch)
    {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {index buf mid} (ready : Ready index buf mid) :
    ∃ caller, RV32Memory.run fetch Frame.sampleRam 1156 mid = some caller ∧ Entered index buf mid caller := by
  have start := LeavesSetup.callRun call Frame.sampleRam mid.cpu.regs mid.data
  rw [← ready.pc] at start
  let prior : Machine := ⟨⟨KeygenInit.target, LeavesSetup.callRegisters mid.cpu.regs⟩, mid.data⟩
  have live : Live index prior.cpu.regs := by
    obtain ⟨stack, ptr, count, tree, layer, dst, seeds, chunk, leaf, base, limit⟩ := ready.live
    exact ⟨stack, ptr, count, tree, layer, dst, seeds, chunk, leaf, base, limit⟩
  obtain ⟨last, data, body, kept, output, high⟩ := LeafAddress.invoke code.block.keygen.address layout
    (prior := prior) (link := 0x60069ea6) (kind := 5) live rfl ready.rep rfl
    ⟨ready.arena, live.layer, live.tree, rfl, live.leaf, rfl, rfl⟩
  obtain ⟨next, mem, copyRun, ptr, seeds, stable, represented, above⟩ := LeafCopy.run code.copies
    code.block.clear.runtime Frame.stack_witness.2.2.1 last kept.ptr data _ output
  have addressed := (RV32Memory.run_append start 564).trans body
  have copied := (RV32Memory.run_append addressed 576).trans copyRun
  have ran := (RV32Memory.run_append copied 8).trans (LeafCalls.SeedSponge.run code.call Frame.sampleRam next mem)
  have context : Live index next := by
    apply LeafAddress.live kept
    intro reg keep
    apply stable <;> intro eq <;> subst reg <;> revert keep <;> decide
  refine ⟨_, ran, rfl, ?_, ⟨rfl, rfl, rfl, rfl, context.seeds, rfl, ptr⟩, represented, ?_⟩
  · obtain ⟨sp, base, count, tree, layer, dst, seed, chunk, leaf, addr, limit⟩ := context
    exact ⟨sp, base, count, tree, layer, dst, seed, chunk, leaf, addr, limit⟩
  · exact high.trans (fun addr bound => above addr (UInt32.le_trans (by decide) bound))

def Short (fetch rom : Fetch) :=
  ∀ {buf : Buf} {origin : Machine}, FirstLane.Entry .shake LeafSeed.layoutRegs LeafSeed.dst buf origin →
    ∃ steps final, mappedRun fetch rom LeafSeed.inner steps origin = some final ∧
      SqueezeLoop.Exit (SqueezeEntry.sp LeafSeed.layoutRegs) (sponge 31 KeygenSponge.src LeafSeed.dst buf) final

def expanded (index : UInt32) (buf : Buf) := sponge 31 KeygenSponge.src LeafSeed.dst (prepared index buf)

theorem run {fetch rom : Fetch} (call : LeavesSetup.CallCode fetch) (code : LeafSeed.Code fetch)
    (short : Short fetch rom) (pop : SpongeReturn.Code fetch)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {index buf mid} (ready : Ready index buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = 0x6006a2c0 ∧ final.cpu.regs 10 = Wipe.base ∧ Live index final.cpu.regs ∧
      Frame.Represents final.data (expanded index buf) ∧ Above mid.data final.data := by
  obtain ⟨prior, ran, entered⟩ := enter call code layout ready
  have stack : SpongeFrame.sp prior.cpu.regs = 0x611fff30 := by rw [SpongeFrame.sp, entered.live.stack]; rfl
  have access : SpongeFrame.Accessible Frame.sampleRam prior.cpu.regs := by
    unfold SpongeFrame.Accessible; rw [stack]; decide +kernel
  have apart : SpongeFrame.Separate prior.cpu.regs := by
    intro off _ small
    rw [stack, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 80 at small
    change 1627455488 ≤ (1629486896 + off.toNat) % 4294967296
    omega
  obtain ⟨link, dom, src, len, dst, size, ptr⟩ := entered.args
  obtain ⟨last, clear, fresh, output⟩ := SpongeClear.refines code.block.clear _ Frame.stack_witness.2.2.1
    prior.cpu.regs prior.data access apart _ entered.rep ptr
  rw [← entered.pc] at clear
  obtain ⟨live, body, values, kept⟩ := ShortAbsorb.enter code.block.gate code.block.short _ _ _
    prior.cpu.regs last _ ((RV32Memory.run_append ran 2438).trans clear) KeygenSponge.src 31 (by decide) dom src len fresh
  obtain ⟨sp, _, _, _, _, _, _, offset, count⟩ := kept
  obtain ⟨cost, out, executed, done⟩ := short (buf := prepared index buf)
    (origin := ⟨⟨0x600640ee, live⟩, SpongeClear.cleared prior.cpu.regs prior.data⟩)
    ⟨rfl, values, output, sp.trans stack, offset.trans dst, count.trans size⟩
  obtain ⟨final, tail, pc, base, frame, rep, abi, same⟩ := SpongeScope.restore pop LeafSeed.space.2
    LeafSeed.region.2.2.2 protectedBytes (show SqueezeEntry.sp LeafSeed.layoutRegs = SpongeFrame.sp prior.cpu.regs
      from stack.symm) apart access rfl executed done
  refine ⟨_, final, (mapped_append (lift_mapped body rom) _).trans tail, ?_, base,
    restored entered.live frame abi, rep, entered.same.trans ?_⟩
  · rw [pc, link]; rfl
  · intro addr high
    have outside : LeafSeed.inner addr = false := decide_eq_false (fun h =>
      UInt32.not_lt.mpr high (UInt32.lt_trans h.2 (by decide)))
    exact (same addr outside).trans (LeafSeed.above stack _ addr high)

end LeanKey.Machine.LeafExpand

#print axioms LeanKey.Machine.LeafExpand.enter
#print axioms LeanKey.Machine.LeafExpand.run
