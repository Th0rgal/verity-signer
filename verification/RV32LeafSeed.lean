import verification.RV32LeavesEntry
import verification.RV32LeafCopy
import verification.RV32LeafCalls

set_option autoImplicit false

namespace LeanKey.Machine.LeafSeed

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  copies : ∀ index : Fin 32, LeafCopy.Code fetch index
  call : LeafCalls.SeedSponge.Code fetch
  block : FirstBlock.Code fetch

def prepared (input : Buf) := copy (address (LeavesEntry.hashed input) 2 0 5 0 0 0) 400 740 32

def dst := Region.mk' 3240 648 (by decide) (by decide)

open LeavesEntry (afterCopy)

structure Live (caller : Frame.Regs) : Prop where
  tree : caller 19 = 0
  layer : caller 20 = 2
  dst : caller 21 = 28648
  chunk : caller 23 = 3200
  leaf : caller 25 = 0
  base : caller 26 = Wipe.base + 2047
  limit : caller 27 = 0xffff01a1

def Args (caller : Frame.Regs) :=
  caller 1 = 0x6006a2c0 ∧ caller 10 = 31 ∧ caller 11 = KeygenSponge.src.off ∧
  caller 12 = KeygenSponge.src.len ∧ caller 13 = dst.off ∧ caller 14 = dst.len ∧
  caller 15 = Wipe.base ∧ caller 9 = Wipe.base ∧ caller 22 = 3240 ∧ Live caller

def Entered (regs : Frame.Regs) (input : Buf) (mid : Machine) :=
  mid.cpu.pc = SpongeFrame.entry ∧ Args mid.cpu.regs ∧ mid.cpu.regs 2 = LeavesEntry.sp regs ∧
  Frame.Represents mid.data (prepared input) ∧ afterCopy (LaneResume.snapshot mid.data) = keygenF input ∧
  ∃ prior, LeavesEntry.Linked regs input prior ∧
    ∀ addr, Wipe.limit ≤ addr → mid.data addr = prior.data addr

theorem enter {fetch : Fetch} (code : Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} {input : Buf} {mid : Machine} (linked : LeavesEntry.Linked regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 584 mid = some final ∧ Entered regs input final := by
  have witness := linked
  obtain ⟨pc, top, base, rep, _, prior, entered, abi, _⟩ := linked
  obtain ⟨_, _, caller, args, _, live, _⟩ := entered
  obtain ⟨last, data, ran, ptr, kept, stable, represented, above⟩ :=
    LeafCopy.run code.copies code.block.clear.runtime permits _ base _ _ rep
  have offset : last 22 = 3240 := by rw [kept, abi.2.2.2 22 (by decide), live]; rfl
  rw [← pc] at ran
  have step := (RV32Memory.run_append ran 8).trans (LeafCalls.SeedSponge.run code.call allowed last data)
  have context : Live (LeafCalls.SeedSponge.registers last) := by
    obtain ⟨_, _, _, layer, tree, dst, _, idx⟩ := args
    have preserved := abi.2.2.2
    unfold Preserved at preserved
    unfold LeafCopy.Kept at stable
    constructor
    all_goals simp (disch := decide) [LeafCalls.SeedSponge.registers, stable, preserved,
      live, LeavesEntry.leafRegs, LeavesSetup.callRegisters, LeavesSetup.registers,
      LeavesFrame.pushed, layer, tree, dst, idx, Wipe.base]
  refine ⟨_, step, rfl, ⟨rfl, rfl, rfl, rfl, offset, rfl, ptr, ptr, offset, context⟩,
    (stable 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans top,
    represented, ?_, mid, witness, above⟩
  exact (congrArg afterCopy (LaneResume.recover represented)).trans (LeavesEntry.source input)

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x600640ee ∧ ShortAbsorb.Args final.cpu.regs ∧
  Frame.Represents final.data (zeroF (prepared input) 0) ∧
  ∃ prior, Entered regs input prior ∧ SpongeClear.Ready prior.cpu.regs final.cpu.regs ∧
    final.data = SpongeClear.cleared prior.cpu.regs prior.data ∧
    SpongeFrame.Accessible Frame.sampleRam prior.cpu.regs ∧ SpongeFrame.Separate prior.cpu.regs ∧
    SpongeFrame.sp prior.cpu.regs = 0x611fff30

theorem advance {fetch : Fetch} (code : Code fetch) {regs : Frame.Regs} (top : regs 2 = 0x611ffff0)
    {input : Buf} {mid : Machine} (linked : LeavesEntry.Linked regs input mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 3034 mid = some final ∧ Linked regs input final := by
  obtain ⟨prior, ran, entered⟩ := enter code Frame.stack_witness.2.2.1 linked
  have witness := entered
  obtain ⟨pc, args, position, rep, _⟩ := entered
  have stack : SpongeFrame.sp prior.cpu.regs = 0x611fff30 := by
    simp [SpongeFrame.sp, position, LeavesEntry.sp, Address.caller, KeygenFrame.pushed,
      KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  have access : SpongeFrame.Accessible Frame.sampleRam prior.cpu.regs := by
    unfold SpongeFrame.Accessible; rw [stack]; decide +kernel
  have apart : SpongeFrame.Separate prior.cpu.regs := by
    intro off _ small
    rw [stack, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 80 at small
    change 1627455488 ≤ (1629486896 + off.toNat) % 4294967296
    omega
  obtain ⟨_, dom, src, len, _, _, ptr, _⟩ := args
  obtain ⟨last, clear, ready, output⟩ := SpongeClear.refines code.block.clear _ Frame.stack_witness.2.2.1
    prior.cpu.regs prior.data access apart _ rep ptr
  rw [← pc] at clear
  obtain ⟨final, body, values, kept⟩ := ShortAbsorb.enter code.block.gate code.block.short _ _ _
    prior.cpu.regs last _ ((RV32Memory.run_append ran 2438).trans clear) KeygenSponge.src 31 (by decide) dom src len ready
  exact ⟨_, body, rfl, values, output, prior, witness, kept, rfl, access, apart, stack⟩

def layoutRegs := Frame.sampleRegs 0x611fffb0

def inner := SqueezeSpace.window 0x611ffe80

theorem space : SqueezeEntry.Stack inner layoutRegs ∧ SpongeScope.Outside inner (SqueezeEntry.sp layoutRegs) :=
  SpongeScope.layout layoutRegs _ rfl (.inr (.inl rfl))

theorem region : Wipe.Permits inner ∧ RhoTable.Protected inner ∧ IotaTable.Protected inner ∧
    ∀ addr, inner addr = true → Frame.sampleRam addr = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro addr lo hi; exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  · intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩

theorem project {regs : Frame.Regs} {input : Buf} {mid : Machine}
    (linked : Linked regs input mid) : FirstLane.Entry .shake layoutRegs dst (prepared input) mid := by
  obtain ⟨pc, args, rep, prior, entered, ready, _, _, _, position⟩ := linked
  obtain ⟨_, values, _⟩ := entered
  obtain ⟨stack, _, _, _, _, _, _, offset, size⟩ := ready
  refine ⟨pc, args, rep, ?_, offset.trans values.2.2.2.2.1, size.trans values.2.2.2.2.2.1⟩
  exact stack.trans position

def expanded (input : Buf) := sponge 31 KeygenSponge.src dst (prepared input)

def Returned (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x6006a2c0 ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 2 = LeavesEntry.sp regs ∧
  Frame.Represents final.data (expanded input) ∧ LeavesEntry.afterSeeds (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ prior, Entered regs input prior ∧ SpongeReturn.Restored final.cpu.regs prior.cpu.regs ∧
    ∀ addr, 0x611fff80 ≤ addr → final.data addr = prior.data addr

theorem above {caller : Frame.Regs} (position : SpongeFrame.sp caller = 0x611fff30)
    (data : RV32Memory.Bytes) (addr : UInt32) (high : 0x611fff80 ≤ addr) :
    SpongeClear.cleared caller data addr = data addr := by
  rw [SpongeClear.cleared, SealRange.erase, ite_eq_right (fun h =>
    UInt32.not_lt.mpr high (UInt32.lt_trans (show addr < 1627390152 from h.2) (by decide)))]
  unfold SpongeFrame.saved
  rw [position]
  simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))) only
    [UInt32.reduceAdd, RV32Word.store_other]

theorem resume {fetch rom : Fetch} (code : SpongeReturn.Code fetch)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {regs : Frame.Regs} {input : Buf} {origin last : Machine} {cost : Nat}
    (entry : Linked regs input origin) (ran : mappedRun fetch rom inner cost origin = some last)
    (done : SqueezeLoop.Exit (SqueezeEntry.sp layoutRegs) (expanded input) last) :
    ∃ final, mappedRun fetch rom Frame.sampleRam (cost + 16) origin = some final ∧ Returned regs input final := by
  obtain ⟨_, _, _, prior, entered, _, cleared, access, apart, position⟩ := entry
  have same : SqueezeEntry.sp layoutRegs = SpongeFrame.sp prior.cpu.regs := position.symm
  obtain ⟨final, body, pc, ptr, stack, rep, abi, frame⟩ := SpongeScope.restore code space.2 region.2.2.2
    protectedBytes same apart access cleared ran done
  refine ⟨final, body, ?_, ptr, stack.trans entered.2.2.1, rep, ?_, prior, entered, abi, ?_⟩
  · rw [pc, entered.2.1.1]; rfl
  · rw [LaneResume.recover rep]
    have source := entered.2.2.2.2.1
    rw [LaneResume.recover entered.2.2.2.1] at source
    rw [afterCopy, shakeAt, hashWork, dite_eq_left (by decide)] at source
    exact source
  · intro addr high
    have outside : inner addr = false := decide_eq_false (fun h =>
      UInt32.not_lt.mpr high (UInt32.lt_trans h.2 (by decide)))
    rw [frame addr outside, cleared, above position _ addr high]

end LeanKey.Machine.LeafSeed

#print axioms LeanKey.Machine.LeafSeed.enter
#print axioms LeanKey.Machine.LeafSeed.advance
#print axioms LeanKey.Machine.LeafSeed.space
#print axioms LeanKey.Machine.LeafSeed.region
#print axioms LeanKey.Machine.LeafSeed.project
#print axioms LeanKey.Machine.LeafSeed.resume
#print axioms LeanKey.Machine.LeafSeed.above
