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

def Args (caller : Frame.Regs) :=
  caller 1 = 0x6006a2c0 ∧ caller 10 = 31 ∧ caller 11 = KeygenSponge.src.off ∧
  caller 12 = KeygenSponge.src.len ∧ caller 13 = dst.off ∧ caller 14 = dst.len ∧
  caller 15 = Wipe.base ∧ caller 9 = Wipe.base ∧ caller 22 = 3240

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
  obtain ⟨_, _, caller, _, _, live, _⟩ := entered
  obtain ⟨last, data, ran, ptr, kept, stable, represented, above⟩ :=
    LeafCopy.run code.copies code.block.clear.runtime permits _ base _ _ rep
  have offset : last 22 = 3240 := by rw [kept, abi.2.2.2 22 (by decide), live]; rfl
  rw [← pc] at ran
  have step := (RV32Memory.run_append ran 8).trans (LeafCalls.SeedSponge.run code.call allowed last data)
  refine ⟨_, step, rfl, ⟨rfl, rfl, rfl, rfl, offset, rfl, ptr, ptr, offset⟩,
    (stable 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans top,
    represented, ?_, mid, witness, above⟩
  exact (congrArg afterCopy (LaneResume.recover represented)).trans (LeavesEntry.source input)

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x600640ee ∧ ShortAbsorb.Args final.cpu.regs ∧
  Frame.Represents final.data (zeroF (prepared input) 0) ∧
  ∃ prior, Entered regs input prior ∧ SpongeClear.Ready prior.cpu.regs final.cpu.regs ∧
    final.data = SpongeClear.cleared prior.cpu.regs prior.data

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
    prior.cpu.regs last _ ((RV32Memory.run_append ran 2438).trans clear) dom src len ready
  exact ⟨_, body, rfl, values, output, prior, witness, kept, rfl⟩

end LeanKey.Machine.LeafSeed

#print axioms LeanKey.Machine.LeafSeed.enter
#print axioms LeanKey.Machine.LeafSeed.advance
