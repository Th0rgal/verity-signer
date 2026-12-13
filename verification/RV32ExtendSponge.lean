import verification.RV32LevelsAll
import verification.RV32ExtendCall

set_option autoImplicit false

namespace LeanKey.Machine.ExtendSponge

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast KeygenKeep

def layout := Frame.sampleRegs 0x611ffff0

def Short (fetch rom : Fetch) :=
  ∀ {profile : ShortAbsorb.Profile} {dst : Region} {buf : Buf} {origin : Machine}, 0 < dst.len →
    FirstLane.Entry profile layout dst buf origin →
    ∃ steps final, mappedRun fetch rom SpongeScope.inner steps origin = some final ∧
      SqueezeLoop.Exit (SqueezeEntry.sp layout) (sponge profile.tag profile.src dst buf) final

structure Entry (profile : ShortAbsorb.Profile) (dst : Region) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = SpongeFrame.entry
  sp : mid.cpu.regs 2 = top
  tag : mid.cpu.regs 10 = profile.tag.toUInt32
  src : mid.cpu.regs 11 = profile.src.off
  len : mid.cpu.regs 12 = profile.src.len
  target : mid.cpu.regs 13 = dst.off
  count : mid.cpu.regs 14 = dst.len
  base : mid.cpu.regs 15 = Wipe.base
  positive : 0 < dst.len
  rep : Frame.Represents mid.data buf

theorem run {fetch rom : Fetch} (code : FirstBlock.Code fetch) (short : Short fetch rom)
    (pop : SpongeReturn.Code fetch) (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {profile : ShortAbsorb.Profile} {dst : Region} {buf : Buf} {mid : Machine} (entry : Entry profile dst buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = mid.cpu.regs 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
      final.cpu.regs 2 = top ∧ SpongeReturn.Restored final.cpu.regs mid.cpu.regs ∧
      Frame.Represents final.data (sponge profile.tag profile.src dst buf) ∧ Above mid.data final.data := by
  have position : SpongeFrame.sp mid.cpu.regs = 0x611fff70 := by rw [SpongeFrame.sp, entry.sp]; rfl
  have access : SpongeFrame.Accessible Frame.sampleRam mid.cpu.regs := by
    unfold SpongeFrame.Accessible; rw [position]; decide +kernel
  have apart : SpongeFrame.Separate mid.cpu.regs := by
    intro off _ small
    rw [position, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 80 at small
    simp only [Wipe.limit, UInt32.reduceToNat]; omega
  obtain ⟨last, clear, fresh, output⟩ := SpongeClear.refines code.clear _ Frame.stack_witness.2.2.1
    mid.cpu.regs mid.data access apart _ entry.rep entry.base
  rw [← entry.pc] at clear
  obtain ⟨live, body, args, kept⟩ := ShortAbsorb.enter code.gate code.short _ _ _
    mid.cpu.regs last _ clear profile.src profile.tag.toUInt32 (by cases profile <;> decide)
    entry.tag entry.src entry.len fresh
  obtain ⟨stack, _, _, _, _, _, _, offset, count⟩ := kept
  obtain ⟨cost, out, executed, done⟩ := short (profile := profile) (buf := buf) entry.positive
    (origin := ⟨⟨0x600640ee, live⟩, SpongeClear.cleared mid.cpu.regs mid.data⟩)
    ⟨rfl, args, output, stack.trans position, offset.trans entry.target, count.trans entry.count⟩
  obtain ⟨final, tail, pc, base, sp, rep, abi, same⟩ := SpongeScope.restore pop
    (SpongeScope.witness layout rfl).2 SpongeScope.region.2.2.2 protectedBytes
    (show SqueezeEntry.sp layout = SpongeFrame.sp mid.cpu.regs from position.symm) apart access rfl executed done
  refine ⟨_, final, (mapped_append (lift_mapped body rom) _).trans tail, pc, base, sp.trans entry.sp, abi, rep, ?_⟩
  intro addr high
  have outside : SpongeScope.inner addr = false := decide_eq_false (fun h =>
    UInt32.not_lt.mpr high (UInt32.lt_trans h.2 (by decide)))
  exact (same addr outside).trans (KeygenKeep.sponge entry.sp mid.data addr high)

theorem addressRun {fetch : Fetch} (code : Address.Code fetch) {regs : Frame.Regs} {data : RV32Memory.Bytes}
    {buf : Buf} (stack : regs 2 = top) (ptr : regs 10 = Wipe.base) (tree : regs 12 = 0)
    (rep : Frame.Represents data buf) :
    ∃ last result, RV32Memory.run fetch Frame.sampleRam 564 ⟨⟨KeygenInit.target, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, last⟩, result⟩ ∧ Frame.ABI regs last ∧
      Frame.Represents result (address buf (regs 11) (regs 12) (regs 13) (regs 14) (regs 15) (regs 16)) ∧
      Above data result := by
  have access : AddressFrame.Accessible Frame.sampleRam regs := by
    unfold AddressFrame.Accessible AddressFrame.sp; rw [stack]; decide +kernel
  have apart : AddressFrame.Separate regs := by
    unfold AddressFrame.Separate AddressFrame.sp; rw [stack]; exact Address.stack_witness.2
  obtain ⟨last, result, ran, abi, output, high⟩ := Address.refines code _ Frame.stack_witness.2.2.1 regs data
    access apart buf rep ptr (by rw [tree]; exact (TreeDomain.source_trees buf).1)
  exact ⟨last, result, ran, abi, output, fun addr above =>
    (high addr (UInt32.le_trans (by decide) above)).trans (KeygenKeep.address stack data addr above)⟩

end LeanKey.Machine.ExtendSponge

#print axioms LeanKey.Machine.ExtendSponge.run
#print axioms LeanKey.Machine.ExtendSponge.addressRun
