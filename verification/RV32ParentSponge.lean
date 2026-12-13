import verification.RV32ParentHash

set_option autoImplicit false

namespace LeanKey.Machine.ParentSponge

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast ParentHash

def localRam (addr : UInt32) := decide (Wipe.base ≤ addr ∧ addr < LevelsEntry.top)

structure Entry (dst : Region) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = SpongeFrame.entry
  sp : mid.cpu.regs 2 = LevelsEntry.top
  tag : mid.cpu.regs 10 = 1
  src : mid.cpu.regs 11 = 700
  len : mid.cpu.regs 12 = 76
  target : mid.cpu.regs 13 = dst.off
  count : mid.cpu.regs 14 = dst.len
  base : mid.cpu.regs 15 = Wipe.base
  size : dst.len = 18
  rep : Frame.Represents mid.data buf

theorem run {fetch rom : Fetch} (code : FirstBlock.Code fetch) (short : Short fetch rom)
    (pop : SpongeReturn.Code fetch) (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {dst : Region} {buf : Buf} {mid : Machine} (entry : Entry dst buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = mid.cpu.regs 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
      final.cpu.regs 2 = mid.cpu.regs 2 ∧ SpongeReturn.Restored final.cpu.regs mid.cpu.regs ∧
      Frame.Represents final.data (sponge 1 ShortAbsorb.Profile.parent.src dst buf) ∧
      ∀ addr, LevelsEntry.top ≤ addr → final.data addr = mid.data addr := by
  have position : SpongeFrame.sp mid.cpu.regs = 0x611fff20 := by rw [SpongeFrame.sp, entry.sp]; rfl
  have permits : Wipe.Permits localRam := by
    intro addr lo hi; exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  have access : SpongeFrame.Accessible localRam mid.cpu.regs := by
    unfold SpongeFrame.Accessible; rw [position]; decide +kernel
  have apart : SpongeFrame.Separate mid.cpu.regs := by
    intro off _ small
    rw [position, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 80 at small
    simp only [Wipe.limit, UInt32.reduceToNat]; omega
  obtain ⟨last, clear, fresh, output⟩ := SpongeClear.refines code.clear _ permits
    mid.cpu.regs mid.data access apart _ entry.rep entry.base
  rw [← entry.pc] at clear
  obtain ⟨live, body, args, kept⟩ := ShortAbsorb.enter code.gate code.short _ _ _
    mid.cpu.regs last _ clear ShortAbsorb.Profile.parent.src 1 (by decide) entry.tag entry.src entry.len fresh
  have wide := run_widen (b := Frame.sampleRam) (by
    intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩) body
  obtain ⟨stack, _, _, _, _, _, _, offset, count⟩ := kept
  obtain ⟨cost, out, executed, done⟩ := short (buf := buf) entry.size
    (origin := ⟨⟨0x600640ee, live⟩, SpongeClear.cleared mid.cpu.regs mid.data⟩)
    ⟨rfl, args, output, stack.trans position, offset.trans entry.target, count.trans entry.count⟩
  have available : SpongeFrame.Accessible Frame.sampleRam mid.cpu.regs := by
    unfold SpongeFrame.Accessible; rw [position]; decide +kernel
  obtain ⟨final, tail, pc, base, sp, rep, abi, same⟩ := SpongeScope.restore pop space.2 region.2.2.2
    protectedBytes (show SqueezeEntry.sp layoutRegs = SpongeFrame.sp mid.cpu.regs from position.symm)
    apart available rfl executed done
  refine ⟨_, final, (mapped_append (lift_mapped wide rom) _).trans tail, pc, base, sp, abi, rep, ?_⟩
  intro addr high
  have outside : inner addr = false := decide_eq_false (fun h =>
    UInt32.not_lt.mpr high (UInt32.lt_trans h.2 (by decide)))
  exact (same addr outside).trans (run_frame body addr (decide_eq_false (fun h => UInt32.not_lt.mpr high h.2)))

end LeanKey.Machine.ParentSponge

#print axioms LeanKey.Machine.ParentSponge.run
