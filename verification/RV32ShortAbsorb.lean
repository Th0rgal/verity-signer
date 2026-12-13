import verification.RV32AbsorbCall
import verification.RV32SpongeClear

set_option autoImplicit false

namespace LeanKey.Machine.ShortAbsorb

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

theorem source (region : Region) (dom : UInt8) (input : Buf) (small : region.len < 136) :
    absorbF region dom input 0 = permute (xorLanes region dom true 0 input 0) := by
  rw [absorbF, dite_eq_right]
  intro whole
  exact UInt32.not_le.mpr small (by simpa using whole.2)

def Args (regs : Frame.Regs) : Prop :=
  regs 1 = 0x600657e0 ∧ regs 10 = KeygenSponge.src.off ∧ regs 11 = KeygenSponge.src.len ∧
  regs 12 = 31 ∧ regs 13 = 1 ∧ regs 14 = 0 ∧ regs 15 = Wipe.base ∧ regs 16 = 0

theorem enter {fetch : Fetch} (gate : Loaded fetch AbsorbCall.entry AbsorbCall.test)
    (call : Loaded fetch AbsorbCall.short AbsorbCall.image) (allowed : RV32Memory.Writable)
    (start : RV32Memory.Machine) (steps : Nat) (before regs : Frame.Regs) (data : RV32Memory.Bytes)
    (ran : RV32Memory.run fetch allowed steps start = some ⟨⟨0x6006577a, regs⟩, data⟩)
    (dom : before 10 = 31) (src : before 11 = KeygenSponge.src.off)
    (len : before 12 = KeygenSponge.src.len) (ready : SpongeClear.Ready before regs) :
    ∃ last, RV32Memory.run fetch allowed (steps + 12) start = some ⟨⟨0x600640ee, last⟩, data⟩ ∧
      Args last ∧ SpongeClear.Ready before last := by
  obtain ⟨stack, gp, tp, ptr, domain, offset, size, dst, count⟩ := ready
  have small : regs 22 < 136 := by rw [size, len]; decide
  obtain ⟨last, jumped, link, input, length, suffix, finalBlock, base, arenaPtr, lane, kept⟩ :=
    AbsorbCall.run gate call regs small
  refine ⟨last, (RV32Memory.run_append ran 12).trans (RV32Memory.lift_run jumped allowed data),
    ⟨link, input.trans (offset.trans src), length.trans (size.trans len), suffix.trans (domain.trans dom),
      finalBlock, base, arenaPtr.trans ptr, lane⟩, ?_⟩
  exact ⟨(kept 2 (by decide)).trans stack, (kept 3 (by decide)).trans gp,
    (kept 4 (by decide)).trans tp, (kept 19 (by decide)).trans ptr,
    (kept 20 (by decide)).trans domain, (kept 21 (by decide)).trans offset,
    (kept 22 (by decide)).trans size, (kept 18 (by decide)).trans dst,
    (kept 24 (by decide)).trans count⟩

end LeanKey.Machine.ShortAbsorb

#print axioms LeanKey.Machine.ShortAbsorb.source
#print axioms LeanKey.Machine.ShortAbsorb.enter
