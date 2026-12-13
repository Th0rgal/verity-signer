import verification.RV32AbsorbCall
import verification.RV32SpongeClear

set_option autoImplicit false

namespace LeanKey.Machine.ShortAbsorb

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

inductive Profile where
  | shake
  | chain
  | parent

def Profile.src : Profile → Region
  | .shake => KeygenSponge.src
  | .chain => inR wotsRegion (by decide)
  | .parent => Region.mk' 700 76 (by decide) (by decide)

def Profile.tag : Profile → UInt8
  | .shake => 31
  | .chain => 1
  | .parent => 1

theorem Profile.offset (profile : Profile) : profile.src.off = 700 := by cases profile <;> rfl

theorem Profile.fullHead (profile : Profile) : 8 ≤ profile.src.len := by cases profile <;> decide

theorem source (region : Region) (dom : UInt8) (input : Buf) (small : region.len < 136) :
    absorbF region dom input 0 = permute (xorLanes region dom true 0 input 0) := by
  rw [absorbF, dite_eq_right]
  intro whole
  exact UInt32.not_le.mpr small (by simpa using whole.2)

def ArgsFor (regs : Frame.Regs) (region : Region) (tag : UInt32) : Prop :=
  regs 1 = 0x600657e0 ∧ regs 10 = region.off ∧ regs 11 = region.len ∧
  regs 12 = tag ∧ regs 13 = 1 ∧ regs 14 = 0 ∧ regs 15 = Wipe.base ∧ regs 16 = 0

abbrev Args (regs : Frame.Regs) := ArgsFor regs KeygenSponge.src 31

theorem enter {fetch : Fetch} (gate : Loaded fetch AbsorbCall.entry AbsorbCall.test)
    (call : Loaded fetch AbsorbCall.short AbsorbCall.image) (allowed : RV32Memory.Writable)
    (start : RV32Memory.Machine) (steps : Nat) (before regs : Frame.Regs) (data : RV32Memory.Bytes)
    (ran : RV32Memory.run fetch allowed steps start = some ⟨⟨0x6006577a, regs⟩, data⟩)
    (region : Region) (tag : UInt32) (short : region.len < 136)
    (dom : before 10 = tag) (src : before 11 = region.off)
    (len : before 12 = region.len) (ready : SpongeClear.Ready before regs) :
    ∃ last, RV32Memory.run fetch allowed (steps + 12) start = some ⟨⟨0x600640ee, last⟩, data⟩ ∧
      ArgsFor last region tag ∧ SpongeClear.Ready before last := by
  obtain ⟨stack, gp, tp, ptr, domain, offset, size, dst, count⟩ := ready
  have small : regs 22 < 136 := by rw [size, len]; exact short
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
#print axioms LeanKey.Machine.ShortAbsorb.Profile.offset
#print axioms LeanKey.Machine.ShortAbsorb.Profile.fullHead
#print axioms LeanKey.Machine.ShortAbsorb.enter
