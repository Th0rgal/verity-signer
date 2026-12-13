import verification.RV32LoopLive

set_option autoImplicit false

namespace LeanKey.Machine.LoopFrame

open LeanNative LeanKey.Fast

def Kept (top : UInt32) (before after : RV32Memory.Bytes) :=
  ∀ slot : UInt32, 124 ≤ slot → slot ≤ 172 →
    RV32Word.load after (top + slot) = RV32Word.load before (top + slot)

theorem trans {top : UInt32} {before mid after : RV32Memory.Bytes}
    (first : Kept top before mid) (second : Kept top mid after) : Kept top before after :=
  fun slot lo hi => (second slot lo hi).trans (first slot lo hi)

theorem separate {slot offset : UInt32} (lo : 124 ≤ slot) (hi : slot ≤ 172) (small : offset ≤ 120)
    (left right : Fin 4) : XorFrame.byteOffset slot left ≠ XorFrame.byteOffset offset right := by
  have convert (base : UInt32) (pos : Fin 4) :
      XorFrame.byteOffset base pos = base + UInt32.ofNat pos.val := by
    unfold XorFrame.byteOffset
    split
    · subst pos; exact (UInt32.add_zero base).symm
    · rfl
  rw [convert, convert]
  intro eq
  have same := congrArg UInt32.toNat eq
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at same
  change 124 ≤ slot.toNat at lo
  change slot.toNat ≤ 172 at hi
  change offset.toNat ≤ 120 at small
  change (slot.toNat + left.val % 4294967296) % 4294967296 =
    (offset.toNat + right.val % 4294967296) % 4294967296 at same
  omega

theorem start {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready profile top lane input mid) :
    Kept top mid.data (LoopRead.result top lane input mid).data := by
  intro slot lo hi
  have topEq := ready.2.2.1
  simp (disch := decide) only [LoopRead.result, LoopReadSlots.after, LoopReadSlots.before,
    LoopSweep.indices, List.foldl_cons, List.foldl_nil, LoopSweep.spill, LoopByte.site,
    LoopReadStart.saved, topEq, XorFrame.load_other _ _ _ _ _ (separate lo hi _)]

theorem inside {top : UInt32} {mid : RV32Memory.Machine} (stack : mid.cpu.regs 2 = top) :
    Kept top mid.data (LoopInside.result mid).data := by
  intro slot lo hi
  simp (disch := decide) [LoopInside.result, LoopInMiddle.saved, LoopInMiddle.afterThird,
    LoopInMiddle.afterSecond, LoopInFirst.registers, LoopInFirst.saved, stack,
    XorFrame.load_other _ _ _ _ _ (separate lo hi _)]

theorem outside {top : UInt32} {mid : RV32Memory.Machine} (stack : mid.cpu.regs 2 = top) :
    Kept top mid.data (LoopZero.saved mid.cpu.regs mid.data) := by
  intro slot lo hi
  simp (disch := decide) only [LoopZero.saved, stack, XorFrame.load_other _ _ _ _ _ (separate lo hi _)]

end LeanKey.Machine.LoopFrame

#print axioms LeanKey.Machine.LoopFrame.trans
#print axioms LeanKey.Machine.LoopFrame.separate
#print axioms LeanKey.Machine.LoopFrame.start
#print axioms LeanKey.Machine.LoopFrame.inside
#print axioms LeanKey.Machine.LoopFrame.outside
