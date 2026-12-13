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

def dst := Region.mk' 3240 648 (by decide) (by decide)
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

theorem above {caller : Frame.Regs} (position : SpongeFrame.sp caller = 0x611fff30)
    (data : RV32Memory.Bytes) (addr : UInt32) (high : 0x611fff80 ≤ addr) :
    SpongeClear.cleared caller data addr = data addr := by
  rw [SpongeClear.cleared, SealRange.erase, ite_eq_right (fun h =>
    UInt32.not_lt.mpr high (UInt32.lt_trans (show addr < 1627390152 from h.2) (by decide)))]
  unfold SpongeFrame.saved
  rw [position]
  simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))) only
    [UInt32.reduceAdd, RV32Word.store_other]

end LeanKey.Machine.LeafSeed
#print axioms LeanKey.Machine.LeafSeed.space
#print axioms LeanKey.Machine.LeafSeed.region
#print axioms LeanKey.Machine.LeafSeed.above
