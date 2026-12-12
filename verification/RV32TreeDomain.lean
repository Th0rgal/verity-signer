import Spec.Fast.Index
import verification.RV32AddressEntry
import verification.RV32TreeStore

set_option autoImplicit false

namespace LeanKey.Machine.TreeDomain

open LeanNative LeanKey.Fast _root_.Spec.Fast

def Fits (tree : UInt32) : Prop := tree.toNat < 2 ^ 24

theorem source_trees (input : Buf) :
    Fits 0 ∧ Fits (indexF input >>> 5) ∧ Fits ((indexF input >>> 5) >>> 5) := by
  have limit := index_bound input
  simp only [Fits, UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.shiftRight_eq_div_pow]
  change 0 < 16777216 ∧ (indexF input).toNat / 32 < 16777216 ∧
    (indexF input).toNat / 32 / 32 < 16777216
  refine ⟨by decide, ?_, ?_⟩ <;> omega

theorem high_zero (tree : UInt32) (fits : Fits tree) : (tree >>> 24).toUInt8 = 0 := by
  have zero : tree >>> 24 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt fits
  rw [zero]; rfl

theorem pair (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input)
    (tree : UInt32) (fits : Fits tree) :
    Frame.Represents (TreeStore.written data tree)
      (put32 (put32 input 719 0) 723 tree) := by
  unfold put32 TreeStore.written
  rw [high_zero tree fits]
  dsimp only
  repeat' apply Frame.store_byte _ _ _ (by decide)
  exact rep

open LeanNative.RV32Leaf in
theorem refines {fetch : Fetch} (loaded : Loaded fetch TreeStore.entry TreeStore.image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (allowed : RV32Memory.Writable) (ptr : regs 8 = Wipe.base)
    (permits : Wipe.Permits allowed) (input : Buf) (rep : Frame.Represents data input)
    (fits : Fits (regs 20)) :
    ∃ final, RV32Memory.run fetch allowed 34 ⟨⟨TreeStore.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = 0x60065d72 ∧ Preserved regs final.cpu.regs ∧ final.cpu.regs 8 = Wipe.base ∧
      Frame.Represents final.data (put32 (put32 input 719 0) 723 (regs 20)) := by
  obtain ⟨last, ran, stable, base⟩ := TreeStore.run loaded runtime regs data allowed ptr permits
  exact ⟨_, ran, rfl, stable, base, pair data input rep (regs 20) fits⟩

theorem out_of_domain (data : RV32Memory.Bytes) (input : Buf) :
    ¬ Frame.Represents (TreeStore.written data 0x01000000) (put32 (put32 input 719 0) 723 0x01000000) := by
  intro rep
  have wrong := rep 723 (by decide)
  change (0 : UInt8) = at_ (put32 (put32 input 719 0) 723 0x01000000) 723 at wrong
  suffices at_ (put32 (put32 input 719 0) 723 0x01000000) 723 ≠ 0 from this wrong.symm
  unfold put32
  rw [store_at _ _ _ (by decide), store_at _ _ _ (by decide), store_at _ _ _ (by decide),
    store_at _ _ _ (by decide)]
  simp only [UInt32.reduceAdd, UInt32.reduceToNat, Nat.reduceEqDiff, ↓reduceIte]
  decide +kernel

end LeanKey.Machine.TreeDomain

#print axioms LeanKey.Machine.TreeDomain.source_trees
#print axioms LeanKey.Machine.TreeDomain.pair
#print axioms LeanKey.Machine.TreeDomain.refines
#print axioms LeanKey.Machine.TreeDomain.out_of_domain
