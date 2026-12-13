import verification.RV32RoundKeep
import verification.RV32RhoSweep

set_option autoImplicit false

namespace LeanKey.Machine.PiKeep

open LeanNative RhoLayout

theorem store (top offset value : UInt32) (data : RV32Memory.Bytes)
    (lo : 20 ≤ offset.toNat) (hi : offset.toNat ≤ 376) :
    RoundKeep.Kept top data (RV32Word.store data (top + offset) value) := by
  intro slot bound
  apply XorFrame.load_other
  rcases bound with small | ⟨large, limit⟩
  · intro i j
    exact Ne.symm (ByteLayout.apart (pos := offset) (other := slot)
      (show offset.toNat ≤ 428 by omega) (by omega) j i)
  · exact ByteLayout.apart (pos := slot) (other := offset) limit (by omega)

theorem sweep (index : RhoPointers.Lane) (top : UInt32) (initial : RV32Memory.Machine)
    (count : Nat) (fits : count ≤ 87) :
    RoundKeep.Kept top initial.data (RhoSweep.result index top initial count).data := by
  induction count with
  | zero => exact fun _ _ => rfl
  | succ count ih =>
    apply RoundKeep.trans (ih (Nat.le_of_succ_le fits))
    let mid := RhoSweep.result index top initial count
    change RoundKeep.Kept top mid.data (RhoFetch.saved mid.data top _ (slot (count + 1)))
    unfold slot
    split
    · rename_i spill
      obtain ⟨lo, hi, _⟩ := (layout (⟨count, fits⟩ : Fin 87)).2 spill
      apply store
      all_goals simp only [Nat.toUInt32, UInt32.toNat_ofNat']
      all_goals change 36 ≤ pos (count + 1) at lo
      all_goals change pos (count + 1) ≤ 364 at hi
      all_goals omega
    · exact fun _ _ => rfl

end LeanKey.Machine.PiKeep

#print axioms LeanKey.Machine.PiKeep.sweep
