import verification.RV32RhoSweep

set_option autoImplicit false

namespace LeanKey.Machine.PiBound

open LeanNative LeanKey.Fast RoundsStack

theorem sweepResult (index : RhoPointers.Lane) (top : UInt32)
    (initial : RV32Memory.Machine) (count : Nat) (fits : count ≤ 87) :
    RV32Word.load (RhoSweep.result index top initial count).data (top + 24) =
      RV32Word.load initial.data (top + 24) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    let i : Fin 87 := ⟨count, fits⟩
    unfold RhoSweep.result RhoSweep.update RhoLayout.slot
    split
    · rename_i spill
      obtain ⟨lo, hi, _⟩ := (RhoLayout.layout i).2 spill
      let offset := (RhoLayout.pos (count + 1)).toUInt32
      have exactPos : offset.toNat = RhoLayout.pos (i.val + 1) := by
        change RhoLayout.pos (i.val + 1) % 4294967296 = _
        exact Nat.mod_eq_of_lt (by omega)
      have small : offset ≤ 428 := by
        rw [UInt32.le_iff_toNat_le, exactPos]
        change RhoLayout.pos (i.val + 1) ≤ 428
        omega
      refine (XorFrame.load_other _ top offset 24 _ ?_).trans (ih (Nat.le_of_succ_le fits))
      intro left right
      exact Ne.symm (ByteLayout.apart (other := 24) small (show 24 + 4 ≤ offset.toNat by omega) right left)
    · exact ih (Nat.le_of_succ_le fits)

end LeanKey.Machine.PiBound

#print axioms LeanKey.Machine.PiBound.sweepResult
