import verification.RV32RhoSweep


set_option autoImplicit false

namespace LeanKey.Machine.PiPointer

open LeanNative LeanKey.Fast RoundsStack

theorem sweep (index : RhoPointers.Lane) (top : UInt32) (initial : RV32Memory.Machine)
    (count : Nat) (fits : count ≤ 87) :
    RV32Word.load (RhoSweep.result index top initial count).data (top + 376) =
      RV32Word.load initial.data (top + 376) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have apart : ∀ (i : Fin 87), RhoLayout.dst (i.val + 1) = 10 → ∀ left right : Fin 4,
        XorFrame.byteOffset 376 left ≠
          XorFrame.byteOffset (RhoLayout.pos (i.val + 1)).toUInt32 right := by decide +kernel
    unfold RhoSweep.result RhoSweep.update RhoLayout.slot
    split
    · rename_i spill
      exact (XorFrame.load_other _ _ _ _ _ (apart ⟨count, fits⟩ spill)).trans
        (ih (Nat.le_of_succ_le fits))
    exact ih (Nat.le_of_succ_le fits)

end LeanKey.Machine.PiPointer

#print axioms LeanKey.Machine.PiPointer.sweep
