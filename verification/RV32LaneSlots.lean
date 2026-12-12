import verification.RV32LanePack
import verification.RV32LaneSweep
import verification.RV32XorFrame

set_option autoImplicit false

namespace LeanKey.Machine.LanePack

open LeanNative LaneSweep

theorem values (data : RV32Memory.Bytes) (sp offset : UInt32) (input : Fast.Buf) (lane : UInt32)
    (first : RV32Word.load data (sp + 60) = (Spec.Fast.at_ input (8 * lane.toNat)).toUInt32) :
    Values (parts.foldl (write sp offset (fun k => Spec.Fast.at_ input (8 * lane.toNat + k.toNat)))
      data) sp input lane := by
  unfold Values
  simp only [parts, List.foldl_cons, List.foldl_nil, write, extra]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide +kernel) only [RV32Word.load_store, XorFrame.load_other, UInt32.reduceToNat]
  exact first

end LeanKey.Machine.LanePack

#print axioms LeanKey.Machine.LanePack.values
