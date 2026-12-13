import verification.RV32LaneWrite

set_option autoImplicit false

namespace LeanKey.Machine.WriteLane

open LeanNative.RV32Leaf

def Code (fetch : Fetch) : Prop :=
  LaneWrite.Code fetch 0x600646ba 96 8 ∧ LaneWrite.Code fetch 0x600646d4 92 19 ∧
  LaneWrite.Code fetch 0x600646ee 88 20 ∧ LaneWrite.Code fetch 0x60064706 84 8 ∧
  LaneWrite.Code fetch 0x60064718 80 22 ∧ LaneWrite.Code fetch 0x6006472a 72 18 ∧
  LaneWrite.Code fetch 0x6006473c 68 19 ∧ LaneWrite.Code fetch 0x6006474e 64 20

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

end LeanKey.Machine.WriteLane

#print axioms LeanKey.Machine.WriteLane.Code
