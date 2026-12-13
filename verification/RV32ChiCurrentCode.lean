import verification.RV32ChiIndex

set_option autoImplicit false

namespace LeanKey.Machine.ChiCurrent

open LeanNative.RV32Leaf

def Code (fetch : Fetch) := ChiIndex.StackWord fetch 0x60063cc4 true 10 360 ∧
  ChiIndex.StackWord fetch 0x60063cdc true 10 356 ∧
  ChiIndex.StackWord fetch 0x60063dae true 10 352

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

end LeanKey.Machine.ChiCurrent

#print axioms LeanKey.Machine.ChiCurrent.Code
