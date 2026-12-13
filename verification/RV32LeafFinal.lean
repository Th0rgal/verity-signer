import verification.RV32LeafSeed
import verification.RV32LeafPublicCopy
import verification.RV32LeafHashCall

set_option autoImplicit false

namespace LeanKey.Machine.LeafFinal

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def src := Region.mk' 3200 688 (by decide) (by decide)
structure Code (fetch : Fetch) : Prop where
  third : LeafCalls.ThirdAddress.Code fetch
  address : Address.Code fetch
  copy : ∀ i : Fin 40, LeafPublicCopy.Code fetch i
  hash : LeafHashCall.Code fetch

end LeanKey.Machine.LeafFinal

#print axioms LeanKey.Machine.LeafFinal.src
#print axioms LeanKey.Machine.LeafFinal.Code
