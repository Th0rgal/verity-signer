import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.RoundKeep

open LeanNative

def Kept (top : UInt32) (before after : RV32Memory.Bytes) : Prop :=
  ∀ slot : UInt32, slot.toNat ≤ 16 ∨ (380 ≤ slot.toNat ∧ slot.toNat ≤ 428) →
    RV32Word.load after (top + slot) = RV32Word.load before (top + slot)

theorem trans {top : UInt32} {before middle after : RV32Memory.Bytes}
    (first : Kept top before middle) (second : Kept top middle after) : Kept top before after :=
  fun slot protectedSlot => (second slot protectedSlot).trans (first slot protectedSlot)

end LeanKey.Machine.RoundKeep

#print axioms LeanKey.Machine.RoundKeep.trans
