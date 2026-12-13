import verification.RV32ChiHead
import verification.RV32ThetaParity

set_option autoImplicit false

namespace LeanKey.Machine.ChiHeadValue

open LeanNative LeanNative.RV32Leaf ReadSlice ChiHead ThetaValue

def mixed (bytes : UInt32 → UInt8) (off : UInt32) :=
  limb bytes off ^^^ ((limb bytes (off + 8) ^^^ 0xffffffff) &&& limb bytes (off + 16))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem compute (live : Reg → UInt32) (data : RV32Memory.Bytes) (base : live 24 = Wipe.base)
    (ptr : RV32Word.load data (live 2 + 376) = Wipe.base) :
    let final := ChiHead.registers live data
    final 2 = live 2 ∧ final 24 = Wipe.base ∧ final 19 = Wipe.base + 215 ∧
    final 8 = mixed (ThetaParity.bytes data) 200 ∧ final 9 = mixed (ThetaParity.bytes data) 204 := by
  simp [ChiHead.registers, events, ReadSlice.result, applyOne, RV32Block.update, RV32Block.value,
    State.read, Wipe.called, RhoFetch.regs, base, ptr, Op.eval]
  have swap (left right rest : UInt32) : left ||| (right ||| rest) = right ||| (left ||| rest) := by
    rw [← UInt32.or_assoc, UInt32.or_comm left right, UInt32.or_assoc]
  simp (config := { ground := true }) only [mixed, ThetaParity.bytes, limb, PackedWord.low,
    UInt32.or_assoc, swap, UInt32.or_comm, UInt32.and_comm, UInt32.xor_comm, and_self]

end LeanKey.Machine.ChiHeadValue

#print axioms LeanKey.Machine.ChiHeadValue.compute
