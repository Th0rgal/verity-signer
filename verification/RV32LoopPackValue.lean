import verification.RV32LoopPack
import verification.RV32LoopMask
import verification.RV32LoopXorValue
import verification.RV32LoopOutside

set_option autoImplicit false

namespace LeanKey.Machine.LoopPackValue

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast LaneDispatch LoopPack

theorem pack {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (raw : LoopOutside.Raw top lane input mid) (zero : mid.cpu.regs 8 = 0)
    (distance : mid.cpu.regs 20 = 120 - 8 * (lane - 1))
    (relative : mid.cpu.regs 27 = 8 * (lane - 1) - 72)
    (tag : RV32Word.load mid.data (top + 48) = 31) :
    LoopXorValue.joined (LoopPack.result mid.cpu.regs mid.data) = lw input KeygenSponge.src 31 true 0 lane := by
  obtain ⟨_, _, sp, b0, b1, b2, b3, b4, b5, b6, b7⟩ := raw
  dsimp only at b0 b1 b2 b3 b4 b5 b6 b7
  have first := LoopMask.interior input KeygenSponge.src 31 lane
  have m0 := first 0 (by decide)
  have m1 := first 1 (by decide)
  have m2 := first 2 (by decide)
  have m3 := first 3 (by decide)
  have m4 := first 4 (by decide)
  have m5 := first 5 (by decide)
  have m6 := first 6 (by decide)
  have m7 := LoopMask.final input KeygenSponge.src 31 lane
  have size : KeygenSponge.src.len = 72 := rfl
  simp [LoopMask.mask, Op.eval, size] at m0 m1 m2 m3 m4 m5 m6 m7
  rw [UInt32.xor_comm] at m0 m1 m2 m3 m4
  rw [← Padding.pack, ← PackWords.join, ← LaneXor.pair]
  simp [LoopXorValue.joined, LoopPack.result, block, lower, upper, last, update, value,
    Op.eval, zero, distance, relative, sp, tag, b0, b1, b2, b3, b4, b5, b6, b7,
    m0, m1, m2, m3, m4, m5, m6, m7, PadValue.low]

end LeanKey.Machine.LoopPackValue

#print axioms LeanKey.Machine.LoopPackValue.pack
