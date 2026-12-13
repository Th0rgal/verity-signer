import verification.RV32LoopXor
import verification.RV32LoopRead

set_option autoImplicit false

namespace LeanKey.Machine.LoopXorValue

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast LaneDispatch LoopXor
open LaneXor (pair)

def StateBytes (regs : Frame.Regs) (word : UInt32 → UInt32) (input : Buf) (lane : UInt32) :=
  let byte := fun pos => (bytes input lane pos).toUInt32
  regs 23 = byte 0 ∧ regs 22 = byte 1 ∧ regs 24 = byte 2 ∧ word 96 = byte 3 ∧
    word 92 = byte 4 ∧ word 88 = byte 5 ∧ word 84 = byte 6 ∧ word 80 = byte 7

def joined (regs : Frame.Regs) := pair (regs 25) (regs 8 ||| (regs 10 <<< 24))

theorem computed {regs : Frame.Regs} {word : UInt32 → UInt32} {input : Buf} {lane : UInt32}
    (active : lane < 50) (state : StateBytes regs word input lane) :
    let out := block.foldl (update word) regs
    pair (out 9) (out 8) = ld input lane active ^^^ joined regs ∧ out 26 = word 104 ∧
      out 2 = regs 2 ∧ out 19 = regs 19 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := state
  have packed : ld input lane active = LanePack.pack (regs 23) (regs 22) (regs 24) (word 96)
      (word 92) (word 88) (word 84) (word 80) := by
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    simp only [ld, byte, Spec.Fast.uget_at]
    simp (disch := decide) only [off active]
    simp only [LanePack.pack, bytes, UInt64.shiftLeft_zero,
      show 8 * (0 : UInt32).toUInt64 = 0 from rfl]
    rfl
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [packed, v0, v1, v2, v3, v4, v5, v6, v7, ← PackWords.join]
  dsimp only [joined]
  rw [UInt64.xor_comm, ← pair, ← LaneXor.pair_xor]
  simp [block, update, value, Op.eval, v0, v1, v2, v3, v4, v5, v6, v7,
    UInt32.or_assoc, UInt32.or_comm]

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : Permits allowed (sp regs) block := by
  obtain ⟨p96, p92, p88, p84, p80, _⟩ := WriteStep.access stack
  simp only [block, Permits, true_and, and_true]
  exact ⟨stack.seventh.1, p96, p88, p92, p84, p80⟩

end LeanKey.Machine.LoopXorValue

#print axioms LeanKey.Machine.LoopXorValue.computed
#print axioms LeanKey.Machine.LoopXorValue.access
