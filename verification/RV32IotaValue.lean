import verification.RV32ChiSpills

set_option autoImplicit false

namespace LeanKey.Machine.IotaValue

open LeanNative LeanKey.Fast LaneXor

abbrev Round := Fin 24

def low (round : Round) := (rcF round.val.toUInt32).toUInt32
def high (round : Round) := (rcF round.val.toUInt32 >>> 32).toUInt32

theorem constants : ∀ round : Round,
    pair (low round) (high round) = rcF round.val.toUInt32 ∧
    (low round >>> 16).toUInt8 = 0 ∧ (high round).toUInt8 = 0 ∧
    (high round >>> 8).toUInt8 = 0 ∧ (high round >>> 16).toUInt8 = 0 := by decide +kernel

def saved (data : RV32Memory.Bytes) (lo hi cross hi8 hi16 rcLo rcHi : UInt32) :=
  let newLo := lo ^^^ rcLo
  let newHi := rcHi ^^^ hi
  let data := RV32Memory.put data Wipe.base newLo.toUInt8
  let data := RV32Memory.put data (Wipe.base + 1) (newLo >>> 8).toUInt8
  let data := RV32Memory.put data (Wipe.base + 2) cross.toUInt8
  let data := RV32Memory.put data (Wipe.base + 3) (newLo >>> 24).toUInt8
  let data := RV32Memory.put data (Wipe.base + 4) hi.toUInt8
  let data := RV32Memory.put data (Wipe.base + 5) hi8.toUInt8
  let data := RV32Memory.put data (Wipe.base + 6) hi16.toUInt8
  RV32Memory.put data (Wipe.base + 7) (newHi >>> 24).toUInt8

theorem bytes (data : RV32Memory.Bytes) (lo hi : UInt32) (round : Round) :
    saved data lo hi ((hi <<< 16) ||| (lo >>> 16)) (hi >>> 8) (hi >>> 16) (low round) (high round) =
      LoopStoreValue.written data 0 (lo ^^^ low round) (hi ^^^ high round) := by
  obtain ⟨_, third, fifth, sixth, seventh⟩ := constants round
  have zero : (hi <<< 16).toUInt8 = 0 := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft', show (16 : UInt32).toBitVec % 32 = 16 from rfl]
    simp [show ¬ 16 ≤ bit by omega]
  unfold saved LoopStoreValue.written
  rw [UInt32.xor_comm (high round)]
  simp only [UInt32.toUInt8_or, zero, UInt8.zero_or, UInt32.shiftRight_xor, UInt32.toUInt8_xor,
    third, fifth, sixth, seventh, UInt8.xor_zero]
  rfl

theorem refines {data : RV32Memory.Bytes} {buf : Buf} {top : UInt32}
    (rep : Frame.Represents data buf) (words : ChiSpills.Saved top data buf) (round : Round) :
    let word := fun offset => RV32Word.load data (top + offset)
    Frame.Represents (saved data (word 336) (word 348) (word 332) (word 344) (word 340)
      (low round) (high round)) (st buf 0 (ld buf 0 (by decide) ^^^ rcF round.val.toUInt32) (by decide)) := by
  obtain ⟨lane, cross, hi8, hi16⟩ := words
  dsimp only at lane cross hi8 hi16 ⊢
  rw [cross, hi8, hi16, bytes, ← lane, ← (constants round).1, ← pair_xor]
  exact LoopStoreValue.refines rep _ _ _

end LeanKey.Machine.IotaValue

#print axioms LeanKey.Machine.IotaValue.constants
#print axioms LeanKey.Machine.IotaValue.bytes
#print axioms LeanKey.Machine.IotaValue.refines
