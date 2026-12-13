import verification.RV32SqueezePack
import Spec.Fast.Frame

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeByte

open LeanNative.RV32Leaf LeanKey.Fast SqueezePack _root_.Spec.Fast

def Inputs (live : Reg → UInt32) (buf : Buf) (i : Fin 136) : Prop :=
  let b := fun k => (at_ buf (i.val / 8 * 8 + k)).toUInt32
  live 20 = b 0 ∧ live 26 = b 1 ∧ live 27 = b 2 ∧ live 19 = b 3 ∧
  live 22 = b 4 ∧ live 23 = b 5 ∧ live 21 = b 6 ∧ live 18 = b 7

theorem preserved (live : Reg → UInt32) :
    let final := registers live
    final 2 = live 2 ∧ final 8 = live 8 ∧ final 9 = live 9 ∧
    final 15 = live 15 ∧ final 24 = live 24 ∧ final 25 = live 25 := by
  dsimp only
  unfold registers
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def packed64 (b : Nat → UInt8) :=
  (b 0).toUInt64 ||| ((b 1).toUInt64 <<< 8) ||| ((b 2).toUInt64 <<< 16) ||| ((b 3).toUInt64 <<< 24) |||
    ((b 4).toUInt64 <<< 32) ||| ((b 5).toUInt64 <<< 40) ||| ((b 6).toUInt64 <<< 48) ||| ((b 7).toUInt64 <<< 56)

private theorem extract (b : Nat → UInt8) (k : Fin 8) :
    let lo := pack (b 0).toUInt32 (b 1).toUInt32 (b 2).toUInt32 (b 3).toUInt32
    let hi := pack (b 4).toUInt32 (b 5).toUInt32 (b 6).toUInt32 (b 7).toUInt32
    ((if k.val < 4 then lo else hi) >>> ((k.val % 4) * 8).toUInt32).toUInt8 =
      (packed64 b >>> (8 * k.val).toUInt64).toUInt8 := by
  have cases : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide
  rcases cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | change (pack (b 0).toUInt32 (b 1).toUInt32 (b 2).toUInt32 (b 3).toUInt32 >>> 0).toUInt8 = (packed64 b >>> 0).toUInt8
    | change (pack (b 0).toUInt32 (b 1).toUInt32 (b 2).toUInt32 (b 3).toUInt32 >>> 8).toUInt8 = (packed64 b >>> 8).toUInt8
    | change (pack (b 0).toUInt32 (b 1).toUInt32 (b 2).toUInt32 (b 3).toUInt32 >>> 16).toUInt8 = (packed64 b >>> 16).toUInt8
    | change (pack (b 0).toUInt32 (b 1).toUInt32 (b 2).toUInt32 (b 3).toUInt32 >>> 24).toUInt8 = (packed64 b >>> 24).toUInt8
    | change (pack (b 4).toUInt32 (b 5).toUInt32 (b 6).toUInt32 (b 7).toUInt32 >>> 0).toUInt8 = (packed64 b >>> 32).toUInt8
    | change (pack (b 4).toUInt32 (b 5).toUInt32 (b 6).toUInt32 (b 7).toUInt32 >>> 8).toUInt8 = (packed64 b >>> 40).toUInt8
    | change (pack (b 4).toUInt32 (b 5).toUInt32 (b 6).toUInt32 (b 7).toUInt32 >>> 16).toUInt8 = (packed64 b >>> 48).toUInt8
    | change (pack (b 4).toUInt32 (b 5).toUInt32 (b 6).toUInt32 (b 7).toUInt32 >>> 24).toUInt8 = (packed64 b >>> 56).toUInt8
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    simp only [pack, packed64, UInt32.toBitVec_toUInt8, UInt64.toBitVec_toUInt8,
      UInt32.toBitVec_shiftRight, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
      BitVec.getLsbD_ushiftRight, UInt64.toBitVec_or, UInt32.toBitVec_or,
      UInt64.toBitVec_shiftLeft, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_or]
    iterate 8
      cases bit
      · simp (config := { ground := true }) (disch := decide) [BitVec.getLsbD_of_ge]
      rename_i bit
    omega

theorem selected (live : Reg → UInt32) (buf : Buf) (i : Fin 136)
    (index : live 24 = i.val.toUInt32) (inputs : Inputs live buf i) (hp : i.val.toUInt32 < 136) :
    selectedByte (lowWord live) (highWord live) (live 24) = sb buf i.val.toUInt32 hp := by
  let b := fun k => at_ buf (i.val / 8 * 8 + k)
  let k : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have natIndex : i.val.toUInt32.toNat = i.val := Nat.mod_eq_of_lt (by omega)
  have read (j : UInt32) (small : j < 8) :
      byte buf (i.val.toUInt32 / 8) j (lane_lt hp) small =
        (b j.toNat).toUInt64 <<< (8 * j.toUInt64) := by
    rw [byte, uget_at, off (lane_lt hp) small]
    simp only [UInt32.toNat_div, natIndex, UInt32.reduceToNat, b, Nat.mul_comm 8]
  have lane : ld buf (i.val.toUInt32 / 8) (lane_lt hp) = packed64 b := by
    simp (disch := decide) only [ld, read, packed64]
    rw [show 8 * (0 : UInt32).toUInt64 = (0 : UInt64) from rfl, UInt64.shiftLeft_zero]
    rfl
  have amount : (8 * (i.val.toUInt32 % 8)).toUInt64 = (8 * k.val).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt32.toNat_toUInt64, UInt32.toNat_mul, UInt32.toNat_mod, natIndex,
      UInt32.reduceToNat, Nat.toUInt64_eq, UInt64.toNat_ofNat', k]
    omega
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := inputs
  rw [index, lowWord, highWord, b0, b1, b2, b3, b4, b5, b6, b7, selectedByte, natIndex, sb, lane, amount]
  simpa only [k, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] using extract b k

end LeanKey.Machine.SqueezeByte

#print axioms LeanKey.Machine.SqueezeByte.preserved
#print axioms LeanKey.Machine.SqueezeByte.selected
