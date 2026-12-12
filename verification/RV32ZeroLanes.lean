import verification.RV32Complete
import verification.RV32SealRange

set_option autoImplicit false

namespace LeanKey.Machine.ZeroLanes

open LeanNative LeanKey.Fast _root_.Spec.Fast

private theorem single (input : Buf) (index byte : UInt32) (ok : index < 50)
    (small : byte < 8) (pos : Nat) :
    at_ (put input index byte 0 ok small) pos =
      if 8 * index.toNat + byte.toNat = pos then 0 else at_ input pos := by
  unfold put
  rw [at_uset, off ok small]
  simp

theorem lane (input : Buf) (index : UInt32) (ok : index < 50) (pos : Nat) :
    at_ (st input index 0 ok) pos =
      if 8 * index.toNat ≤ pos then
        if pos < 8 * index.toNat + 8 then 0 else at_ input pos
      else at_ input pos := by
  simp only [st, single, UInt32.reduceToNat]
  repeat' first | rfl | split | omega

theorem bytes (input : Buf) (index : UInt32) (pos : Nat) :
    at_ (zeroF input index) pos =
      if 8 * index.toNat ≤ pos then
        if pos < 200 then 0 else at_ input pos
      else at_ input pos := by
  rw [zeroF]
  split
  · next more =>
    rw [bytes, lane]
    have bound := UInt32.lt_iff_toNat_lt.mp more
    change index.toNat < 25 at bound
    have inc : (index + 1).toNat = index.toNat + 1 := by
      rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change index.toNat + 1 < 4294967296; omega)
    rw [inc]
    repeat' first | rfl | split | omega
  · next stop =>
    have bound := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp stop)
    change 25 ≤ index.toNat at bound
    split
    · rw [ite_eq_right (by omega)]
    · rfl
termination_by 25 - index.toNat
decreasing_by
  rw [UInt32.toNat_add]
  change (25 - (index.toNat + 1) % 4294967296) < 25 - index.toNat
  have bound := UInt32.lt_iff_toNat_lt.mp (by assumption : index < 25)
  change index.toNat < 25 at bound
  omega

theorem represents (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    Frame.Represents (SealRange.erase data 0 200) (zeroF input 0) := by
  intro pos inside
  have addr := SealRange.absolute pos (Nat.le_of_lt inside)
  unfold SealRange.addr at addr
  rw [SealRange.erase, addr, rep pos inside, bytes]
  simp only [UInt32.reduceToNat, Nat.mul_zero, Nat.zero_le, true_and, Nat.add_zero,
    Nat.le_add_right, Nat.add_lt_add_iff_left, ↓reduceIte]

theorem boundary_mutants :
    let data : RV32Memory.Bytes := fun _ => 0xa5
    let clear := SealRange.erase data 0 200
    clear (SealRange.addr 199) = 0 ∧ clear (SealRange.addr 200) = 0xa5 ∧
      clear (SealRange.addr 199) ≠ SealRange.erase data 0 199 (SealRange.addr 199) ∧
      clear (SealRange.addr 200) ≠ SealRange.erase data 0 201 (SealRange.addr 200) := by
  decide +kernel

end LeanKey.Machine.ZeroLanes

#print axioms LeanKey.Machine.ZeroLanes.lane
#print axioms LeanKey.Machine.ZeroLanes.bytes
#print axioms LeanKey.Machine.ZeroLanes.represents
#print axioms LeanKey.Machine.ZeroLanes.boundary_mutants
