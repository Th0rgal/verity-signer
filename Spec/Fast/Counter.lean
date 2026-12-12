import Spec.Fast.Inputs

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (be toNat)
open LeanKey.Spec (be_succ be_length toNat_be)

theorem be_last (width value : Nat) :
    be (width + 1) value = be width (value / 256) ++ [value.toUInt8] := by
  induction width with
  | zero => simp [be]
  | succ width prior =>
    rw [be_succ, prior, be_succ width, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rfl

theorem encode_window (s : Buf) (off width : Nat) :
    be width (toNat (bytesAt s off width)) = bytesAt s off width := by
  induction width with
  | zero => rfl
  | succ width prior =>
    rw [bytesAt_add, be_last]
    let digit := at_ s (off + width)
    let high := toNat (bytesAt s off width)
    have last : toNat (bytesAt s off width ++ bytesAt s (off + width) 1) =
        256 * high + digit.toNat := by
      simp only [toNat, List.foldl_append]; rfl
    have small := digit.toNat_lt
    have low : (256 * high + digit.toNat).toUInt8 = digit := by
      apply UInt8.toNat_inj.mp; simp
    rw [last, low, show (256 * high + digit.toNat) / 256 = high by omega, prior]
    rfl

theorem window_mod {s : Buf} {off width value : Nat}
    (encoded : bytesAt s off width = be width value) :
    bytesAt s off width = be width (value % 256 ^ width) := by
  rw [← toNat_be, ← encoded, encode_window]

theorem increment_writes (s : Buf) (index : UInt32) (width value : Nat)
    (remaining : width + index.toNat = 18) (input : bytesAt s 700 width = be width value) :
    Writes s (incrementR s index) 700 width (be width (value + 1)) := by
  induction width generalizing s index value with
  | zero =>
    rw [incrementR, dite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; simp; omega)]
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ width prior =>
    have more : index < 18 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have addr : (717 - index).toNat = 700 + width := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
    have fits : (717 - index).toNat < arena := by unfold arena; omega
    rw [bytesAt_add, be_last] at input
    obtain ⟨front, digit⟩ := List.append_inj input (by rw [bytesAt_length, be_length])
    have read : load s (717 - index) = value.toUInt8 := by
      rw [load_at _ _ fits, addr]; exact (List.cons.inj digit).1
    have next : value.toUInt8 + 1 = (value + 1).toUInt8 := by
      apply UInt8.toNat_inj.mp; simp [UInt8.toNat_add]
    rw [incrementR, dite_eq_left more]
    simp only [read, next]
    let mid := store s (717 - index) (value + 1).toUInt8
    have written : Writes s mid (700 + width) 1 [(value + 1).toUInt8] := by
      rw [← addr]; exact store_writes _ _ _ fits
    have kept : bytesAt mid 700 width = be width (value / 256) := by
      rw [written.out.bytesAt (by decide) (.inl (by omega)), front]
    rw [be_last]
    split
    · rename_i carry
      have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
      have upper := prior mid (index + 1) (value / 256) (by omega) kept
      have div : (value + 1) / 256 = value / 256 + 1 := by
        have zero := congrArg UInt8.toNat carry; simp at zero; omega
      constructor
      · rw [bytesAt_add, div, upper.bytes, upper.out.bytesAt (by omega) (.inr (by omega)), written.bytes]
      · intro pos outside; rw [upper.frame pos (by omega), written.frame pos (by omega)]
    · rename_i noCarry
      have div : (value + 1) / 256 = value / 256 := by
        have nonzero : (value + 1).toUInt8.toNat ≠ 0 := fun eq => noCarry (UInt8.toNat_inj.mp eq)
        simp at nonzero; omega
      constructor
      · rw [bytesAt_add, div, kept, written.bytes]
      · exact fun pos outside => written.frame pos (by omega)

end Spec.Fast
