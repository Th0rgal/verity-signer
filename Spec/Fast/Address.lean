import Spec.Fast.Work

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes be adrs)

structure Writes (s result : Buf) (off len : Nat) (data : Bytes) : Prop where
  bytes : bytesAt result off len = data
  frame : ∀ pos, pos < off ∨ off + len ≤ pos → at_ result pos = at_ s pos

theorem Writes.out {s result off len data} (written : Writes s result off len data) :
    Out off len s result := fun pos _ => written.frame pos

private theorem Writes.recode {s result off len data expected}
    (written : Writes s result off len data) (same : data = expected) :
    Writes s result off len expected := same ▸ written

private theorem Writes.append {s mid result off len next count left right}
    (first : Writes s mid off len left) (last : Writes mid result next count right)
    (adjacent : next = off + len) : Writes s result off (len + count) (left ++ right) := by
  subst next
  constructor
  · rw [bytesAt_add, last.bytes, bytesAt_congr (s := mid)
      (fun pos _ lt => last.frame pos (.inl lt)), first.bytes]
  · intro pos outside
    rw [last.frame pos (by omega), first.frame pos (by omega)]

private theorem store_writes (s : Buf) (off : UInt32) (value : UInt8)
    (fits : off.toNat < arena) : Writes s (store s off value) off.toNat 1 [value] := by
  constructor
  · change [at_ (store s off value) off.toNat] = [value]
    rw [store_at _ _ _ fits, ite_eq_left rfl]
  · intro pos outside
    rw [store_at _ _ _ fits, ite_eq_right (by omega)]

private theorem low_byte (value : UInt32) : value.toUInt8 = value.toNat.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [UInt32.toNat_toUInt8]

private theorem shifted_byte (value shift : UInt32) (small : shift.toNat < 32) :
    (value >>> shift).toUInt8 = (value.toNat / 2 ^ shift.toNat).toUInt8 := by
  rw [low_byte, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow]

theorem put32_writes (s : Buf) (off value : UInt32) (fits : off.toNat + 4 ≤ arena) :
    Writes s (put32 s off value) off.toNat 4 (be 4 value.toNat) := by
  unfold arena at fits
  have inc (delta : UInt32) (small : delta.toNat ≤ 3) :
      (off + delta).toNat = off.toNat + delta.toNat := by rw [UInt32.toNat_add]; omega
  have valid (delta : UInt32) (small : delta.toNat ≤ 3) : (off + delta).toNat < arena := by
    rw [inc delta small]; unfold arena; omega
  have first := store_writes s off (value >>> 24).toUInt8 (by unfold arena; omega)
  have second := first.append (store_writes _ _ (value >>> 16).toUInt8 (valid 1 (by decide)))
    (inc 1 (by decide))
  have third := second.append (store_writes _ _ (value >>> 8).toUInt8 (valid 2 (by decide)))
    (inc 2 (by decide))
  have fourth := third.append (store_writes _ _ value.toUInt8 (valid 3 (by decide)))
    (inc 3 (by decide))
  refine fourth.recode ?_
  rw [shifted_byte value 24 (by decide), shifted_byte value 16 (by decide),
    shifted_byte value 8 (by decide), low_byte value]
  simp [be, List.range_succ]

theorem put32_spec (s : Buf) (off value : UInt32) (fits : off.toNat + 4 ≤ arena) :
    bytesAt (put32 s off value) off.toNat 4 = be 4 value.toNat ∧
    Out off.toNat 4 s (put32 s off value) :=
  ⟨(put32_writes s off value fits).bytes, (put32_writes s off value fits).out⟩

private theorem tree_bytes (tree : UInt32) : be 4 0 ++ be 4 tree.toNat = be 8 tree.toNat := by
  have zero (power : Nat) (large : 2 ^ 32 ≤ 256 ^ power) : tree.toNat / 256 ^ power = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le tree.toNat_lt large)
  change [0, 0, 0, 0] ++ be 4 tree.toNat = _
  rw [LeanKey.Spec.be_succ 7, LeanKey.Spec.be_succ 6, LeanKey.Spec.be_succ 5,
    LeanKey.Spec.be_succ 4, zero 7 (by decide), zero 6 (by decide), zero 5 (by decide),
    zero 4 (by decide)]
  rfl

private theorem prefix_writes (s : Buf) :
    Writes s (copy s 432 700 18) 700 18 (bytesAt s 432 18) := by
  refine ⟨(copy_spec s 432 700 18 (by decide) (by decide) (by decide)).1, ?_⟩
  intro pos outside
  rw [copy, ite_eq_left (by decide), copyLoop_at _ _ _ _ _ (by decide) (by decide) (by decide)]
  simp only [UInt32.reduceToNat]
  rw [ite_eq_right (by omega)]

theorem address_writes (s : Buf) (layer tree kind leaf word2 word3 : UInt32) :
    Writes s (address s layer tree kind leaf word2 word3) 700 40
      (bytesAt s 432 18 ++ adrs layer.toNat tree.toNat kind.toNat leaf.toNat word2.toNat word3.toNat) := by
  have start := (prefix_writes s).append (store_writes _ 718 layer.toUInt8 (by decide)) rfl
  have high := start.append (put32_writes _ 719 0 (by decide)) rfl
  have low := high.append (put32_writes _ 723 tree (by decide)) rfl
  have tag := low.append (store_writes _ 727 kind.toUInt8 (by decide)) rfl
  have key := tag.append (put32_writes _ 728 leaf (by decide)) rfl
  have middle := key.append (put32_writes _ 732 word2 (by decide)) rfl
  have result := middle.append (put32_writes _ 736 word3 (by decide)) rfl
  refine result.recode ?_
  rw [show (0 : UInt32).toNat = 0 by rfl, List.append_assoc _ (be 4 0) (be 4 tree.toNat), tree_bytes,
    low_byte layer, low_byte kind]
  have single (value : Nat) : be 1 value = [value.toUInt8] := by simp [be, List.range_succ]
  simp only [adrs, single, List.append_assoc]

theorem address_spec (s : Buf) (layer tree kind leaf word2 word3 : UInt32) :
    bytesAt (address s layer tree kind leaf word2 word3) 700 40 =
      bytesAt s 432 18 ++ adrs layer.toNat tree.toNat kind.toNat leaf.toNat word2.toNat word3.toNat ∧
    Out 700 40 s (address s layer tree kind leaf word2 word3) := by
  have written := address_writes s layer tree kind leaf word2 word3
  exact ⟨written.bytes, written.out⟩

theorem address_bytes (s : Buf) (layer tree kind leaf word2 word3 : UInt32) :
    bytesAt (address s layer tree kind leaf word2 word3) 718 22 =
      adrs layer.toNat tree.toNat kind.toNat leaf.toNat word2.toNat word3.toNat := by
  have data := (address_writes s layer tree kind leaf word2 word3).bytes
  rw [show 40 = 18 + 22 by rfl, bytesAt_add] at data
  exact (List.append_inj data (by simp only [bytesAt_length])).2

end Spec.Fast
