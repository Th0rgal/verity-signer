import Spec.Fast.Work
import LeanKey.Fast.Signer
import LeanKey.Scheme

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak

private theorem pack (high low bits : UInt32) (width : bits.toNat < 32)
    (fits : high.toNat * 2 ^ bits.toNat < 2 ^ 32) (small : low.toNat < 2 ^ bits.toNat) :
    (high <<< bits ||| low).toNat = high.toNat * 2 ^ bits.toNat + low.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt width,
    Nat.mod_eq_of_lt (by rwa [Nat.shiftLeft_eq] : high.toNat <<< bits.toNat < 2 ^ 32),
    ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]

private theorem mask_bit (bits pos : Nat) : (2 ^ bits - 1 : Nat).testBit pos = decide (pos < bits) := by
  induction bits generalizing pos with
  | zero => simp
  | succ bits prior =>
    have positive := Nat.two_pow_pos bits
    rw [Nat.pow_succ]
    cases pos with
    | zero => rw [Nat.testBit_zero, show (2 ^ bits * 2 - 1) % 2 = 1 by omega]; simp
    | succ pos =>
      rw [Nat.testBit_succ, show (2 ^ bits * 2 - 1) / 2 = 2 ^ bits - 1 by omega, prior]
      simp

private theorem low_bits (word : UInt32) (bits : Nat) (maskWord : UInt32)
    (same : maskWord.toNat = 2 ^ bits - 1) :
    (word &&& maskWord).toNat = word.toNat % 2 ^ bits := by
  rw [UInt32.toNat_and, same]
  apply Nat.eq_of_testBit_eq
  intro pos
  rw [Nat.testBit_and, mask_bit, Nat.testBit_mod_two_pow, Bool.and_comm]

private theorem mask (byte : UInt8) (bits : Nat) (word : UInt32)
    (same : word.toNat = 2 ^ bits - 1) :
    (byte.toUInt32 &&& word).toNat = byte.toNat % 2 ^ bits := by
  rw [low_bits _ bits word same, UInt8.toNat_toUInt32]

theorem index_bytes (s : Buf) :
    (indexF s).toNat = LeanKey.toNat (bytesAt s 598 3) % 2 ^ 23 * 2 ^ 5 +
      (at_ s 601).toNat % 2 ^ 5 := by
  have pair (first second : UInt8) :
      ((first.toUInt32 &&& 127) <<< 8 ||| second.toUInt32).toNat =
        first.toNat % 128 * 256 + second.toNat := by
    rw [pack _ _ _ (by decide) _ (by rw [UInt8.toNat_toUInt32]; exact second.toNat_lt)]
    · rw [mask first 7 127 rfl, UInt8.toNat_toUInt32]; rfl
    · rw [mask first 7 127 rfl]; simp only [UInt32.reduceToNat]; omega
  have triple (first second third : UInt8) :
      (((first.toUInt32 &&& 127) <<< 8 ||| second.toUInt32) <<< 8 ||| third.toUInt32).toNat =
        (first.toNat % 128 * 256 + second.toNat) * 256 + third.toNat := by
    rw [pack _ _ _ (by decide) _ (by rw [UInt8.toNat_toUInt32]; exact third.toNat_lt)]
    · rw [pair, UInt8.toNat_toUInt32]; rfl
    · rw [pair]; simp only [UInt32.reduceToNat]; have := second.toNat_lt; omega
  simp only [indexF, load_at s 598 (by decide), load_at s 599 (by decide),
    load_at s 600 (by decide), load_at s 601 (by decide), UInt32.reduceToNat]
  have middle := (at_ s 599).toNat_lt
  have last := (at_ s 600).toNat_lt
  rw [pack _ _ _ (by decide) _ (by rw [mask _ 5 31 rfl]; exact Nat.mod_lt _ (by decide))]
  · rw [triple, mask _ 5 31 rfl]
    rw [show bytesAt s 598 3 = [at_ s 598, at_ s 599, at_ s 600] by rfl]
    simp only [LeanKey.toNat, List.foldl_cons, List.foldl_nil, UInt32.reduceToNat]
    omega
  · rw [triple]; simp only [UInt32.reduceToNat]; omega

theorem index_bound (s : Buf) : (indexF s).toNat < 2 ^ 28 := by
  rw [index_bytes]
  omega

private theorem digest_window (s : Buf) :
    ((bytesAt s 578 32).drop 20).take 3 = bytesAt s 598 3 ∧
      (bytesAt s 578 32).getD 23 0 = at_ s 601 := by
  rw [show 32 = 20 + (3 + 9) by rfl, bytesAt_add, bytesAt_add s (578 + 20) 3 9]
  constructor
  · rw [List.drop_left' (by rw [bytesAt_length]), List.take_left' (by rw [bytesAt_length])]
  · simp [List.getD_eq_getElem?_getD, bytesAt]

private theorem digest_hash (s : Buf) : bytesAt (digestAt s 700 132 578) 578 32 =
    LeanKey.keccak256 (bytesAt s 700 132) := by
  have hashed := hashWork_keccak s (src := 700) (len := 132) (dst := 578) (count := 32)
    (by unfold Window; decide) (by unfold Window; decide) (by decide)
  simpa only [digestAt, LeanKey.keccak256, UInt32.reduceToNat, List.take_of_length_le (Nat.le_of_eq
    (LeanKey.Spec.digestBytes_length _))] using hashed

theorem index_digest (s : Buf) (randomizer pubSeed root message : LeanKey.Bytes)
    (input : bytesAt s 700 132 = randomizer ++ pubSeed ++ root ++ LeanKey.FRAME ++ message) :
    (indexF (digestAt s 700 132 578)).toNat =
      (LeanKey.digest randomizer pubSeed root message).1 := by
  simp only [index_bytes, LeanKey.digest, ← input, ← digest_hash,
    (digest_window _).1, (digest_window _).2]

private theorem discard_suffix (front tail : LeanKey.Bytes) :
    LeanKey.toNat (front ++ tail) / 256 ^ tail.length = LeanKey.toNat front := by
  induction tail generalizing front with
  | nil => simp
  | cons byte tail prior =>
    rw [show front ++ byte :: tail = (front ++ [byte]) ++ tail by simp,
      List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, prior]
    simp only [LeanKey.toNat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt byte.toNat_lt, Nat.add_zero]

private theorem ten_bits (front : LeanKey.Bytes) (first second : UInt8) (shift : Nat)
    (small : shift ≤ 6) :
    LeanKey.toNat (front ++ [first, second]) / 2 ^ shift % 1024 =
      (first.toNat * 256 + second.toNat) / 2 ^ shift % 1024 := by
  simp only [LeanKey.toNat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have cases : shift = 0 ∨ shift = 1 ∨ shift = 2 ∨ shift = 3 ∨ shift = 4 ∨ shift = 5 ∨ shift = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem window (s : Buf) (bit : UInt32) (small : bit.toNat ≤ 150)
    (aligned : bit.toNat % 8 ≤ 6) :
    let off := (bit >>> 3) + 578
    let pair := (load s off).toUInt32 <<< 8 ||| (load s (off + 1)).toUInt32
    ((pair >>> (6 - (bit &&& 7))) &&& 1023).toNat =
      ((at_ s (578 + bit.toNat / 8)).toNat * 256 + (at_ s (578 + bit.toNat / 8 + 1)).toNat) /
        2 ^ (6 - bit.toNat % 8) % 1024 := by
  let off := (bit >>> 3) + 578
  have offset : off.toNat = 578 + bit.toNat / 8 := by
    simp only [off, UInt32.toNat_add, UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (3 % 32) = 8 by rfl]
    omega
  have next : (off + 1).toNat = 578 + bit.toNat / 8 + 1 := by rw [UInt32.toNat_add, offset]; simp; omega
  have fits : bit &&& 7 ≤ 6 := by rw [UInt32.le_iff_toNat_le, low_bits bit 3 7 rfl]; exact aligned
  dsimp only
  rw [low_bits _ 10 1023 rfl, UInt32.toNat_shiftRight, UInt32.toNat_sub_of_le _ _ fits,
    low_bits bit 3 7 rfl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by simp; omega :
      (6 : UInt32).toNat - bit.toNat % 2 ^ 3 < 32)]
  rw [pack _ _ _ (by decide) _ (by rw [UInt8.toNat_toUInt32]; exact UInt8.toNat_lt _)]
  · rw [UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, load_at s off (by unfold arena; omega),
      load_at s (off + 1) (by unfold arena; omega), offset, next]; rfl
  · rw [UInt8.toNat_toUInt32]; have := (load s ((bit >>> 3) + 578)).toNat_lt
    simp only [UInt32.reduceToNat]; omega

theorem fors_index (s : Buf) (column : UInt32) (bounded : column < 16) :
    (forsIndex s column).toNat = LeanKey.toNat (bytesAt s 578 20) /
      2 ^ (160 - LeanKey.A * (column.toNat + 1)) % 2 ^ LeanKey.A := by
  have limit : column.toNat < 16 := UInt32.lt_iff_toNat_lt.mp bounded
  let bit := 10 * column
  have offset : bit.toNat = 10 * column.toNat := by
    rw [show bit = 10 * column by rfl, UInt32.toNat_mul]; simp; omega
  have aligned : bit.toNat % 8 ≤ 6 := by omega
  have small : bit.toNat ≤ 150 := by omega
  let start := bit.toNat / 8
  let rest := 18 - start
  have size : 20 = start + 2 + rest := by unfold rest start; omega
  have shift : 160 - LeanKey.A * (column.toNat + 1) = 8 * rest + (6 - bit.toNat % 8) := by
    unfold rest start LeanKey.A; omega
  have pair : bytesAt s (578 + start) 2 = [at_ s (578 + start), at_ s (578 + start + 1)] := by
    simp [bytesAt, List.range_succ]
  have drop := discard_suffix (bytesAt s 578 (start + 2)) (bytesAt s (578 + (start + 2)) rest)
  rw [bytesAt_length] at drop
  rw [forsIndex, window s bit small aligned, shift, Nat.pow_add, Nat.pow_mul, ← Nat.div_div_eq_div_mul,
    size, bytesAt_add s 578 (start + 2) rest, show 2 ^ 8 = 256 by rfl, drop,
    bytesAt_add s 578 start 2, pair, show 2 ^ LeanKey.A = 1024 by rfl, ten_bits _ _ _ _ (by omega)]

theorem digest_spec (s : Buf) (randomizer pubSeed root message : LeanKey.Bytes)
    (input : bytesAt s 700 132 = randomizer ++ pubSeed ++ root ++ LeanKey.FRAME ++ message) :
    let hashed := digestAt s 700 132 578
    ((indexF hashed).toNat, (List.range 16).map fun column => (forsIndex hashed column.toUInt32).toNat) =
      LeanKey.digest randomizer pubSeed root message := by
  refine Prod.ext (index_digest s _ _ _ _ input) ?_
  have front (arena : Buf) : (bytesAt arena 578 32).take 20 = bytesAt arena 578 20 := by
    rw [show 32 = 20 + 12 by rfl, bytesAt_add, List.take_left' (by rw [bytesAt_length])]
  simp only [LeanKey.digest, ← input, ← digest_hash, front, LeanKey.K]
  apply List.map_congr_left
  intro column member
  have small := List.mem_range.mp member
  have cast : column.toUInt32.toNat = column := by simp; omega
  rw [fors_index _ _ (by rw [UInt32.lt_iff_toNat_lt, cast]; exact small), cast]

theorem layer_positions (index : UInt32) (bounded : index.toNat < 2 ^ 28) :
    LeanKey.position index.toNat 0 = ((index >>> 5).toNat, (index &&& 31).toNat) ∧
    LeanKey.position index.toNat 1 = (((index >>> 5) >>> 5).toNat, ((index >>> 5) &&& 31).toNat) ∧
    LeanKey.position index.toNat 2 = (0, (index >>> 10).toNat) := by
  rw [low_bits index 5 31 rfl, low_bits (index >>> 5) 5 31 rfl]
  simp only [UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.shiftRight_eq_div_pow]
  change (index.toNat / 1 / 32, index.toNat / 1 % 32) = (index.toNat / 32, index.toNat % 32) ∧
    (index.toNat / 32 / 32, index.toNat / 32 % 32) = (index.toNat / 32 / 32, index.toNat / 32 % 32) ∧
    (index.toNat / 1024 / 262144, index.toNat / 1024 % 262144) = (0, index.toNat / 1024)
  rw [Nat.div_one, Nat.div_eq_of_lt (by omega : index.toNat / 1024 < 262144),
    Nat.mod_eq_of_lt (by omega : index.toNat / 1024 < 262144)]
  exact ⟨rfl, rfl, rfl⟩

theorem standard_cutoff (s : Buf) : indexF s < 1048576 ↔
    (LeanKey.position (indexF s).toNat 2).2 < 2 ^ 10 := by
  rw [(layer_positions _ (index_bound s)).2.2, UInt32.lt_iff_toNat_lt]
  simp only [UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.shiftRight_eq_div_pow]
  change (indexF s).toNat < 1048576 ↔ (indexF s).toNat / 1024 < 1024
  exact (Nat.div_lt_iff_lt_mul (x := (indexF s).toNat) (y := 1024) (by decide : 0 < 1024)).symm

end Spec.Fast
