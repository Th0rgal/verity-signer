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

private theorem mask (byte : UInt8) (bits : Nat) (word : UInt32)
    (same : word.toNat = 2 ^ bits - 1) :
    (byte.toUInt32 &&& word).toNat = byte.toNat % 2 ^ bits := by
  rw [UInt32.toNat_and, UInt8.toNat_toUInt32, same]
  apply Nat.eq_of_testBit_eq
  intro pos
  rw [Nat.testBit_and, mask_bit, Nat.testBit_mod_two_pow, Bool.and_comm]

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

theorem index_digest (s : Buf) (randomizer pubSeed root message : LeanKey.Bytes)
    (input : bytesAt s 700 132 = randomizer ++ pubSeed ++ root ++ LeanKey.FRAME ++ message) :
    (indexF (digestAt s 700 132 578)).toNat =
      (LeanKey.digest randomizer pubSeed root message).1 := by
  have hashed := hashWork_keccak s (src := 700) (len := 132) (dst := 578) (count := 32)
    (by unfold Window; decide) (by unfold Window; decide) (by decide)
  simp only [UInt32.reduceToNat, input, List.take_of_length_le (Nat.le_of_eq
    (LeanKey.Spec.digestBytes_length _))] at hashed
  simp only [index_bytes, LeanKey.digest, LeanKey.keccak256, ← hashed,
    (digest_window _).1, (digest_window _).2, digestAt]

end Spec.Fast
