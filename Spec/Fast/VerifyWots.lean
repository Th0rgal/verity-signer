import LeanKey.Fast.VerifyWots
import Spec.Fast.Wots
import Spec.Fast.VerifyDigits

namespace Spec.Fast

open LeanKey.Fast
open LeanKey (Bytes N chain adrs be chunks)

def verifiedEnd (pub : Bytes) (layer tree leaf : Nat) (digits : List Nat) (pair : Bytes × Nat) :=
  chain pub layer tree leaf pair.2 pair.1 (digits.getD pair.2 0) (LeanKey.W - 1)

theorem verifyChains_exact (s : Buf) (pub : Bytes) (layer tree leaf : Nat) (digits : List Nat)
    (starts : List Bytes) (index : UInt32) (width : pub.length = N)
    (size : index.toNat + starts.length = 36)
    (header : bytesAt s 700 32 = chainHeader pub layer tree leaf)
    (values : (List.range 36).map (nibble s) = digits)
    (input : chunks (bytesAt s (3240 + 18 * index.toNat) (18 * starts.length)) N = starts) :
    let result := verifyChains s index
    let base := 3240 + 18 * index.toNat
    bytesAt result base (18 * starts.length) =
      ((starts.zipIdx index.toNat).map (verifiedEnd pub layer tree leaf digits)).flatten ∧
    ∀ pos, 400 ≤ pos → (pos < 732 ∨ 758 ≤ pos) → (pos < base ∨ 3888 ≤ pos) →
      at_ result pos = at_ s pos := by
  induction starts generalizing s index with
  | nil =>
    have done : ¬ index < 36 := by rw [UInt32.lt_iff_toNat_lt]; simp at size ⊢; omega
    rw [verifyChains, dite_eq_right done]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | cons value rest prior =>
    rw [List.length_cons] at size input
    have small : index < 36 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    let byte := (load s (3100 + index / 2)).toUInt32
    let start := if index % 2 = 0 then byte >>> 4 else byte &&& 15
    have digit : start.toNat = digits.getD index.toNat 0 := by rw [← values]; exact chain_digit s index small
    let slot := 3240 + 18 * index
    have offset : slot.toNat = 3240 + 18 * index.toNat := by
      simp only [slot, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    let staged := copy (put32 s 732 index) slot 740 18
    let mid := copy (chainF wotsRegion (by decide) staged start 15) 740 slot 18
    obtain ⟨written, frame⟩ := chain_slot s pub layer tree leaf index start 15 small width header
    change ∀ pos, 400 ≤ pos → (pos < 732 ∨ 758 ≤ pos) → (pos < slot.toNat ∨ slot.toNat + 18 ≤ pos) →
      at_ mid pos = at_ s pos at frame
    have length : 18 * (rest.length + 1) = 18 + 18 * rest.length := by omega
    rw [length, bytesAt_add, LeanKey.Spec.Correct.chunks_append (by decide)
      (by rw [bytesAt_length]; rfl)] at input
    obtain ⟨first, tail⟩ := List.cons.inj input
    have saved : bytesAt mid slot.toNat 18 = verifiedEnd pub layer tree leaf digits (value, index.toNat) := by
      rw [written, digit, offset, first]; rfl
    have keep (off len : Nat) (low : 400 ≤ off) (scratch : off + len ≤ 732 ∨ 758 ≤ off)
        (apart : off + len ≤ slot.toNat ∨ slot.toNat + 18 ≤ off) : bytesAt mid off len = bytesAt s off len :=
      bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)
    have same : nibble mid = nibble s := by
      funext idx
      rw [nibble, nibble, keep 3100 32 (by decide) (.inr (by decide)) (.inl (by omega))]
    have advance : 3240 + 18 * (index + 1).toNat = 3240 + 18 * index.toNat + 18 := by omega
    obtain ⟨output, outside⟩ := prior mid (index + 1) (by omega)
      ((keep 700 32 (by decide) (.inl (by decide)) (.inl (by omega))).trans header)
      (by rw [same, values]) (by rw [advance, keep _ _ (by omega) (.inr (by omega)) (.inr (by omega)), tail])
    rw [advance, inc] at output
    rw [verifyChains, dite_eq_left small]
    constructor
    · have kept : bytesAt (verifyChains mid (index + 1)) (3240 + 18 * index.toNat) 18 =
          bytesAt mid slot.toNat 18 := by
        rw [offset]; exact bytesAt_congr fun pos low high => outside pos (by omega) (.inr (by omega)) (.inl (by omega))
      rw [List.length_cons, length, bytesAt_add, kept, saved, output, List.zipIdx_cons,
        List.map_cons, List.flatten_cons]
    · intro pos low scratch apart
      exact (outside pos low scratch (by omega)).trans (frame pos low scratch (by omega))

def WotsFinishFrame (s result : Buf) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 758 ≤ pos) →
    (pos < 3200 ∨ 3888 ≤ pos) → at_ result pos = at_ s pos

theorem finishWots_exact (s : Buf) (layer tree leaf src : UInt32)
    (low : 26186 ≤ src.toNat) (high : src.toNat + 652 ≤ 28646) :
    let starts := chunks (bytesAt s (src.toNat + 4) 648) N
    let pub := bytesAt s 432 18
    let digits := (List.range 36).map (nibble s)
    let ends := (starts.zipIdx.map (verifiedEnd pub layer.toNat tree.toNat leaf.toNat digits)).flatten
    let result := finishWotsF s layer tree leaf src
    bytesAt result 610 18 = LeanKey.th pub (adrs layer.toNat tree.toNat LeanKey.WOTS_PK leaf.toNat) ends ∧
      WotsFinishFrame s result := by
  let pub := bytesAt s 432 18
  let starts := chunks (bytesAt s (src.toNat + 4) 648) N
  let slots := copy s (src + 4) 3240 648
  let ready := address slots layer tree 0 leaf 0 0
  let ends := verifyChains ready 0
  let tagged := address ends layer tree 1 leaf 0 0
  let staged := copy tagged 700 3200 40
  have size : starts.length = 36 := by simp [starts, chunks, bytesAt_length, N]
  have offset : (src + 4).toNat = src.toNat + 4 := by rw [UInt32.toNat_add]; simp; omega
  have loaded := copy_spec s (src + 4) 3240 648 (by unfold arena; simp; omega) (by decide) (.inr (by simp; omega))
  simp only [offset, UInt32.reduceToNat] at loaded
  have tag := address_writes slots layer tree 0 leaf 0 0
  have header : bytesAt ready 700 32 = chainHeader pub layer.toNat tree.toNat leaf.toNat := by
    have data := tag.bytes
    rw [loaded.out.bytesAt (by decide) (.inl (by decide)), show 40 = 32 + 8 by rfl, bytesAt_add] at data
    have full : bytesAt ready 700 32 ++ bytesAt ready 732 8 =
        chainHeader pub layer.toNat tree.toNat leaf.toNat ++ (be 4 0 ++ be 4 0) := by
      simpa only [ready, pub, chainHeader, adrs, LeanKey.CHAIN, UInt32.reduceToNat, List.append_assoc] using data
    exact (List.append_inj full (by simp [chainHeader, pub, bytesAt_length, LeanKey.Spec.be_length])).1
  have digits : nibble ready = nibble s := by
    funext idx
    rw [nibble, nibble, tag.out.bytesAt (by decide) (.inr (by decide)),
      loaded.out.bytesAt (by decide) (.inl (by decide))]
  have input : chunks (bytesAt ready 3240 648) N = starts := by
    rw [tag.out.bytesAt (by decide) (.inr (by decide)), loaded.bytes]
  obtain ⟨output, outside⟩ := verifyChains_exact ready pub layer.toNat tree.toNat leaf.toNat
    ((List.range 36).map (nibble s)) starts 0 (bytesAt_length ..) (by rw [size]; decide) header
    (by rw [digits]) (by rw [size]; exact input)
  simp only [size, UInt32.reduceToNat, Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at output outside
  have frame (pos : Nat) (min : 400 ≤ pos) (scratch : pos < 700 ∨ 758 ≤ pos)
      (work : pos < 3240 ∨ 3888 ≤ pos) : at_ ends pos = at_ s pos :=
    (outside pos min (by omega) work).trans ((tag.frame pos (by omega)).trans (loaded.frame pos work))
  have seed : bytesAt ends 432 18 = pub := bytesAt_congr fun pos lo hi => frame pos (by omega) (by omega) (by omega)
  have key := address_writes ends layer tree 1 leaf 0 0
  have copied := copy_spec tagged 700 3200 40 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at copied
  have source : Window 3200 688 := by unfold Window; decide
  have target : Window 610 18 := by unfold Window; decide
  have hash := hashWork_keccak staged source target (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [finishWotsF, hashAt, hash, show 688 = 40 + 648 by rfl, bytesAt_add, copied.bytes,
      copied.out.bytesAt (by decide) (.inr (by decide)), key.bytes, seed,
      key.out.bytesAt (by decide) (.inr (by decide)), show 3200 + 40 = 3240 by rfl, output]
    rfl
  · intro pos min dest scratch work
    exact (hashWork_frame staged 1 source target pos min dest).trans
      ((copied.frame pos (by omega)).trans ((key.frame pos (by omega)).trans (frame pos min scratch (by omega))))

def readWots (s : Buf) : Option Bytes :=
  if at_ s 646 = 0 then some (bytesAt s 610 18) else none

def VerifyWotsFrame (s result : Buf) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → pos ≠ 646 → (pos < 700 ∨ 762 ≤ pos) →
    (pos < 3100 ∨ 3132 ≤ pos) → (pos < 3200 ∨ 3888 ≤ pos) → at_ result pos = at_ s pos

theorem verifyWots_exact (s : Buf) (layer tree leaf src : UInt32)
    (low : 26186 ≤ src.toNat) (high : src.toNat + 652 ≤ 28646) :
    let result := verifyWotsF s layer tree leaf src
    readWots result = (if at_ s 646 = 0 then LeanKey.wotsPkFromSig (bytesAt s 432 18)
      layer.toNat tree.toNat leaf.toNat (bytesAt s 610 18) (bytesAt s src.toNat 652) else none) ∧
      VerifyWotsFrame s result := by
  let hashed := verifyDigitsF s layer tree leaf src
  obtain ⟨digits, frame⟩ := verifyDigits_exact s layer tree leaf src low high
  have flag : at_ hashed 646 = at_ s 646 := frame 646 (by decide) (.inl (by decide)) (.inl (by decide))
  have valid : digitSum hashed 0 0 = 340 ↔ (LeanKey.digits (bytesAt s 432 18) layer.toNat tree.toNat
      leaf.toNat (bytesAt s 610 18) (bytesAt s src.toNat 4)).sum = LeanKey.T := by
    rw [← UInt32.toNat_inj, digit_sum, digits]; rfl
  dsimp only [verifyWotsF, LeanKey.wotsPkFromSig]
  rw [show 652 = 4 + 648 by rfl, bytesAt_add, List.take_left' (bytesAt_length ..),
    List.drop_left' (bytesAt_length ..)]
  by_cases ok : digitSum hashed 0 0 = 340
  · have accepted := valid.mp ok
    rw [ite_eq_left ok, accepted, ite_eq_right (show ¬ LeanKey.T ≠ LeanKey.T from fun bad => bad rfl)]
    obtain ⟨key, keep⟩ := finishWots_exact hashed layer tree leaf src low high
    have seed : bytesAt hashed 432 18 = bytesAt s 432 18 :=
      bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)
    have values : bytesAt hashed (src.toNat + 4) 648 = bytesAt s (src.toNat + 4) 648 :=
      bytesAt_congr fun pos left _ => frame pos (by omega) (by omega) (by omega)
    constructor
    · rw [readWots, keep 646 (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)),
        flag, key, seed, values, digits]
      rfl
    · intro pos min dest _ scratch digest work
      exact (keep pos min dest (by omega) work).trans (frame pos min scratch digest)
  · rw [ite_eq_right ok, ite_eq_left (mt valid.mpr ok)]
    constructor
    · have failed : at_ (store hashed 646 1) 646 = 1 := by rw [store_at _ _ _ (by decide)]; rfl
      rw [readWots, failed, ite_eq_right (by decide), ite_self]
    · intro pos min _ notFlag scratch digest _
      rw [store_at _ _ _ (by decide), show (646 : UInt32).toNat = 646 by rfl, ite_eq_right (Ne.symm notFlag)]
      exact frame pos min scratch digest

end Spec.Fast
