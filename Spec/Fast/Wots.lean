import Spec.Fast.Digits
import Spec.Fast.Counter
import Spec.Fast.Secrets
import Spec.Correct.Wots

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes be adrs chain CHAIN N)

theorem chain_frame (r : Region) (fits : 58 ≤ r.len.toNat) (s : Buf) (start stop : UInt32) :
    Out (r.off.toNat + 36) 22 s (chainF r fits s start stop) := by
  rw [chainF]
  split
  · have word := putBE_out (wordR r fits) start.toUInt64 (by simp) s
    have value := sponge_out_frame 1 (inR r fits) (valR r fits) (putBE (wordR r fits) start.toUInt64 s 0)
    simp only [wordR_off, wordR_len, valR_off, valR_len] at word value
    intro pos low outside
    rw [chain_frame _ _ _ _ _ pos low outside]
    exact (value pos low (by omega)).trans (word pos low (by omega))
  · exact fun _ _ _ => rfl
termination_by stop.toNat - start.toNat
decreasing_by apply chain_dec; assumption

def chainHeader (pub : Bytes) (layer tree leaf : Nat) : Bytes :=
  pub ++ (be 1 layer ++ be 8 tree ++ be 1 CHAIN ++ be 4 leaf)

theorem chain_slot (s : Buf) (pub : Bytes) (layer tree leaf : Nat) (index start stop : UInt32)
    (small : index < 36) (width : pub.length = N)
    (header : bytesAt s 700 32 = chainHeader pub layer tree leaf) :
    let slot := 3240 + 18 * index
    let staged := copy (put32 s 732 index) slot 740 18
    let hashed := chainF wotsRegion (by decide) staged start stop
    let result := copy hashed 740 slot 18
    bytesAt result slot.toNat 18 = chain pub layer tree leaf index.toNat
      (bytesAt s slot.toNat 18) start.toNat stop.toNat ∧
    ∀ pos, 400 ≤ pos → (pos < 732 ∨ 758 ≤ pos) → (pos < slot.toNat ∨ slot.toNat + 18 ≤ pos) →
      at_ result pos = at_ s pos := by
  let slot := 3240 + 18 * index
  have limit : index.toNat < 36 := UInt32.lt_iff_toNat_lt.mp small
  have offset : slot.toNat = 3240 + 18 * index.toNat := by
    simp only [slot, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
  have fits : slot.toNat + (18 : UInt32).toNat ≤ arena := by unfold arena; simp; omega
  let staged := copy (put32 s 732 index) slot 740 18
  let hashed := chainF wotsRegion (by decide) staged start stop
  have word := put32_writes s 732 index (by decide)
  have stage := copy_spec (put32 s 732 index) slot 740 18 fits (by decide) (.inr (by simp; omega))
  have save := copy_spec hashed 740 slot 18 (by decide) fits (.inl (by simp; omega))
  simp only [UInt32.reduceToNat] at word stage save
  have fixed : bytesAt staged 700 36 = chainHeader pub layer tree leaf ++ be 4 index.toNat := by
    rw [stage.out.bytesAt (by decide) (.inl (by decide)), show 36 = 32 + 4 by rfl, bytesAt_add,
      word.out.bytesAt (by decide) (.inl (by decide)), header, show 700 + 32 = 732 by rfl, word.bytes]
  let previous := LeanKey.toNat (bytesAt staged 736 4)
  have input : msgL staged wotsRegion = pub ++ adrs layer tree CHAIN leaf index.toNat previous ++
      bytesAt s slot.toNat 18 := by
    rw [chain_split _ _ rfl]
    change bytesAt staged 700 36 ++ bytesAt staged 736 4 ++ bytesAt staged 740 18 = _
    rw [fixed, stage.bytes, word.out.bytesAt (by omega) (.inr (by omega))]
    simp only [chainHeader, adrs, previous, encode_window, List.append_assoc]
  constructor
  · rw [save.bytes]
    exact chainF_spec wotsRegion (by decide) rfl pub _ previous layer tree leaf index.toNat stop.toNat
      staged start stop (Nat.sub_le ..) width input
  · intro pos low scratch outside
    have frame : Out 736 22 staged hashed := chain_frame wotsRegion (by decide) staged start stop
    exact (save.frame pos outside).trans ((frame pos low (by omega)).trans
      ((stage.frame pos (by omega)).trans (word.frame pos (by omega))))

def stops (s : Buf) (signing : Bool) (index : Nat) : Nat :=
  if signing then ((List.range 36).map (nibble s)).getD index 0 else LeanKey.W - 1

private theorem stops_same {s mid : Buf} (same : bytesAt mid 3100 32 = bytesAt s 3100 32)
    (signing : Bool) : stops mid signing = stops s signing := by
  have digits : nibble mid = nibble s := by funext index; rw [nibble, nibble, same]
  funext index; rw [stops, stops, digits]

theorem wots_chains (s : Buf) (signing : Bool) (pub : Bytes) (layer tree leaf : Nat)
    (starts : List Bytes) (index : UInt32) (width : pub.length = N)
    (size : index.toNat + starts.length = 36)
    (header : bytesAt s 700 32 = chainHeader pub layer tree leaf)
    (input : LeanKey.chunks (bytesAt s (3240 + 18 * index.toNat) (18 * starts.length)) N = starts) :
    let result := wotsChains s signing index
    let base := 3240 + 18 * index.toNat
    bytesAt result base (18 * starts.length) = ((starts.zipIdx index.toNat).map fun pair =>
      chain pub layer tree leaf pair.2 pair.1 0 (stops s signing pair.2)).flatten ∧
    ∀ pos, 400 ≤ pos → (pos < 732 ∨ 758 ≤ pos) → (pos < base ∨ 3888 ≤ pos) →
      at_ result pos = at_ s pos := by
  induction starts generalizing s index with
  | nil =>
    have done : ¬ index < 36 := by rw [UInt32.lt_iff_toNat_lt]; simp at size ⊢; omega
    rw [wotsChains, dite_eq_right done]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | cons start rest prior =>
    rw [List.length_cons] at size input
    have bound : index.toNat < 36 := by omega
    have small : index < 36 := UInt32.lt_iff_toNat_lt.mpr bound
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    let byte := (load s (3100 + index / 2)).toUInt32
    let stop := if signing then (if index % 2 = 0 then byte >>> 4 else byte &&& 15) else 15
    have count : stop.toNat = stops s signing index.toNat := by
      cases signing with
      | true => exact chain_digit s index small
      | false => rfl
    let slot := 3240 + 18 * index
    have offset : slot.toNat = 3240 + 18 * index.toNat := by
      simp only [slot, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    let staged := copy (put32 s 732 index) slot 740 18
    let mid := copy (chainF wotsRegion (by decide) staged 0 stop) 740 slot 18
    obtain ⟨written, frame⟩ := chain_slot s pub layer tree leaf index 0 stop small width header
    change ∀ pos, 400 ≤ pos → (pos < 732 ∨ 758 ≤ pos) → (pos < slot.toNat ∨ slot.toNat + 18 ≤ pos) →
      at_ mid pos = at_ s pos at frame
    have length : 18 * (rest.length + 1) = 18 + 18 * rest.length := by omega
    rw [length, bytesAt_add, LeanKey.Spec.Correct.chunks_append (by decide)
      (by rw [bytesAt_length]; rfl)] at input
    obtain ⟨first, tail⟩ := List.cons.inj input
    have saved : bytesAt mid slot.toNat 18 = chain pub layer tree leaf index.toNat start 0
        (stops s signing index.toNat) := by
      rw [written, count, offset, first, show (0 : UInt32).toNat = 0 by rfl]
    have keep (off len : Nat) (low : 400 ≤ off) (scratch : off + len ≤ 732 ∨ 758 ≤ off)
        (apart : off + len ≤ slot.toNat ∨ slot.toNat + 18 ≤ off) : bytesAt mid off len = bytesAt s off len :=
      bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)
    have advance : 3240 + 18 * (index + 1).toNat = 3240 + 18 * index.toNat + 18 := by omega
    have later := prior mid (index + 1) (by omega)
      ((keep 700 32 (by decide) (.inl (by decide)) (.inl (by omega))).trans header) (by
        rw [advance, keep _ _ (by omega) (.inr (by omega)) (.inr (by omega)), tail])
    obtain ⟨output, outside⟩ := later
    have same := stops_same (keep 3100 32 (by decide) (.inr (by decide)) (.inl (by omega))) signing
    rw [advance, inc, same] at output
    rw [wotsChains, dite_eq_left small]
    constructor
    · have kept : bytesAt (wotsChains mid signing (index + 1)) (3240 + 18 * index.toNat) 18 =
          bytesAt mid slot.toNat 18 := by
        rw [offset]; exact bytesAt_congr fun pos low high => outside pos (by omega) (.inr (by omega)) (.inl (by omega))
      rw [List.length_cons, length, bytesAt_add, kept, saved, output, List.zipIdx_cons,
        List.map_cons, List.flatten_cons]
    · intro pos low scratch apart
      exact (outside pos low scratch (by omega)).trans (frame pos low scratch (by omega))

theorem wots_values (s : Buf) (layer tree leaf : UInt32) (signing : Bool) :
    let result := wotsValues s layer tree leaf signing
    let pub := bytesAt s 432 18
    let starts := LeanKey.wotsSecrets pub (bytesAt s 400 32) layer.toNat tree.toNat leaf.toNat
    bytesAt result 3240 648 = (starts.zipIdx.map fun pair =>
      chain pub layer.toNat tree.toNat leaf.toNat pair.2 pair.1 0 (stops s signing pair.2)).flatten ∧
    ∀ pos, 400 ≤ pos → (pos < 700 ∨ 772 ≤ pos) → (pos < 3240 ∨ 3888 ≤ pos) →
      at_ result pos = at_ s pos := by
  let pub := bytesAt s 432 18
  let starts := LeanKey.wotsSecrets pub (bytesAt s 400 32) layer.toNat tree.toNat leaf.toNat
  let staged := copy (address s layer tree 5 leaf 0 0) 400 740 32
  let expanded := shakeAt staged 700 72 3240 648
  let ready := address expanded layer tree 0 leaf 0 0
  have size : starts.length = 36 := (LeanKey.Spec.secrets_uniform pub (bytesAt s 400 32) 36
    (adrs layer.toNat tree.toNat LeanKey.WOTS_PRF leaf.toNat)).2
  have stage := (address_writes s layer tree 5 leaf 0 0).extend 400 740 32 rfl (by decide) (by decide) (by decide)
  have expand : Out 3240 648 staged expanded := hashWork_frame staged 31 (src := 700) (len := 72)
    (dst := 3240) (count := 648) (by unfold Window; decide) (by unfold Window; decide)
  have tag := address_writes expanded layer tree 0 leaf 0 0
  have same (pos : Nat) (low : 400 ≤ pos) (scratch : pos < 700 ∨ 772 ≤ pos)
      (slots : pos < 3240 ∨ 3888 ≤ pos) : at_ ready pos = at_ s pos :=
    (tag.frame pos (by omega)).trans ((expand pos low slots).trans (stage.frame pos scratch))
  have header : bytesAt ready 700 32 = chainHeader pub layer.toNat tree.toNat leaf.toNat := by
    have publicSeed : bytesAt expanded 432 18 = pub := by
      rw [expand.bytesAt (by decide) (.inl (by decide)), stage.out.bytesAt (by decide) (.inl (by decide))]
    have data := tag.bytes
    rw [publicSeed, show 40 = 32 + 8 by rfl, bytesAt_add] at data
    have full : bytesAt ready 700 32 ++ bytesAt ready 732 8 =
        chainHeader pub layer.toNat tree.toNat leaf.toNat ++ (be 4 0 ++ be 4 0) := by
      simpa only [ready, chainHeader, adrs, LeanKey.CHAIN, UInt32.reduceToNat, List.append_assoc] using data
    exact (List.append_inj full (by simp [chainHeader, pub, bytesAt_length, LeanKey.Spec.be_length])).1
  have input : LeanKey.chunks (bytesAt ready 3240 648) N = starts := by
    rw [tag.out.bytesAt (by decide) (.inr (by decide))]; exact wots_secrets s layer tree leaf
  have digits : bytesAt ready 3100 32 = bytesAt s 3100 32 :=
    bytesAt_congr fun pos low high => same pos (by omega) (.inr (by omega)) (.inl (by omega))
  have done := wots_chains ready signing pub layer.toNat tree.toNat leaf.toNat starts 0
    (bytesAt_length ..) (by rw [size]; decide) header (by rw [size]; exact input)
  obtain ⟨output, outside⟩ := done
  rw [size, stops_same digits signing] at output
  exact ⟨output, fun pos low scratch slots => (outside pos low (by omega) slots).trans (same pos low scratch slots)⟩

theorem wots_marked (s : Buf) (layer tree leaf dst : UInt32) (marked : at_ s 646 ≠ 0)
    (low : 4096 ≤ dst.toNat) (fits : dst.toNat + 652 ≤ arena) :
    at_ (wotsSignF s layer tree leaf dst) 646 ≠ 0 := by
  have header := (address_writes s layer tree 7 leaf 0 0).extend 610 740 18 rfl (by decide) (by decide) (by decide)
  have search := wots_counter_spec s layer tree leaf dst
  dsimp only at search
  generalize LeanKey.wotsCounter (bytesAt s 432 18) layer.toNat tree.toNat leaf.toNat
    (bytesAt s 610 18) LeanKey.ATTEMPTS 0 = outcome at search
  cases search with
  | exhausted flag => rw [flag]; decide
  | found hashed counter frame done =>
    let values := wotsValues hashed layer tree leaf true
    have outside := (wots_values hashed layer tree leaf true).2
    have encoded := put32_writes values 3236 counter (by decide)
    have saved := copy_spec (put32 values 3236 counter) 3236 dst 652 (by decide) fits (.inl (by simp; omega))
    rw [done, saved.frame 646 (.inl (by omega)), encoded.frame 646 (.inl (by decide)),
      outside 646 (by decide) (.inl (by decide)) (.inl (by decide)),
      frame 646 (by decide) (.inl (by decide)) (.inl (by decide)), header.frame 646 (.inl (by decide))]
    exact marked

theorem wots_sign_spec (s : Buf) (layer tree leaf dst : UInt32) (clean : at_ s 646 = 0)
    (low : 4096 ≤ dst.toNat) (fits : dst.toNat + 652 ≤ arena) :
    let result := wotsSignF s layer tree leaf dst
    let signature := if at_ result 646 = 0 then some (bytesAt result dst.toNat 652) else none
    signature = LeanKey.wotsSign (bytesAt s 432 18) (bytesAt s 400 32)
      layer.toNat tree.toNat leaf.toNat (bytesAt s 610 18) ∧
    (at_ result 646 = 0 → ∀ pos, 400 ≤ pos → (pos < 700 ∨ 772 ≤ pos) →
      (pos < 3100 ∨ 3888 ≤ pos) → (pos < dst.toNat ∨ dst.toNat + 652 ≤ pos) →
      at_ result pos = at_ s pos) := by
  have header := (address_writes s layer tree 7 leaf 0 0).extend 610 740 18 rfl (by decide) (by decide) (by decide)
  have search := wots_counter_spec s layer tree leaf dst
  dsimp only at search ⊢
  rw [LeanKey.wotsSign]
  generalize LeanKey.wotsCounter (bytesAt s 432 18) layer.toNat tree.toNat leaf.toNat
    (bytesAt s 610 18) LeanKey.ATTEMPTS 0 = outcome at search ⊢
  cases search with
  | exhausted flag =>
    rw [flag, ite_eq_right (by decide)]
    exact ⟨rfl, fun impossible => False.elim (by contradiction)⟩
  | found hashed counter frame done =>
    have same (pos : Nat) (left : 400 ≤ pos) (right : pos < 700) : at_ hashed pos = at_ s pos :=
      (frame pos left (.inl (by omega)) (.inl (by omega))).trans (header.frame pos (.inl right))
    have pub : bytesAt hashed 432 18 = bytesAt s 432 18 :=
      bytesAt_congr fun pos left right => same pos (by omega) (by omega)
    have seed : bytesAt hashed 400 32 = bytesAt s 400 32 :=
      bytesAt_congr fun pos left right => same pos left (by omega)
    let values := wotsValues hashed layer tree leaf true
    obtain ⟨output, outside⟩ := wots_values hashed layer tree leaf true
    have encoded := put32_writes values 3236 counter (by decide)
    have saved := copy_spec (put32 values 3236 counter) 3236 dst 652 (by decide) fits (.inl (by simp; omega))
    simp only [UInt32.reduceToNat] at encoded saved
    have ready : at_ values 646 = 0 := (outside 646 (by decide) (.inl (by decide)) (.inl (by decide))).trans
      ((same 646 (by decide) (by decide)).trans clean)
    rw [done]
    constructor
    · rw [saved.frame 646 (.inl (by omega)), encoded.frame 646 (.inl (by decide)), ready,
        ite_eq_left rfl, saved.bytes, show 652 = 4 + 648 by rfl, bytesAt_add, encoded.bytes,
        encoded.out.bytesAt (by decide) (.inr (by decide)), show 3236 + 4 = 3240 by rfl, output, pub, seed]
      rfl
    · intro _ pos min scratch work apart
      exact (saved.frame pos apart).trans ((encoded.frame pos (by omega)).trans
        ((outside pos min scratch (by omega)).trans ((frame pos min (by omega) (by omega)).trans
          (header.frame pos (by simp; omega)))))

theorem wots_pk_spec (s : Buf) (layer tree leaf dst : UInt32)
    (low : 4096 ≤ dst.toNat) (fits : dst.toNat + 18 ≤ arena) :
    let result := wotsPkF s layer tree leaf dst
    bytesAt result dst.toNat 18 = LeanKey.wotsPk (bytesAt s 432 18) (bytesAt s 400 32)
      layer.toNat tree.toNat leaf.toNat ∧
    ∀ pos, 400 ≤ pos → (pos < 700 ∨ 772 ≤ pos) → (pos < 3200 ∨ 3888 ≤ pos) →
      (pos < dst.toNat ∨ dst.toNat + 18 ≤ pos) → at_ result pos = at_ s pos := by
  let values := wotsValues s layer tree leaf false
  let tagged := address values layer tree 1 leaf 0 0
  let staged := copy tagged 700 3200 40
  obtain ⟨output, outside⟩ := wots_values s layer tree leaf false
  have pub : bytesAt values 432 18 = bytesAt s 432 18 :=
    bytesAt_congr fun pos left right => outside pos (by omega) (.inl (by omega)) (.inl (by omega))
  have tag := address_writes values layer tree 1 leaf 0 0
  have copied := copy_spec tagged 700 3200 40 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at copied
  have source : Window 3200 688 := by unfold Window; decide
  have target : Window dst 18 := ⟨by omega, fits⟩
  have hash := hashWork_keccak staged source target (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [wotsPkF, hashAt, hash, show 688 = 40 + 648 by rfl, bytesAt_add, copied.bytes,
      copied.out.bytesAt (by decide) (.inr (by decide)), tag.bytes, pub,
      tag.out.bytesAt (by decide) (.inr (by decide)), show 3200 + 40 = 3240 by rfl, output]
    rfl
  · intro pos min scratch work apart
    exact (hashWork_frame staged 1 source target pos min apart).trans
      ((copied.frame pos (by omega)).trans ((tag.frame pos (by omega)).trans
        (outside pos min scratch (by omega))))

theorem wots_verified (s : Buf) (layer tree leaf dst : UInt32) (clean : at_ s 646 = 0)
    (low : 4096 ≤ dst.toNat) (fits : dst.toNat + 652 ≤ arena)
    (success : at_ (wotsSignF s layer tree leaf dst) 646 = 0) :
    let signature := bytesAt (wotsSignF s layer tree leaf dst) dst.toNat 652
    let publicKey := bytesAt (wotsPkF s layer tree leaf dst) dst.toNat 18
    LeanKey.wotsPkFromSig (bytesAt s 432 18) layer.toNat tree.toNat leaf.toNat
      (bytesAt s 610 18) signature = some publicKey := by
  have signed := (wots_sign_spec s layer tree leaf dst clean low fits).1
  simp only [success, ite_true] at signed
  have verified := LeanKey.Spec.Correct.wots_correct signed.symm
  rw [List.take_of_length_le (by rw [bytesAt_length]; decide)] at verified
  dsimp only
  rw [(wots_pk_spec s layer tree leaf dst low (by omega)).1]
  exact verified

end Spec.Fast
