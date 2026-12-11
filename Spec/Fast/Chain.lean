/-
  Spec.Fast.Chain: `thF` and `chainF` on the arena refine `th` and `chain`. A chain region holds
  `P || address || value`; each step writes the last address word big-endian and hashes the region
  onto its value bytes, which is one step of the fold in `LeanKey.chain`.
-/
import Spec.Fast.Sponge
import LeanKey.Fast.Chain
import LeanKey.Wots

namespace Spec.Fast
open LeanKey.Fast LeanKey.Keccak
open LeanKey (be adrs th chain N CHAIN Bytes)
open LeanKey.Spec (be_length th_length)

/-! ### Bytes of the arena by position -/

/-- The `l` bytes of the arena from byte `o` on. -/
def bytesAt (s : Buf) (o l : Nat) : List UInt8 := (List.range l).map fun q => at_ s (o + q)

theorem msgL_eq (s : Buf) (r : Region) : msgL s r = bytesAt s r.off.toNat r.len.toNat := rfl

theorem bytesAt_add (s : Buf) (o a b : Nat) :
    bytesAt s o (a + b) = bytesAt s o a ++ bytesAt s (o + a) b := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left; intro q _
  simp only [Function.comp, Nat.add_assoc]

theorem bytesAt_length (s : Buf) (o l : Nat) : (bytesAt s o l).length = l := by
  simp only [bytesAt, List.length_map, List.length_range]

theorem bytesAt_congr {s s' : Buf} {o l : Nat} (h : ∀ q, o ≤ q → q < o + l → at_ s' q = at_ s q) :
    bytesAt s' o l = bytesAt s o l := by
  simp only [bytesAt]
  apply List.map_congr_left; intro q hq
  have := List.mem_range.mp hq
  exact h _ (Nat.le_add_right _ _) (by omega)

theorem sub_off (r : Region) (a l : UInt32) (h) : (r.sub a l h).off.toNat = r.off.toNat + a.toNat := by
  simp only [Region.sub, Region.off_mk']; exact region_add r (by omega)

theorem sub_len (r : Region) (a l : UInt32) (h) : (r.sub a l h).len.toNat = l.toNat := by
  simp only [Region.sub, Region.len_mk']

/-- Bytes from 400 on outside `[o, o + l)` are unchanged. -/
def Out (o l : Nat) (s s' : Buf) : Prop :=
  ∀ q, 400 ≤ q → (q < o ∨ o + l ≤ q) → at_ s' q = at_ s q

theorem Out.bytesAt {o l : Nat} {s s' : Buf} (h : Out o l s s') {o' l' : Nat} (h4 : 400 ≤ o')
    (hd : o' + l' ≤ o ∨ o + l ≤ o') : bytesAt s' o' l' = bytesAt s o' l' :=
  bytesAt_congr fun q h1 h2 => h q (by omega) (by omega)

/-! ### The three parts of a chain region -/

@[simp] theorem wordR_off (r : Region) (h) : (wordR r h).off.toNat = r.off.toNat + 36 := by
  simp only [wordR]; exact sub_off r 36 4 _
@[simp] theorem wordR_len (r : Region) (h) : (wordR r h).len.toNat = 4 := by
  simp only [wordR, sub_len]; decide
@[simp] theorem valR_off (r : Region) (h) : (valR r h).off.toNat = r.off.toNat + 40 := by
  simp only [valR]; exact sub_off r 40 18 _
@[simp] theorem valR_len (r : Region) (h) : (valR r h).len.toNat = 18 := by
  simp only [valR, sub_len]; decide
@[simp] theorem inR_off (r : Region) (h) : (inR r h).off.toNat = r.off.toNat := by
  simp only [inR, sub_off]; simp
@[simp] theorem inR_len (r : Region) (h) : (inR r h).len.toNat = 58 := by
  simp only [inR, sub_len]; decide

theorem msgL_wordR (s : Buf) (r : Region) (h) : msgL s (wordR r h) = bytesAt s (r.off.toNat + 36) 4 := by
  rw [msgL_eq, wordR_off, wordR_len]
theorem msgL_valR (s : Buf) (r : Region) (h) : msgL s (valR r h) = bytesAt s (r.off.toNat + 40) 18 := by
  rw [msgL_eq, valR_off, valR_len]
theorem msgL_inR (s : Buf) (r : Region) (h) : msgL s (inR r h) = bytesAt s r.off.toNat 58 := by
  rw [msgL_eq, inR_off, inR_len]

theorem chain_split (s : Buf) (r : Region) (h58 : r.len.toNat = 58) :
    msgL s r = bytesAt s r.off.toNat 36 ++ bytesAt s (r.off.toNat + 36) 4 ++
      bytesAt s (r.off.toNat + 40) 18 := by
  rw [msgL_eq, h58]
  have e1 : bytesAt s r.off.toNat 58 = bytesAt s r.off.toNat 36 ++ bytesAt s (r.off.toNat + 36) 22 :=
    bytesAt_add s r.off.toNat 36 22
  have e2 : bytesAt s (r.off.toNat + 36) 22 =
      bytesAt s (r.off.toNat + 36) 4 ++ bytesAt s (r.off.toNat + 40) 18 :=
    bytesAt_add s (r.off.toNat + 36) 4 18
  rw [e1, e2, List.append_assoc]

theorem chain_parts {s : Buf} {r : Region} {x y z : List UInt8}
    (h : msgL s r = x ++ y ++ z) (hx : x.length = 36) (hy : y.length = 4)
    (h58 : r.len.toNat = 58) :
    bytesAt s r.off.toNat 36 = x ∧ bytesAt s (r.off.toNat + 36) 4 = y ∧
      bytesAt s (r.off.toNat + 40) 18 = z := by
  rw [chain_split s r h58] at h
  obtain ⟨h1, hz⟩ := List.append_inj h (by simp only [List.length_append, bytesAt_length, hx, hy])
  obtain ⟨hx', hy'⟩ := List.append_inj h1 (by simp only [bytesAt_length, hx])
  exact ⟨hx', hy', hz⟩

/-- An address without its last word. -/
def adrsPre (layer tree typ keypair word2 : Nat) : Bytes :=
  be 1 layer ++ be 8 tree ++ be 1 typ ++ be 4 keypair ++ be 4 word2

theorem adrs_eq (layer tree typ keypair word2 word3 : Nat) :
    adrs layer tree typ keypair word2 word3 = adrsPre layer tree typ keypair word2 ++ be 4 word3 := by
  simp only [adrs, adrsPre, List.append_assoc]

theorem adrsPre_length (layer tree typ keypair word2 : Nat) :
    (adrsPre layer tree typ keypair word2).length = 18 := by
  simp only [adrsPre, List.length_append, be_length]

/-! ### `setB` and `putBE` -/

theorem at_setB (s : Buf) (q : UInt32) (v : UInt8) (h) (p : Nat) :
    at_ (setB s q v h) p = if q.toNat = p then v else at_ s p := by
  simp only [setB]; rw [at_uset]; simp only [UInt32.toNat_toUSize]

theorem byte_shift (x : UInt64) (a : UInt32) (ha : a.toNat < 64) :
    (x >>> a.toUInt64).toUInt8 = (x.toNat / 2 ^ a.toNat).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64,
    Nat.shiftRight_eq_div_pow, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha]

/-- The shift of byte `k` of a region of at most 8 bytes is below 64. -/
theorem shift_lt (r : Region) (k : UInt32) (h : k < r.len) (hl : r.len.toNat ≤ 8) :
    (8 * (r.len - 1 - k)).toNat < 64 := by
  have hk := UInt32.lt_iff_toNat_lt.mp h
  have e1 : (r.len - 1).toNat = r.len.toNat - 1 := UInt32.toNat_sub_of_le _ _ (by idx)
  have e2 : (r.len - 1 - k).toNat = r.len.toNat - 1 - k.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by idx), e1]
  rw [UInt32.toNat_mul, e2]
  simp only [UInt32.reduceToNat]
  omega

/-- What `putBE` writes: byte `p` of the region, from `k` on, is the byte of weight `len - 1 - p`. -/
theorem putBE_at (r : Region) (x : UInt64) (hl : r.len.toNat ≤ 8) (s : Buf) (k : UInt32) (q : Nat) :
    at_ (putBE r x s k) q =
      if r.off.toNat + k.toNat ≤ q ∧ q < r.off.toNat + r.len.toNat
      then (x.toNat / 2 ^ (8 * (r.off.toNat + r.len.toNat - 1 - q))).toUInt8 else at_ s q := by
  unfold putBE
  split
  · next h =>
    have hk := UInt32.lt_iff_toNat_lt.mp h
    have hf := r.fits; unfold arena at hf
    have ho : (r.off + k).toNat = r.off.toNat + k.toNat := region_add r (by omega)
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
    rw [putBE_at r x hl _ (k + 1) q, at_setB, ho, hk1]
    have hs : (8 * (r.len - 1 - k)).toNat =
        8 * (r.off.toNat + r.len.toNat - 1 - (r.off.toNat + k.toNat)) := by
      have e1 : (r.len - 1).toNat = r.len.toNat - 1 := UInt32.toNat_sub_of_le _ _ (by idx)
      have e2 : (r.len - 1 - k).toNat = r.len.toNat - 1 - k.toNat :=
        by rw [UInt32.toNat_sub_of_le _ _ (by idx), e1]
      rw [UInt32.toNat_mul, e2]; simp only [UInt32.reduceToNat]; omega
    by_cases e : r.off.toNat + k.toNat = q
    · subst e
      have n : ¬ (r.off.toNat + (k.toNat + 1) ≤ r.off.toNat + k.toNat ∧
          r.off.toNat + k.toNat < r.off.toNat + r.len.toNat) := fun ⟨a, _⟩ => by omega
      have y : r.off.toNat + k.toNat ≤ r.off.toNat + k.toNat ∧
          r.off.toNat + k.toNat < r.off.toNat + r.len.toNat := ⟨Nat.le_refl _, by omega⟩
      rw [ite_cond_eq_true _ _ (eq_true rfl), ite_cond_eq_false _ _ (eq_false n),
        ite_cond_eq_true _ _ (eq_true y), byte_shift _ _ (shift_lt r k h hl), hs]
    · rw [ite_cond_eq_false _ _ (eq_false e)]
      by_cases c : r.off.toNat + k.toNat ≤ q ∧ q < r.off.toNat + r.len.toNat
      · have c' : r.off.toNat + (k.toNat + 1) ≤ q ∧ q < r.off.toNat + r.len.toNat :=
          ⟨by omega, c.2⟩
        rw [ite_cond_eq_true _ _ (eq_true c), ite_cond_eq_true _ _ (eq_true c')]
      · have c' : ¬ (r.off.toNat + (k.toNat + 1) ≤ q ∧ q < r.off.toNat + r.len.toNat) :=
          fun ⟨a, b⟩ => c ⟨by omega, b⟩
        rw [ite_cond_eq_false _ _ (eq_false c), ite_cond_eq_false _ _ (eq_false c')]
  · next h =>
    have : r.len.toNat ≤ k.toNat := Nat.le_of_not_lt fun x => h (UInt32.lt_iff_toNat_lt.mpr x)
    have n : ¬ (r.off.toNat + k.toNat ≤ q ∧ q < r.off.toNat + r.len.toNat) :=
      fun ⟨a, b⟩ => by omega
    rw [ite_cond_eq_false _ _ (eq_false n)]
termination_by r.len.toNat - k.toNat
decreasing_by exact put_dec (by assumption)

theorem putBE_out (r : Region) (x : UInt64) (hl : r.len.toNat ≤ 8) (s : Buf) :
    Out r.off.toNat r.len.toNat s (putBE r x s 0) := fun q _ ho => by
  rw [putBE_at r x hl]
  have n : ¬ (r.off.toNat + (0 : UInt32).toNat ≤ q ∧ q < r.off.toNat + r.len.toNat) :=
    fun ⟨a, b⟩ => by simp only [UInt32.toNat_zero] at a; omega
  rw [ite_cond_eq_false _ _ (eq_false n)]

/-- A 4-byte region after `putBE` of a 32-bit word holds its big-endian bytes. -/
theorem putBE_be4 (r : Region) (j : UInt32) (h4 : r.len.toNat = 4) (s : Buf) :
    msgL (putBE r j.toUInt64 s 0) r = be 4 j.toNat := by
  have e : ∀ p, p < 4 → at_ (putBE r j.toUInt64 s 0) (r.off.toNat + p) =
      (j.toNat / 256 ^ (3 - p)).toUInt8 := fun p hp => by
    rw [putBE_at r _ (by omega)]
    have y : r.off.toNat + (0 : UInt32).toNat ≤ r.off.toNat + p ∧
        r.off.toNat + p < r.off.toNat + r.len.toNat := ⟨by simp, by omega⟩
    rw [ite_cond_eq_true _ _ (eq_true y), UInt32.toNat_toUInt64, h4,
      show r.off.toNat + 4 - 1 - (r.off.toNat + p) = 3 - p by omega]
    have pm : (2 : Nat) ^ (8 * (3 - p)) = 256 ^ (3 - p) := by rw [Nat.pow_mul]
    rw [pm]
  rw [msgL_eq, h4]
  simp only [bytesAt, be]
  have L : List.range 4 = [0, 1, 2, 3] := rfl
  have R : [0, 1, 2, 3].reverse = [3, 2, 1, 0] := rfl
  rw [L, R]
  simp only [List.map_cons, List.map_nil]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]

/-! ### `thF` and `chainF` -/

theorem digest_range (a : KeccakState) :
    digestBytes #v[lane a 0, lane a 1, lane a 2, lane a 3] = (List.range 32).map (outByte a) := by
  have e : (32 - 1) / rate = 0 := by decide
  rw [digest_take, ← take_squeeze a 32, e]
  simp only [squeeze, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem take_range32 (f : Nat → UInt8) (n : Nat) (h : n ≤ 32) :
    ((List.range 32).map f).take n = (List.range n).map f := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_map, List.length_range, Nat.min_eq_left h]
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_map,
      List.getElem_range]

/-- The first bytes of Keccak-256 of the source region, for an output of at most 32 bytes. -/
theorem sponge_keccak256_take (src dst : Region) (s : Buf) (h : dst.len.toNat ≤ 32) :
    msgL (sponge padFirst src dst s) dst =
      (digestBytes (keccak256 (msgL s src))).take dst.len.toNat := by
  rw [sponge_out]
  have hd : digestBytes (keccak256 (msgL s src)) =
      (List.range 32).map (outByte (absorbed padFirst (msgL s src))) :=
    digest_range (absorbed padFirst (msgL s src))
  rw [hd, take_range32 _ _ h]

theorem sponge_out_frame (dom : UInt8) (src dst : Region) (s : Buf) :
    Out dst.off.toNat dst.len.toNat s (sponge dom src dst s) := fun q hq ho => by
  rw [sponge_at _ _ _ _ _ hq]
  have n : ¬ (dst.off.toNat ≤ q ∧ q < dst.off.toNat + dst.len.toNat) := fun ⟨a, b⟩ => by omega
  rw [ite_cond_eq_false _ _ (eq_false n)]

theorem chain_step (r : Region) (h : 58 ≤ r.len.toNat) (h58 : r.len.toNat = 58)
    (P v : Bytes) (w : Nat) (layer tree leaf i : Nat) (j : UInt32) (s : Buf)
    (hP : P.length = N)
    (hmsg : msgL s r = P ++ adrs layer tree CHAIN leaf i w ++ v) :
    msgL (thF (inR r h) (valR r h) (putBE (wordR r h) j.toUInt64 s 0)) r =
      P ++ adrs layer tree CHAIN leaf i j.toNat ++ th P (adrs layer tree CHAIN leaf i j.toNat) v := by
  let s₁ := putBE (wordR r h) j.toUInt64 s 0
  let s₂ := thF (inR r h) (valR r h) s₁
  change msgL s₂ r = P ++ adrs layer tree CHAIN leaf i j.toNat ++ th P (adrs layer tree CHAIN leaf i j.toNat) v
  have hx : (P ++ adrsPre layer tree CHAIN leaf i).length = 36 := by
    simp only [List.length_append, hP, adrsPre_length]; decide
  have hmsg' : msgL s r = (P ++ adrsPre layer tree CHAIN leaf i) ++ be 4 w ++ v := by
    rw [hmsg, adrs_eq]; simp only [List.append_assoc]
  obtain ⟨hA, -, hC⟩ := chain_parts hmsg' hx (be_length 4 w) h58
  have hout : Out (r.off.toNat + 36) 4 s s₁ := by
    have := putBE_out (wordR r h) j.toUInt64 (by simp) s
    simpa only [wordR_off, wordR_len] using this
  have hlow := r.low
  have h1A : bytesAt s₁ r.off.toNat 36 = bytesAt s r.off.toNat 36 :=
    hout.bytesAt (by omega) (Or.inl (Nat.le_refl _))
  have h1C : bytesAt s₁ (r.off.toNat + 40) 18 = bytesAt s (r.off.toNat + 40) 18 :=
    hout.bytesAt (by omega) (Or.inr (Nat.le_refl _))
  have h1B : bytesAt s₁ (r.off.toNat + 36) 4 = be 4 j.toNat := by
    rw [← msgL_wordR]; exact putBE_be4 (wordR r h) j (by simp) s
  have hmsg1 : msgL s₁ r = P ++ adrs layer tree CHAIN leaf i j.toNat ++ v := by
    rw [chain_split s₁ r h58, h1A, h1B, h1C, hA, hC, adrs_eq]; simp only [List.append_assoc]
  have hsp : Out (r.off.toNat + 40) 18 s₁ s₂ := by
    have h1 := sponge_out_frame 0x01 (inR r h) (valR r h) s₁
    simp only [valR_off, valR_len] at h1
    exact h1
  have h2A : bytesAt s₂ r.off.toNat 36 = bytesAt s₁ r.off.toNat 36 :=
    hsp.bytesAt (by omega) (Or.inl (by omega))
  have h2B : bytesAt s₂ (r.off.toNat + 36) 4 = bytesAt s₁ (r.off.toNat + 36) 4 :=
    hsp.bytesAt (by omega) (Or.inl (by omega))
  have h2C : bytesAt s₂ (r.off.toNat + 40) 18 = th P (adrs layer tree CHAIN leaf i j.toNat) v := by
    rw [← msgL_valR s₂ r h]
    have ht := sponge_keccak256_take (inR r h) (valR r h) s₁ (by simp)
    have hin : msgL s₁ (inR r h) = P ++ adrs layer tree CHAIN leaf i j.toNat ++ v := by
      rw [msgL_inR, ← h58, ← msgL_eq s₁ r]; exact hmsg1
    change msgL (sponge padFirst (inR r h) (valR r h) s₁) (valR r h) =
      th P (adrs layer tree CHAIN leaf i j.toNat) v
    rw [ht, hin, th, valR_len]; rfl
  rw [chain_split s₂ r h58, h2A, h2B, h2C, h1A, h1B, hA, adrs_eq]
  simp only [List.append_assoc]

theorem chainF_spec (r : Region) (h : 58 ≤ r.len.toNat) (h58 : r.len.toNat = 58)
    (P v : Bytes) (w : Nat) (layer tree leaf i : Nat) :
    ∀ (n : Nat) (s : Buf) (j stop : UInt32), stop.toNat - j.toNat ≤ n → P.length = N →
    msgL s r = P ++ adrs layer tree CHAIN leaf i w ++ v →
    msgL (chainF r h s j stop) (valR r h) = chain P layer tree leaf i v j.toNat stop.toNat
  | n, s, j, stop, hn, hP, hmsg => by
    unfold chainF
    split
    · next hj =>
      have hk := UInt32.lt_iff_toNat_lt.mp hj
      have := j.toNat_lt
      have := stop.toNat_lt
      have h1 : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; idx
      have hstep := chain_step r h h58 P v w layer tree leaf i j s hP hmsg
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hrec := chainF_spec r h h58 P (th P (adrs layer tree CHAIN leaf i j.toNat) v) j.toNat
        layer tree leaf i n' (thF (inR r h) (valR r h) (putBE (wordR r h) j.toUInt64 s 0)) (j + 1)
        stop (by rw [h1]; omega) hP hstep
      rw [hrec, h1]
      simp only [chain]
      have e1 : stop.toNat - j.toNat = (stop.toNat - (j.toNat + 1)) + 1 := by omega
      rw [e1, List.range'_succ, List.foldl_cons]
    · next hj =>
      have hk : stop.toNat ≤ j.toNat :=
        Nat.le_of_not_lt fun x => hj (UInt32.lt_iff_toNat_lt.mpr x)
      have hmsg' : msgL s r = (P ++ adrsPre layer tree CHAIN leaf i) ++ be 4 w ++ v := by
        rw [hmsg, adrs_eq]; simp only [List.append_assoc]
      have hx : (P ++ adrsPre layer tree CHAIN leaf i).length = 36 := by
        simp only [List.length_append, hP, adrsPre_length]; decide
      have hC := (chain_parts hmsg' hx (be_length 4 w) h58).2.2
      rw [msgL_valR, hC]
      simp only [chain]
      have e0 : List.range' j.toNat (stop.toNat - j.toNat) = [] := by
        have : stop.toNat - j.toNat = 0 := by omega
        rw [this]; simp [List.range']
      rw [e0]; rfl
termination_by n => n

end Spec.Fast
