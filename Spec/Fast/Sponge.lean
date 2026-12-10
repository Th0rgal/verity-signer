/-
  Spec.Fast.Sponge: the arena sponge `LeanKey.Fast.sponge` refines the `List` sponge of
  `LeanKey.Keccak`. The bytes it writes to the output region are `shake256` of the source region
  (`sponge_shake256`), or for a 32-byte region `digestBytes (keccak256 ..)` (`sponge_keccak256`).
-/
import Spec.Fast.Absorb
import Spec.Bytes

namespace Spec.Fast
open LeanKey.Fast LeanKey.Keccak
open LeanKey.Spec (wordBytes_length rateBytes_length squeeze_uniform flatten_uniform)

/-- `n` permutations. -/
def fIter : Nat → KeccakState → KeccakState
  | 0, a => a
  | n + 1, a => fIter n (keccakF1600 a)

/-- Output byte `q` of the sponge in state `a`. -/
def outByte (a : KeccakState) (q : Nat) : UInt8 :=
  (rateBytes (fIter (q / 136) a)).getD (q % 136) 0

theorem getD_wordBytes (w : UInt64) (k : Nat) (hk : k < 8) :
    (wordBytes w).getD k 0 = (w >>> (8 * k).toUInt64).toUInt8 := by
  simp only [wordBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

theorem getD_rateBytes (a : KeccakState) (p : Nat) (hp : p < 136) :
    (rateBytes a).getD p 0 = (lane a (p / 8) >>> (8 * (p % 8)).toUInt64).toUInt8 := by
  unfold rateBytes
  rw [getD_flatMap8 _ (fun i => wordBytes_length _) 17 p (by omega), getD_wordBytes _ _ (by omega)]

theorem getD_squeeze : ∀ (m : Nat) (a : KeccakState) (q : Nat), q < 136 * (m + 1) →
    (squeeze m a).flatten.getD q 0 = outByte a q
  | 0, a, q, h => by
    simp only [squeeze, List.flatten_cons, List.flatten_nil, List.append_nil, outByte]
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  | m + 1, a, q, h => by
    simp only [squeeze, List.flatten_cons, List.getD_eq_getElem?_getD]
    by_cases hq : q < 136
    · rw [List.getElem?_append_left (by rw [rateBytes_length _]; exact hq)]
      simp only [outByte, Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq, fIter,
        List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_right (by rw [rateBytes_length _]; omega), rateBytes_length _]
      have ih := getD_squeeze m (keccakF1600 a) (q - 136) (by omega)
      simp only [List.getD_eq_getElem?_getD] at ih
      rw [ih]
      simp only [outByte]
      have e1 : q / 136 = (q - 136) / 136 + 1 := by omega
      have e2 : q % 136 = (q - 136) % 136 := by omega
      rw [e1, e2]; rfl

theorem take_squeeze (a : KeccakState) (L : Nat) :
    (squeeze ((L - 1) / rate) a).flatten.take L = (List.range L).map (outByte a) := by
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_take, List.getElem?_map]
  by_cases hq : q < L
  · rw [ite_cond_eq_true _ _ (eq_true hq), List.getElem?_range hq, Option.map_some]
    have hl : q < ((squeeze ((L - 1) / rate) a).flatten).length := by
      rw [flatten_uniform (squeeze_uniform _ a).2, (squeeze_uniform _ a).1]; simp only [rate]; omega
    have := getD_squeeze ((L - 1) / rate) a q (by simp only [rate]; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at this
    rw [List.getElem?_eq_getElem hl, ← this]; rfl
  · rw [ite_cond_eq_false _ _ (eq_false hq), List.getElem?_eq_none (by rw [List.length_range]; omega)]
    rfl


theorem sb_lane (s : Buf) (p : UInt32) (hp : p < 136) :
    sb s p hp = (lane (view s) (p.toNat / 8) >>> (8 * (p.toNat % 8)).toUInt64).toUInt8 := by
  simp only [sb]
  have e1 : (p / 8).toNat = p.toNat / 8 := by idx
  rw [← e1, lane_view s (p / 8) (lane_lt hp) (by idx)]
  have e2 : (8 * (p % 8)).toUInt64 = (8 * (p.toNat % 8)).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    have : (8 * (p % 8)).toNat = 8 * (p.toNat % 8) := by idx
    rw [this]; omega
  rw [e2]

theorem wr_lo (r : Region) (s : Buf) (j p : UInt32) (h : j < r.len) (hp : p < 136) :
    Lo s (wr r s j p h hp) := by
  intro q hq
  simp only [wr]; rw [at_uset]
  have := r.low; have := r.fits; have := UInt32.lt_iff_toNat_lt.mp h
  split
  · next e => exfalso; simp only [UInt32.toNat_toUSize, UInt32.toNat_add] at e; unfold arena at *; omega
  · rfl

theorem wr_at (r : Region) (s : Buf) (j p : UInt32) (h : j < r.len) (hp : p < 136) (q : Nat) :
    at_ (wr r s j p h hp) q = if r.off.toNat + j.toNat = q then sb s p hp else at_ s q := by
  simp only [wr]; rw [at_uset]
  have := r.fits; have := UInt32.lt_iff_toNat_lt.mp h
  have e : (r.off + j).toUSize.toNat = r.off.toNat + j.toNat := by
    simp only [UInt32.toNat_toUSize, UInt32.toNat_add]; unfold arena at *; omega
  rw [e]

theorem fIter_succ (a : KeccakState) : ∀ m, fIter (m + 1) a = keccakF1600 (fIter m a)
  | 0 => rfl
  | m + 1 => fIter_succ (keccakF1600 a) m

/-- One output write followed by the rest of the squeeze. -/
theorem squeeze_glue (r : Region) (a : KeccakState) (s s' t : Buf) (j : UInt32) (h : j < r.len)
    (v : UInt8) (hv : v = outByte a j.toNat)
    (hs' : ∀ q, at_ s' q = if r.off.toNat + j.toNat = q then v else at_ s q)
    (ht : ∀ q, 400 ≤ q → at_ t q =
      if r.off.toNat + (j.toNat + 1) ≤ q ∧ q < r.off.toNat + r.len.toNat
      then outByte a (q - r.off.toNat) else at_ s' q) :
    ∀ q, 400 ≤ q → at_ t q =
      if r.off.toNat + j.toNat ≤ q ∧ q < r.off.toNat + r.len.toNat
      then outByte a (q - r.off.toNat) else at_ s q := by
  intro q hq
  have hj := UInt32.lt_iff_toNat_lt.mp h
  rw [ht q hq, hs' q]
  by_cases e : r.off.toNat + j.toNat = q
  · subst e
    have c1 : ¬ (r.off.toNat + (j.toNat + 1) ≤ r.off.toNat + j.toNat ∧
        r.off.toNat + j.toNat < r.off.toNat + r.len.toNat) := fun ⟨x, _⟩ => by omega
    have c2 : r.off.toNat + j.toNat ≤ r.off.toNat + j.toNat ∧
        r.off.toNat + j.toNat < r.off.toNat + r.len.toNat := ⟨Nat.le_refl _, by omega⟩
    rw [ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true rfl),
      ite_cond_eq_true _ _ (eq_true c2), hv, Nat.add_sub_cancel_left]
  · rw [ite_cond_eq_false _ _ (eq_false e)]
    by_cases c : r.off.toNat + j.toNat ≤ q ∧ q < r.off.toNat + r.len.toNat
    · have c' : r.off.toNat + (j.toNat + 1) ≤ q ∧ q < r.off.toNat + r.len.toNat :=
        ⟨by omega, c.2⟩
      rw [ite_cond_eq_true _ _ (eq_true c), ite_cond_eq_true _ _ (eq_true c')]
    · have c' : ¬ (r.off.toNat + (j.toNat + 1) ≤ q ∧ q < r.off.toNat + r.len.toNat) :=
        fun ⟨x, y⟩ => c ⟨by omega, y⟩
      rw [ite_cond_eq_false _ _ (eq_false c), ite_cond_eq_false _ _ (eq_false c')]

/-- `squeezeF` from output byte `j`, `p = j % 136` bytes into the rate of state
`fIter (j / 136) a`, writes output byte `q ≥ j` as `outByte a q` and keeps the other bytes from
400 on. -/
theorem squeezeF_spec (r : Region) (a : KeccakState) :
    ∀ (n : Nat) (s : Buf) (j p : UInt32) (hp : p < 136), r.len.toNat - j.toNat ≤ n →
    p.toNat = j.toNat % 136 → view s = fIter (j.toNat / 136) a →
    ∀ q, 400 ≤ q → at_ (squeezeF r s j p hp) q =
      if r.off.toNat + j.toNat ≤ q ∧ q < r.off.toNat + r.len.toNat
      then outByte a (q - r.off.toNat) else at_ s q
  | n, s, j, p, hp, hn, hpj, hv, q, hq => by
    unfold squeezeF
    split
    · next h =>
      have hj := UInt32.lt_iff_toNat_lt.mp h
      have hl := r.fits; unfold arena at hl
      have hpn := UInt32.lt_iff_toNat_lt.mp hp
      have vlo := view_lo (wr_lo r s j p h hp)
      have byteq : sb s p hp = outByte a j.toNat := by
        rw [sb_lane, hv, outByte, getD_rateBytes _ _ (by simp at hpn; omega), hpj]
      have ej : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have glue := fun t => squeeze_glue r a s (wr r s j p h hp) t j h _ byteq (wr_at r s j p h hp)
      split
      · next e =>
        have hpe : p.toNat = 135 := by have := congrArg UInt32.toNat e; rw [UInt32.toNat_add] at this; simp at this hpn; omega
        split
        · next h2 =>
          have ih := squeezeF_spec r a n' (permute (wr r s j p h hp)) (j + 1) 0 (by decide)
            (by rw [ej]; omega) (by rw [ej]; simp; omega) (by
              rw [permute_view, vlo, hv, ej]
              have e1 : (j.toNat + 1) / 136 = j.toNat / 136 + 1 := by omega
              rw [e1, fIter_succ])
          refine glue _ (fun q hq => ?_) q hq
          rw [ih q hq, ej, permute_hi _ q hq]
        · next h2 =>
          refine glue _ (fun q hq => ?_) q hq
          have : ¬ (r.off.toNat + (j.toNat + 1) ≤ q ∧ q < r.off.toNat + r.len.toNat) := by
            have hle : r.len.toNat ≤ j.toNat + 1 :=
              Nat.le_of_not_lt fun x => h2 (UInt32.lt_iff_toNat_lt.mpr (by rw [ej]; exact x))
            omega
          rw [ite_cond_eq_false _ _ (eq_false this)]
      · next e =>
        have hpe : p.toNat ≠ 135 := fun x => e (UInt32.toNat_inj.mp (by
          rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega))
        have ih := squeezeF_spec r a n' (wr r s j p h hp) (j + 1) (p + 1) (pos_succ hp e)
          (by rw [ej]; omega)
          (by rw [ej, UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega) (by
            rw [vlo, hv, ej]; congr 1; omega)
        refine glue _ (fun q hq => ?_) q hq
        rw [ih q hq, ej]
    · next h =>
      have hle : r.len.toNat ≤ j.toNat :=
        Nat.le_of_not_lt fun x => h (UInt32.lt_iff_toNat_lt.mpr x)
      have : ¬ (r.off.toNat + j.toNat ≤ q ∧ q < r.off.toNat + r.len.toNat) :=
        fun ⟨x, y⟩ => by omega
      rw [ite_cond_eq_false _ _ (eq_false this)]
termination_by n => n

theorem zeroF_spec (s : Buf) (i : UInt32) :
    Hi s (zeroF s i) ∧ ∀ k (hk : k < 50), ld (zeroF s i) k hk =
      if i ≤ k ∧ k < 25 then 0 else ld s k hk := by
  unfold zeroF
  split
  · next h =>
    have := h
    have h1 : Hi s (st s i 0 (by idx)) := st_hi _ _ _ _
    have ih := zeroF_spec (st s i 0 (by idx)) (i + 1)
    refine ⟨h1.trans ih.1, fun k hk => ?_⟩
    rw [ih.2 k hk, ld_st]
    by_cases e : i = k
    · subst e
      have n1 : ¬ (i + 1 ≤ i ∧ i < 25) := fun ⟨a, _⟩ => by idx
      have y1 : i ≤ i ∧ i < 25 := ⟨UInt32.le_refl i, h⟩
      rw [ite_cond_eq_false _ _ (eq_false n1), ite_cond_eq_true _ _ (eq_true rfl),
        ite_cond_eq_true _ _ (eq_true y1)]
    · rw [ite_cond_eq_false _ _ (eq_false e)]
      have ne : i.toNat ≠ k.toNat := fun x => e (UInt32.toNat_inj.mp x)
      by_cases c : i ≤ k ∧ k < 25
      · have c1 := UInt32.le_iff_toNat_le.mp c.1
        have c2 := UInt32.lt_iff_toNat_lt.mp c.2
        have hi := UInt32.lt_iff_toNat_lt.mp h
        simp only [UInt32.reduceToNat] at c2 hi
        have c' : i + 1 ≤ k ∧ k < 25 := ⟨UInt32.le_iff_toNat_le.mpr (by
          rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega), c.2⟩
        rw [ite_cond_eq_true _ _ (eq_true c), ite_cond_eq_true _ _ (eq_true c')]
      · have hi := UInt32.lt_iff_toNat_lt.mp h
        simp only [UInt32.reduceToNat] at hi
        have c' : ¬ (i + 1 ≤ k ∧ k < 25) := fun ⟨a, b⟩ => c ⟨UInt32.le_iff_toNat_le.mpr (by
          have a' := UInt32.le_iff_toNat_le.mp a
          rw [UInt32.toNat_add] at a'; simp only [UInt32.reduceToNat] at a'; omega), b⟩
        rw [ite_cond_eq_false _ _ (eq_false c), ite_cond_eq_false _ _ (eq_false c')]
  · next h =>
    refine ⟨Hi.refl _, fun k hk => ?_⟩
    have n : ¬ (i ≤ k ∧ k < 25) := fun ⟨a, b⟩ => h (by idx)
    rw [ite_cond_eq_false _ _ (eq_false n)]
termination_by 25 - i.toNat
decreasing_by idx

theorem view_zeroF (s : Buf) : view (zeroF s 0) = Vector.replicate 25 0 := by
  apply vec_ext; intro n hn
  rw [lane_view' _ _ hn, (zeroF_spec s 0).2]
  have c : (0 : UInt32) ≤ UInt32.ofNat n ∧ UInt32.ofNat n < 25 :=
    ⟨UInt32.zero_le, by rw [UInt32.lt_iff_toNat_lt]; simp; omega⟩
  rw [ite_cond_eq_true _ _ (eq_true c)]
  unfold lane Array.getD
  split
  · next h =>
    exact (Vector.getElem_replicate (a := (0 : UInt64)) hn).symm
  · rfl

/-- The state the sponge squeezes from. -/
def absorbed (dom : UInt8) (msg : List UInt8) : KeccakState :=
  absorb dom (msg.length / rate) (Vector.replicate 25 0) msg

/-- The arena sponge: every byte from 400 on is the spec output byte inside `dst` and unchanged
outside it. -/
theorem sponge_at (dom : UInt8) (src dst : Region) (s : Buf) (q : Nat) (hq : 400 ≤ q) :
    at_ (sponge dom src dst s) q =
      if dst.off.toNat ≤ q ∧ q < dst.off.toNat + dst.len.toNat
      then outByte (absorbed dom (msgL s src)) (q - dst.off.toNat) else at_ s q := by
  have Z := zeroF_spec s 0
  have A := absorbF_spec src dom (src.len.toNat / 136) (zeroF s 0) 0 (by simp; omega) (by simp)
  simp only [UInt32.toNat_zero, Nat.sub_zero, List.drop_zero, view_zeroF, msgL_hi Z.1] at A
  have S := squeezeF_spec dst (absorbed dom (msgL s src)) dst.len.toNat
    (absorbF src dom (zeroF s 0) 0) 0 0 (by decide) (by simp) (by simp) (by
      rw [A.1, absorbed, len_msgL]; rfl) q hq
  simp only [UInt32.toNat_zero, Nat.add_zero] at S
  simp only [sponge]
  rw [S, A.2 q hq, Z.1 q hq]

/-- The bytes of region `r` after the sponge are the first `r.len` spec output bytes. -/
theorem sponge_out (dom : UInt8) (src dst : Region) (s : Buf) :
    msgL (sponge dom src dst s) dst =
      (List.range dst.len.toNat).map (outByte (absorbed dom (msgL s src))) := by
  rw [msgL]
  apply List.map_congr_left
  intro q hq
  have hq' : q < dst.len.toNat := List.mem_range.mp hq
  have := dst.low
  rw [sponge_at _ _ _ _ _ (by omega)]
  have c : dst.off.toNat ≤ dst.off.toNat + q ∧ dst.off.toNat + q < dst.off.toNat + dst.len.toNat :=
    ⟨Nat.le_add_right _ _, by omega⟩
  rw [ite_cond_eq_true _ _ (eq_true c), Nat.add_sub_cancel_left]

/-- SHAKE256 on the arena equals the spec. -/
theorem sponge_shake256 (src dst : Region) (s : Buf) :
    msgL (sponge shakePadFirst src dst s) dst = shake256 (msgL s src) dst.len.toNat := by
  rw [sponge_out, shake256, take_squeeze]; rfl

theorem digest_take (a : KeccakState) :
    digestBytes #v[lane a 0, lane a 1, lane a 2, lane a 3] = (rateBytes a).take 32 := by
  have e : rateBytes a = wordBytes (lane a 0) ++ wordBytes (lane a 1) ++ wordBytes (lane a 2) ++
      wordBytes (lane a 3) ++ (List.range 13).flatMap (fun i => wordBytes (lane a (i + 4))) := rfl
  rw [e]
  have hl : (wordBytes (lane a 0) ++ wordBytes (lane a 1) ++ wordBytes (lane a 2) ++
      wordBytes (lane a 3)).length = 32 := by
    simp only [List.length_append, wordBytes_length]
  rw [List.take_left' hl]; rfl

/-- Keccak-256 on the arena equals the spec digest, for a 32-byte output region. -/
theorem sponge_keccak256 (src dst : Region) (s : Buf) (h : dst.len.toNat = 32) :
    msgL (sponge padFirst src dst s) dst = digestBytes (keccak256 (msgL s src)) := by
  rw [sponge_out, h, ← take_squeeze, keccak256, digest_take]; rfl

end Spec.Fast
