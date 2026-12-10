/-
  Spec.Fast.Permute: the buffer permutation `LeanKey.Fast.permute` computes
  `LeanKey.Keccak.keccakF1600` of the 25 state lanes it holds (`permute_view`).
-/
import Spec.Fast.Linear
import Spec.Fast.Loops

namespace Spec.Fast
open LeanKey.Fast LeanKey.Keccak

theorem ofNat_lt50 (n : Nat) (h : n < 25) : UInt32.ofNat n < 50 := by
  rw [UInt32.lt_iff_toNat_lt]; simp; omega

/-- The spec state that lanes 0 to 24 of a buffer hold. -/
def view (s : Buf) : KeccakState :=
  Vector.ofFn fun i => ld s (UInt32.ofNat i.val) (ofNat_lt50 i.val i.isLt)

theorem lane_view (s : Buf) (j : UInt32) (hj : j < 50) (h25 : j < 25) :
    lane (view s) j.toNat = ld s j hj := by
  rw [lane, view, getD_ofFn _ _ (by idx)]; simp

theorem lane_view' (s : Buf) (n : Nat) (h : n < 25) :
    lane (view s) n = ld s (UInt32.ofNat n) (ofNat_lt50 n h) := by
  rw [lane, view, getD_ofFn _ _ h]

theorem rho_lt : ∀ k : Fin 25, keccakRho.getD k 0 < 64 := by decide
theorem tabs : ∀ k : Fin 25, (piDst (UInt32.ofNat k)).toNat = keccakPi k ∧
    rhoF (UInt32.ofNat k) = (keccakRho.getD k 0).toUInt64 := by decide

theorem rot_eq (x : UInt64) (n : Nat) (h : n < 64) : rotF x n.toUInt64 = rot x n := by
  unfold rotF rot
  by_cases hn : n = 0
  · subst hn; rfl
  · have : n.toUInt64 ≠ 0 := by
      intro e; apply hn; have := congrArg UInt64.toNat e; simp at this; omega
    simp only [this, hn, ite_false]
    congr
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_sub]; omega

theorem col_view (s : Buf) (x : UInt32) (h : x < 5) :
    col s x h = lane (view s) x.toNat ^^^ lane (view s) (x.toNat + 5) ^^^
      lane (view s) (x.toNat + 10) ^^^ lane (view s) (x.toNat + 15) ^^^ lane (view s) (x.toNat + 20) := by
  have := h
  simp only [col]
  rw [← lane_view s x (by idx) (by idx), ← lane_view s (x + 5) (by idx) (by idx),
    ← lane_view s (x + 10) (by idx) (by idx), ← lane_view s (x + 15) (by idx) (by idx),
    ← lane_view s (x + 20) (by idx) (by idx)]
  have e : ∀ c : UInt32, c ≤ 20 → (x + c).toNat = x.toNat + c.toNat := by intro c hc; idx
  rw [e 5 (by decide), e 10 (by decide), e 15 (by decide), e 20 (by decide)]; rfl

theorem theta_view (s : Buf) (k : UInt32) (hk : k < 25) :
    rotF (theta s k hk) (rhoF k) = tr (view s) k.toNat := by
  have hk' := hk
  obtain ⟨n, rfl⟩ : ∃ n : Fin 25, k = UInt32.ofNat n := ⟨⟨k.toNat, by idx⟩, by simp⟩
  rw [(tabs n).2, rot_eq _ _ (rho_lt n)]
  simp only [theta, tr]
  rw [col_view, col_view, ← lane_view s _ (by idx) hk']
  have e4 : ((UInt32.ofNat n + 4) % 5).toNat = ((UInt32.ofNat n).toNat + 4) % 5 := by idx
  have e1 : ((UInt32.ofNat n + 1) % 5).toNat = ((UInt32.ofNat n).toNat + 1) % 5 := by idx
  have en : (UInt32.ofNat n).toNat = n.val := by simp; omega
  rw [e4, e1, ← rot_eq _ 1 (by decide)]
  simp only [en]; rfl

theorem vec_ext (a b : KeccakState) (h : ∀ n, n < 25 → lane a n = lane b n) : a = b := by
  apply Vector.ext; intro n hn
  rw [← lane_eq a n hn, ← lane_eq b n hn]; exact h n hn

/-- A lane of `linear` at any destination: the source is `keccakPi`'s inverse. -/
theorem piSurj : ∀ j : Fin 25, ∃ k : Fin 25, keccakPi k = j := by decide

/-- One buffer round (without iota) refines `linear` then chi. -/
theorem chi_trp_view (s : Buf) :
    view (chiF (trp s 0) 0) = (Vector.ofFn fun (i : Fin 25) =>
      lane (linear (view s)) i.val ^^^ (~~~ lane (linear (view s)) (i.val - i.val % 5 + (i.val + 1) % 5) &&&
        lane (linear (view s)) (i.val - i.val % 5 + (i.val + 2) % 5))) := by
  apply vec_ext; intro n hn
  rw [lane_view' _ _ hn, lane, getD_ofFn _ _ hn]
  have hk : UInt32.ofNat n < 25 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
  rw [(chiF_spec _ 0).2 _ hk UInt32.zero_le]
  -- each scratch lane 25 + piDst k of trp holds tr (view s) k = lane (linear (view s)) (keccakPi k)
  have scratch : ∀ (d : Nat) (hd : d < 25) (h50 : 25 + UInt32.ofNat d < 50),
      ld (trp s 0) (25 + UInt32.ofNat d) h50 = lane (linear (view s)) d := by
    intro d hd h50
    obtain ⟨k, hkd⟩ := piSurj ⟨d, hd⟩
    have hkk : UInt32.ofNat k.val < 25 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have ed : piDst (UInt32.ofNat k.val) = UInt32.ofNat d := by
      apply UInt32.toNat_inj.mp; rw [(tabs k).1]; simp at hkd ⊢; omega
    have := (trp_spec s 0).2 _ hkk UInt32.zero_le
    simp only [ed] at this
    rw [this, theta_view]
    have e1 : (UInt32.ofNat k.val).toNat = k.val := by simp; omega
    have e2 : d = keccakPi k.val := hkd.symm
    rw [e1, e2, linear_pi _ _ k.isLt]
  have en : (UInt32.ofNat n).toNat = n := by simp; omega
  have i1 : 5 * (UInt32.ofNat n / 5) + (UInt32.ofNat n + 1) % 5 =
      UInt32.ofNat (n - n % 5 + (n + 1) % 5) := by
    apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, UInt32.toNat_mod, UInt32.reduceToNat, en]; omega
  have i2 : 5 * (UInt32.ofNat n / 5) + (UInt32.ofNat n + 2) % 5 =
      UInt32.ofNat (n - n % 5 + (n + 2) % 5) := by
    apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, UInt32.toNat_mod, UInt32.reduceToNat, en]; omega
  simp only [UInt32.add_assoc, i1, i2]
  rw [scratch n hn, scratch _ (by omega), scratch _ (by omega)]

theorem rcs : ∀ r : Fin 24, rcF (UInt32.ofNat r) = keccakRC.getD r 0 := by decide

theorem setIfInBounds_lane (a : KeccakState) (v : UInt64) (n : Nat) (hn : n < 25) :
    lane (a.setIfInBounds 0 v) n = if n = 0 then v else lane a n := by
  rw [lane_eq _ _ hn, Vector.getElem_setIfInBounds, ← lane_eq _ _ hn]
  by_cases h : n = 0
  · subst h; rfl
  · have : (0 : Nat) ≠ n := fun e => h e.symm
    simp only [this, h, ite_false]

/-- One buffer round refines `round` with constant `rcF r`. -/
theorem round_view (s : Buf) (r : UInt32) :
    view (let s := chiF (trp s 0) 0; st s 0 (ld s 0 (by decide) ^^^ rcF r) (by decide)) =
      round (view s) (rcF r) := by
  apply vec_ext; intro n hn
  rw [lane_view' _ _ hn, ld_st, round]
  rw [setIfInBounds_lane _ _ _ hn]
  have hb := chi_trp_view s
  by_cases h0 : n = 0
  · subst h0
    rw [← hb]
    split
    · split
      · exact congrArg (· ^^^ rcF r) (lane_view' _ 0 (by decide)).symm
      · next h => exact absurd rfl h
    · next h => exact absurd rfl h
  · have ne : (0 : UInt32) ≠ UInt32.ofNat n := by
      intro e; apply h0; have := congrArg UInt32.toNat e; simp at this; omega
    simp only [ne, h0, ite_false]
    rw [← lane_view' _ n hn, hb]

theorem keccakRC_len : keccakRC.length = 24 := rfl

/-- The buffer rounds from `24 - m` refine the spec's fold over the last `m` round constants. -/
theorem roundsF_view : ∀ (m : Nat) (s : Buf), m ≤ 24 →
    view (roundsF s (UInt32.ofNat (24 - m))) = (keccakRC.drop (24 - m)).foldl round (view s)
  | 0, s, _ => by
    unfold roundsF
    have : ¬ (UInt32.ofNat 24 < 24) := by decide
    simp only [Nat.sub_zero, this, ite_false]; rfl
  | m + 1, s, hm => by
    unfold roundsF
    have h : 24 - (m + 1) < 24 := by omega
    have hlt : UInt32.ofNat (24 - (m + 1)) < 24 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    simp only [hlt, ite_true]
    have e1 : UInt32.ofNat (24 - (m + 1)) + 1 = UInt32.ofNat (24 - m) := by
      apply UInt32.toNat_inj.mp; simp; omega
    rw [e1, roundsF_view m _ (by omega), round_view, rcs ⟨24 - (m + 1), h⟩]
    rw [List.drop_eq_getElem_cons (i := 24 - (m + 1)) (by rw [keccakRC_len]; exact h), List.foldl_cons]
    have e2 : 24 - (m + 1) + 1 = 24 - m := by omega
    simp only [e2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [keccakRC_len]; exact h), Option.getD_some]

/-- The buffer permutation computes Keccak-f[1600] of the lanes it holds. -/
theorem permute_view (s : Buf) : view (permute s) = keccakF1600 (view s) := by
  exact roundsF_view 24 s (by decide)

end Spec.Fast
