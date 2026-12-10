/-
  Spec.Fast.Loops: what the two inner loops of the buffer permutation compute, lane by lane.
  `trp` writes theta-rho-pi into the scratch lanes and keeps the state lanes; `chiF` writes chi of
  the scratch lanes back into the state lanes.
-/
import LeanKey.Fast.Permute

namespace Spec.Fast
open LeanKey.Fast

theorem piDst_inj : ∀ a b : Fin 25, piDst (UInt32.ofNat a) = piDst (UInt32.ofNat b) → a = b := by decide

theorem u32_of_fin (i : UInt32) (h : i < 25) : ∃ k : Fin 25, i = UInt32.ofNat k := by
  have hi := UInt32.lt_iff_toNat_lt.mp h
  exact ⟨⟨i.toNat, by simpa using hi⟩, by simp⟩

theorem piDst_inj' (a b : UInt32) (ha : a < 25) (hb : b < 25) (e : piDst a = piDst b) : a = b := by
  obtain ⟨ka, rfl⟩ := u32_of_fin a ha
  obtain ⟨kb, rfl⟩ := u32_of_fin b hb
  rw [piDst_inj ka kb e]

theorem piDst_lt25 : ∀ i : UInt32, i < 25 → piDst i < 25 :=
  all25 (P := fun i => piDst i < 25) (by decide)

theorem theta_congr (s s' : Buf) (i : UInt32) (h : i < 25)
    (hs : ∀ j (hj : j < 50), j < 25 → ld s' j hj = ld s j hj) : theta s' i h = theta s i h := by
  simp (disch := idx) only [theta, col, hs]

/-- A lane `trp` from `i` does not write. -/
def Untouched (i j : UInt32) : Prop := ∀ k, k < 25 → i ≤ k → j ≠ 25 + piDst k

theorem untouched_low (i j : UInt32) (hj : j < 25) : Untouched i j := by
  intro k hk _ e; have := UInt32.lt_iff_toNat_lt.mp (piDst_lt25 k hk); subst e; idx

/-- `trp` from `i` keeps the lanes it does not write and fills scratch lane `25 + piDst k` for
`i ≤ k < 25`. -/
theorem trp_spec (s : Buf) (i : UInt32) :
    (∀ j (hj : j < 50), Untouched i j → ld (trp s i) j hj = ld s j hj) ∧
    (∀ k (hk : k < 25), i ≤ k →
      ld (trp s i) (25 + piDst k) (piDst_lt k hk) = rotF (theta s k hk) (rhoF k)) := by
  unfold trp
  split
  · next h =>
    have ih := trp_spec (st s (25 + piDst i) (rotF (theta s i h) (rhoF i)) (piDst_lt i h)) (i + 1)
    have up : ∀ j, Untouched i j → Untouched (i + 1) j := by
      intro j u k hk hik; have := h; exact u k hk (by idx)
    have keep : ∀ j (hj : j < 50), Untouched i j →
        ld (st s (25 + piDst i) (rotF (theta s i h) (rhoF i)) (piDst_lt i h)) j hj = ld s j hj := by
      intro j hj u
      rw [ld_st]; split
      · next e => exact absurd e.symm (u i h (UInt32.le_refl i))
      · rfl
    refine ⟨fun j hj u => (ih.1 j hj (up j u)).trans (keep j hj u), ?_⟩
    intro k hk hik
    have keepT := fun j hj (hj25 : j < 25) => keep j hj (untouched_low i j hj25)
    by_cases e : k = i
    · subst e
      have u : Untouched (k + 1) (25 + piDst k) := by
        intro k' hk' hle e'
        have e'' : piDst k = piDst k' := by
          have := congrArg (fun x => x - 25) e'; simpa using this
        have := piDst_inj' k k' hk hk' e''
        subst this; idx
      rw [ih.1 _ _ u, ld_st]; split
      · rfl
      · next hne => exact absurd rfl hne
    · have hik' : i + 1 ≤ k := by
        have : i ≠ k := fun x => e x.symm
        have : i.toNat ≠ k.toNat := fun x => this (UInt32.toNat_inj.mp x)
        idx
      rw [ih.2 k hk hik', theta_congr _ _ _ _ keepT]
  · next h =>
    refine ⟨fun _ _ _ => rfl, fun k hk hik => ?_⟩
    exfalso; idx
termination_by 25 - i.toNat
decreasing_by idx

theorem nb1_lt25 : ∀ i : UInt32, i < 25 → 5 * (i / 5) + (i + 1) % 5 < 25 :=
  all25 (P := fun i => 5 * (i / 5) + (i + 1) % 5 < 25) (by decide)
theorem nb2_lt25 : ∀ i : UInt32, i < 25 → 5 * (i / 5) + (i + 2) % 5 < 25 :=
  all25 (P := fun i => 5 * (i / 5) + (i + 2) % 5 < 25) (by decide)

/-- `chiF` from `i` keeps the scratch lanes and lanes below `i`, and sets lane `k ≥ i` to chi of the
scratch lanes. -/
theorem chiF_spec (s : Buf) (i : UInt32) :
    (∀ j (hj : j < 50), (25 ≤ j ∨ j < i) → ld (chiF s i) j hj = ld s j hj) ∧
    (∀ k (hk : k < 25), i ≤ k → ld (chiF s i) k (by idx) =
      (ld s (25 + k) (by idx) ^^^ (~~~ ld s (25 + 5 * (k / 5) + (k + 1) % 5) (nb1_lt k hk) &&&
        ld s (25 + 5 * (k / 5) + (k + 2) % 5) (nb2_lt k hk)))) := by
  unfold chiF
  split
  · next h =>
    have h25 : i < 25 := h
    have ih := chiF_spec (st s i (ld s (25 + i) (by idx) ^^^
      (~~~ ld s (25 + 5 * (i / 5) + (i + 1) % 5) (nb1_lt i h) &&&
        ld s (25 + 5 * (i / 5) + (i + 2) % 5) (nb2_lt i h))) (by idx)) (i + 1)
    have keep : ∀ j (hj : j < 50), (25 ≤ j ∨ j < i) → ld (st s i (ld s (25 + i) (by idx) ^^^
      (~~~ ld s (25 + 5 * (i / 5) + (i + 1) % 5) (nb1_lt i h) &&&
        ld s (25 + 5 * (i / 5) + (i + 2) % 5) (nb2_lt i h))) (by idx)) j hj = ld s j hj := by
      intro j hj c
      rw [ld_st]; split
      · next e => exfalso; subst e; rcases c with c | c <;> idx
      · rfl
    refine ⟨fun j hj c => (ih.1 j hj ?_).trans (keep j hj c), ?_⟩
    · rcases c with c | c
      · exact Or.inl c
      · exact Or.inr (by have := h25; idx)
    intro k hk hik
    by_cases e : k = i
    · subst e
      have hn1 := UInt32.lt_iff_toNat_lt.mp (nb1_lt25 k hk)
      have hn2 := UInt32.lt_iff_toNat_lt.mp (nb2_lt25 k hk)
      rw [ih.1 _ _ (Or.inr (by idx)), ld_st]
      split
      · rfl
      · next hne => exact absurd rfl hne
    · have hik' : i + 1 ≤ k := by
        have : i ≠ k := fun x => e x.symm
        have : i.toNat ≠ k.toNat := fun x => this (UInt32.toNat_inj.mp x)
        idx
      have hn1 := UInt32.lt_iff_toNat_lt.mp (nb1_lt25 k hk)
      have hn2 := UInt32.lt_iff_toNat_lt.mp (nb2_lt25 k hk)
      rw [ih.2 k hk hik', keep _ _ (Or.inl (by idx)), keep _ _ (Or.inl (by idx)),
        keep _ _ (Or.inl (by idx))]
  · next h =>
    refine ⟨fun _ _ _ => rfl, fun k hk hik => ?_⟩
    exfalso; idx
termination_by 25 - i.toNat
decreasing_by idx

end Spec.Fast
