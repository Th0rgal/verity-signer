/-
  Spec.Correct.Wots: a WOTS+C signature verifies to the public key of its one-time key.
-/

import Spec.Correct.Lists

namespace LeanKey.Spec.Correct

open LeanKey LeanKey.Spec

/-- Walking a chain from `0` to `d`, then from `d` to the end, walks it from `0` to the end. -/
theorem chain_chain (P : Bytes) (layer tree leaf i : Nat) (x : Bytes) (d : Nat) (hd : d ≤ W - 1) :
    chain P layer tree leaf i (chain P layer tree leaf i x 0 d) d (W - 1) =
      chain P layer tree leaf i x 0 (W - 1) := by
  unfold chain
  have hr : List.range' 0 d ++ List.range' d (W - 1 - d) = List.range' 0 (W - 1) := by
    have := @List.range'_append 0 d (W - 1 - d) 1
    rw [Nat.zero_add, Nat.one_mul, Nat.add_sub_cancel' hd] at this
    exact this
  rw [← List.foldl_append, Nat.sub_zero, Nat.sub_zero, hr]

theorem wotsCounter_some {P : Bytes} {layer tree leaf : Nat} {M : Bytes} :
    ∀ (attempts c : Nat) {c' : Nat} {x : List Nat},
      wotsCounter P layer tree leaf M attempts c = some (c', x) →
      x = digits P layer tree leaf M (be 4 c') ∧ x.sum = T
  | 0, _, _, _, h => by simp [wotsCounter] at h
  | attempts + 1, c, c', x, h => by
      unfold wotsCounter at h
      by_cases hs : (digits P layer tree leaf M (be 4 c)).sum = T
      · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs⟩
      · simp only [hs, ↓reduceIte] at h
        exact wotsCounter_some attempts (c + 1) h

theorem digits_lt (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) (i : Nat) :
    (digits P layer tree leaf M counter).getD i 0 ≤ W - 1 := by
  unfold digits
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < V
  · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    have := Nat.mod_lt (toNat (keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter)) /
      2 ^ (256 - 4 * (i + 1))) (show 0 < 16 by decide)
    show _ ≤ 15
    omega
  · have : (List.range V)[i]? = none := by simp; omega
    simp [this]

/-- WOTS+C correctness: the verifier recovers the public key from the signature. -/
theorem wots_correct {P S : Bytes} {layer tree leaf : Nat} {M s : Bytes}
    (h : wotsSign P S layer tree leaf M = some s) :
    wotsPkFromSig P layer tree leaf M (s.take (4 + V * N)) = some (wotsPk P S layer tree leaf) := by
  rw [List.take_of_length_le (by rw [wotsSign_length h]; exact Nat.le_refl _)]
  unfold wotsSign at h
  cases hc : wotsCounter P layer tree leaf M ATTEMPTS 0 with
  | none => simp [hc] at h
  | some p =>
    rcases p with ⟨c, x⟩
    simp only [hc, Option.some.injEq] at h
    subst h
    obtain ⟨hx, hT⟩ := wotsCounter_some _ _ hc
    have hs := secrets_uniform P S V (adrs layer tree WOTS_PRF leaf)
    have hu : Uniform N ((wotsSecrets P S layer tree leaf).zipIdx.map fun (start, i) =>
        chain P layer tree leaf i start 0 (x.getD i 0)) :=
      uniform_map_on _ _ fun p hp =>
        chain_length P layer tree leaf p.2 p.1 0 (x.getD p.2 0) (hs.1 p.1 (mem_zipIdx_fst hp))
    unfold wotsPkFromSig wotsPk
    dsimp only
    rw [take_left_be, ← hx, List.drop_left' (be_length 4 c), chunks_flatten (by decide) hu,
      map_zipIdx_map]
    simp only [hT, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq]
    refine congrArg (fun l => th P (adrs layer tree WOTS_PK leaf) (List.flatten l))
      (List.map_congr_left fun p _ => ?_)
    have hd := digits_lt P layer tree leaf M (be 4 c) p.2
    rw [← hx] at hd
    exact chain_chain P layer tree leaf p.2 p.1 _ hd

end LeanKey.Spec.Correct
