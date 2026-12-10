/-
  Spec.Correct.Merkle: climbing from a leaf along its authentication path reaches the node above
  it, and at the full height the root.
-/

import Spec.Correct.Lists

namespace LeanKey.Spec.Correct

open LeanKey LeanKey.Spec

variable (node : Nat → Nat → Bytes → Bytes)

/-- Level `z` of a tree is the last level of the tree of height `z`. -/
theorem merkle_getD (leaves : List Bytes) :
    ∀ (h z : Nat), z ≤ h → (merkle node h leaves).getD z [] = (merkle node z leaves).getLastD []
  | 0, z, hz => by
      have : z = 0 := by omega
      subst this
      simp [merkle]
  | h + 1, z, hz => by
      by_cases hle : z ≤ h
      · simp only [merkle]
        rw [getD_append_left _ _ z [] (by rw [merkle_levels]; omega)]
        exact merkle_getD leaves h z hle
      · have : z = h + 1 := by omega
        subst this
        simp only [merkle, getLastD_append_singleton]
        rw [getD_append_last _ _ _ (h + 1) (by rw [merkle_levels])]

/-- Level `z + 1` hashes the pairs of level `z`. -/
theorem merkle_succ (leaves : List Bytes) (h z : Nat) (hz : z + 1 ≤ h) (i : Nat)
    (hi : i < ((merkle node h leaves).getD z []).length / 2) :
    ((merkle node h leaves).getD (z + 1) []).getD i [] =
      node (z + 1) i (((merkle node h leaves).getD z []).getD (2 * i) [] ++
        ((merkle node h leaves).getD z []).getD (2 * i + 1) []) := by
  rw [merkle_getD node leaves h (z + 1) hz, merkle_getD node leaves h z (by omega)] at *
  simp only [merkle, getLastD_append_singleton]
  exact getD_map_range _ _ hi

/-- The climbing fold over an indexed map of a range is a fold over the range. -/
theorem zipIdx_map_range {β : Type} (f : Nat → β) :
    ∀ n : Nat, ((List.range n).map f).zipIdx = (List.range n).map fun z => (f z, z)
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.zipIdx_append, zipIdx_map_range f n,
        List.map_append]
      simp

/-- The path of leaf `j` in `levels`. -/
def path (levels : List (List Bytes)) (j k : Nat) : List Bytes :=
  (List.range k).map fun z => (levels.getD z []).getD ((j / 2 ^ z).xor 1) []

theorem pow_div_lt {j h k : Nat} (hj : j < 2 ^ h) (hk : k ≤ h) : j / 2 ^ k < 2 ^ h / 2 ^ k := by
  have hpow : 2 ^ h = 2 ^ k * 2 ^ (h - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [hpow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
    Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← hpow]
  exact hj

/-- Climbing `k` steps from leaf `j` reaches its ancestor at height `k`. -/
theorem climb_prefix (hnode : ∀ z i x, (node z i x).length = N) (h : Nat) (leaves : List Bytes)
    (hl : Uniform N leaves) (hlen : leaves.length = 2 ^ h) (j : Nat) (hj : j < 2 ^ h) :
    ∀ k, k ≤ h → climb node (leaves.getD j []) j (path (merkle node h leaves) j k) =
      ((merkle node h leaves).getD k []).getD (j / 2 ^ k) []
  | 0, _ => by
      simp only [climb, path, List.range_zero, List.map_nil, List.zipIdx_nil, List.foldl_nil,
        Nat.pow_zero, Nat.div_one]
      rw [merkle_getD node leaves h 0 (by omega)]
      simp [merkle]
  | k + 1, hk => by
      have ih := climb_prefix hnode h leaves hl hlen j hj k (by omega)
      simp only [climb, path, zipIdx_map_range] at ih ⊢
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      have hlenk := (merkle_level node hnode h leaves hl k (by omega)).1
      have hidx : j / 2 ^ (k + 1) = j / 2 ^ k / 2 := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hi : j / 2 ^ (k + 1) < ((merkle node h leaves).getD k []).length / 2 := by
        rw [hlenk, hlen, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        exact pow_div_lt hj hk
      rw [merkle_succ node leaves h k hk _ hi, hidx, xor_one]
      have hp := Nat.div_add_mod (j / 2 ^ k) 2
      by_cases h0 : j / 2 ^ k % 2 = 0
      · simp only [h0, ↓reduceIte]
        rw [h0, Nat.add_zero] at hp
        rw [hp]
      · have h1 : j / 2 ^ k % 2 = 1 := by omega
        simp only [h0, ↓reduceIte, Nat.add_zero]
        rw [h1] at hp
        rw [hp]

/-- Merkle correctness: climbing the full path reaches the root. -/
theorem climb_root (hnode : ∀ z i x, (node z i x).length = N) (h : Nat) (leaves : List Bytes)
    (hl : Uniform N leaves) (hlen : leaves.length = 2 ^ h) (j : Nat) (hj : j < 2 ^ h) :
    climb node (leaves.getD j []) j (path (merkle node h leaves) j h) =
      ((merkle node h leaves).getD h []).getD 0 [] := by
  rw [climb_prefix node hnode h leaves hl hlen j hj h (Nat.le_refl _), Nat.div_eq_of_lt hj]

/-- Each node of a path is `N` bytes. -/
theorem path_uniform (hnode : ∀ z i x, (node z i x).length = N) (h : Nat) (leaves : List Bytes)
    (hl : Uniform N leaves) (hlen : leaves.length = 2 ^ h) (j : Nat) (hj : j < 2 ^ h) :
    Uniform N (path (merkle node h leaves) j h) := by
  refine uniform_map_on _ _ fun z hz => ?_
  have hz' : z < h := List.mem_range.mp hz
  have hL := merkle_level node hnode h leaves hl z (by omega)
  have hsz : ((merkle node h leaves).getD z []).length = 2 ^ (h - z) := by
    rw [hL.1, hlen]
    have hpow : 2 ^ h = 2 ^ z * 2 ^ (h - z) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
  have hidx : (j / 2 ^ z).xor 1 < ((merkle node h leaves).getD z []).length := by
    rw [hsz]
    have hdiv : j / 2 ^ z < 2 ^ (h - z) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : Nat) < 2 by decide)),
        ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hj
    have hone : 1 < 2 ^ (h - z) := by
      have : 2 ^ 1 ≤ 2 ^ (h - z) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.xor_lt_two_pow hdiv hone
  exact getD_length hL.2 hidx

end LeanKey.Spec.Correct
