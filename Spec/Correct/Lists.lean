/-
  Spec.Correct.Lists: list facts for the correctness proof: chunks of a flattened uniform list,
  indexed maps, and the sibling index of a Merkle path.
-/

import Spec.Signer

namespace LeanKey.Spec.Correct

open LeanKey LeanKey.Spec

/-! ### Chunks -/

theorem chunks_append {a rest : Bytes} {size : Nat} (hs : size ≠ 0) (ha : a.length = size) :
    chunks (a ++ rest) size = a :: chunks rest size := by
  have hlen : ((a ++ rest).length + size - 1) / size = (rest.length + size - 1) / size + 1 := by
    rw [List.length_append, ha, show size + rest.length + size - 1 = (rest.length + size - 1) + size
      by omega]
    exact Nat.add_div_right _ (by omega)
  simp only [chunks, hs, ↓reduceIte, hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congr (congrArg List.cons (by simp [ha])) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' ha]

theorem chunks_flatten {size : Nat} (hs : size ≠ 0) :
    ∀ {l : List Bytes}, Uniform size l → chunks l.flatten size = l
  | [], _ => by
      simp only [chunks, hs, ↓reduceIte, List.flatten_nil, List.length_nil, Nat.zero_add]
      rw [Nat.div_eq_of_lt (by omega)]
      rfl
  | a :: l, h => by
      rw [List.flatten_cons, chunks_append hs (h a (by simp)),
        chunks_flatten hs (fun y hy => h y (by simp [hy]))]

/-! ### Indexed maps -/

theorem map_zipIdx_map {α β γ : Type} (G : α × Nat → β) (H : β × Nat → γ) :
    ∀ (L : List α) (k : Nat),
      (((L.zipIdx k).map G).zipIdx k).map H = (L.zipIdx k).map fun p => H (G p, p.2)
  | [], _ => rfl
  | a :: L, k => by
      simp only [List.zipIdx_cons, List.map_cons]
      rw [map_zipIdx_map G H L (k + 1)]

theorem getD_map_zipIdx {α β : Type} (G : α × Nat → β) (d : β) (e : α) :
    ∀ (L : List α) (k s : Nat), s < L.length →
      ((L.zipIdx k).map G).getD s d = G (L.getD s e, k + s)
  | [], _, _, h => by simp at h
  | a :: _, k, 0, _ => by simp
  | a :: L, k, s + 1, h => by
      simp only [List.zipIdx_cons, List.map_cons, List.getD_cons_succ]
      rw [getD_map_zipIdx G d e L (k + 1) s (by simp at h; omega), Nat.add_assoc,
        Nat.add_comm 1 s]

theorem getD_map_range {β : Type} (f : Nat → β) (d : β) {n s : Nat} (hs : s < n) :
    ((List.range n).map f).getD s d = f s := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hs]

theorem zip_zipIdx_map {α β γ : Type} (G : α × Nat → β) (F : (α × β) × Nat → γ) :
    ∀ (L : List α) (k : Nat),
      ((L.zip ((L.zipIdx k).map G)).zipIdx k).map F = (L.zipIdx k).map fun p => F ((p.1, G p), p.2)
  | [], _ => rfl
  | a :: L, k => by
      simp only [List.zipIdx_cons, List.map_cons, List.zip_cons_cons]
      rw [zip_zipIdx_map G F L (k + 1)]

theorem flatten_append_map {α : Type} (f : α → Bytes) (L : List α) (a : α) :
    (L.map f).flatten ++ f a = ((L ++ [a]).map f).flatten := by
  simp

/-! ### The sibling index -/

theorem xor_one (p : Nat) : p.xor 1 = 2 * (p / 2) + (if p % 2 = 0 then 1 else 0) := by
  have hd : p.xor 1 / 2 = p / 2 := by
    rw [Nat.xor_eq, Nat.xor_div_two]
    simp
  have hm := Nat.div_add_mod (p.xor 1) 2
  rw [hd] at hm
  rw [← hm]
  congr 1
  simp only [Nat.xor_eq]
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rw [h]
    have : (p ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq_one]; simp [h]
    simpa using this
  · have h' : ¬ (p % 2 = 0) := by omega
    have : ¬ ((p ^^^ 1) % 2 = 1) := by rw [Nat.xor_mod_two_eq_one]; simp [h]
    have := Nat.mod_two_eq_zero_or_one (p ^^^ 1)
    simp only [h', ↓reduceIte]
    omega

end LeanKey.Spec.Correct
