/-
  Spec.Correct.Layers: each hypertree layer of a signature verifies to the root its signer
  returned, the top layer through the kept tree and the surrogates.
-/

import Spec.Correct.Wots
import Spec.Correct.Merkle

namespace LeanKey.Spec.Correct

open LeanKey LeanKey.Spec

theorem position_leaf_lt (index layer : Nat) :
    (position index layer).2 < 2 ^ LAYERS.getD layer 0 :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- A lower layer verifies to the root of its rebuilt tree. -/
theorem layer_lower {sk : SecretKey} {index layer : Nat} {M sig root : Bytes} (hl : layer < 2)
    (h : signLayer sk index layer M = some (sig, root)) :
    verifyLayer sk.P index layer M sig = some root := by
  have hleaf := position_leaf_lt index layer
  unfold signLayer at h
  unfold verifyLayer
  rcases hp : position index layer with ⟨tree, leaf⟩
  rw [hp] at h hleaf
  dsimp only at h hleaf ⊢
  cases hw : wotsSign sk.P sk.S layer tree leaf M with
  | none => simp [hw] at h
  | some wots =>
    simp only [hw, hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hwl : wots.length = 4 + V * N := wotsSign_length hw
    generalize LAYERS.getD layer 0 = height at hleaf ⊢
    have hu := uniform_map_on (List.range (2 ^ height)) (wotsPk sk.P sk.S layer tree)
      fun j _ => wotsPk_length _ _ _ _ j
    have hlen : ((List.range (2 ^ height)).map (wotsPk sk.P sk.S layer tree)).length = 2 ^ height :=
      by simp
    have hpu := path_uniform (treeNode sk.P layer tree) (fun _ _ _ => th_length _ _ _) height _ hu
      hlen leaf hleaf
    have hwc := wots_correct hw
    rw [List.take_of_length_le (Nat.le_of_eq hwl)] at hwc
    rw [List.take_left' hwl, hwc, List.drop_left' hwl]
    dsimp only
    change some (climb _ _ _ (chunks (path _ leaf height).flatten N)) = _
    rw [chunks_flatten (by decide) hpu]
    have hget : wotsPk sk.P sk.S layer tree leaf =
        ((List.range (2 ^ height)).map (wotsPk sk.P sk.S layer tree)).getD leaf [] :=
      (getD_map_range _ _ hleaf).symm
    rw [hget]
    exact congrArg some
      (climb_root (treeNode sk.P layer tree) (fun _ _ _ => th_length _ _ _) height _ hu hlen leaf hleaf)

/-- Above the kept levels the index is `0`: climbing is the fold of `keygen` over surrogates. -/
theorem climb_surrogates (node : Nat → Nat → Bytes → Bytes) (b leaf : Nat) (hleaf : leaf < 2 ^ b) :
    ∀ (L : List Bytes) (k : Nat) (v : Bytes),
      (L.zipIdx (b + k)).foldl (fun value (sibling, z) =>
        node (z + 1) (leaf / 2 ^ (z + 1))
          (if leaf / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) v =
      (L.zipIdx k).foldl (fun root (surrogate, j) => node (b + j + 1) 0 (root ++ surrogate)) v
  | [], _, _ => rfl
  | s :: L, k, v => by
      simp only [List.zipIdx_cons, List.foldl_cons]
      have h1 : leaf / 2 ^ (b + k + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) (by omega)))
      have h0 : leaf / 2 ^ (b + k) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h0, Nat.zero_mod]
      simp only [↓reduceIte]
      rw [show b + k + 1 = b + (k + 1) by omega]
      exact climb_surrogates node b leaf hleaf L (k + 1) _

/-- The index of a digest is below `2 ^ 28`. -/
theorem digest_index_lt (R P root m : Bytes) : (digest R P root m).1 < 2 ^ 28 := by
  unfold digest
  dsimp only
  have h1 := Nat.mod_lt (toNat ((List.drop 20 (keccak256 (R ++ P ++ root ++ FRAME ++ m))).take 3))
    (show 0 < 2 ^ 23 by decide)
  have h2 := Nat.mod_lt ((keccak256 (R ++ P ++ root ++ FRAME ++ m)).getD 23 0).toNat
    (show 0 < 2 ^ 5 by decide)
  generalize toNat _ % 2 ^ 23 = x at h1 ⊢
  generalize UInt8.toNat _ % 2 ^ 5 = y at h2 ⊢
  have : x * 2 ^ 5 ≤ (2 ^ 23 - 1) * 2 ^ 5 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem position_two_tree {index : Nat} (h : index < 2 ^ 28) : (position index 2).1 = 0 := by
  unfold position
  show index / 2 ^ 10 / 2 ^ 18 = 0
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt h

/-- The root of a key: the kept root, folded with the surrogates. -/
def RootOf (sk : SecretKey) : Prop :=
  sk.root = sk.surrogates.zipIdx.foldl (fun root (surrogate, j) =>
    treeNode sk.P 2 0 (sk.b + j + 1) 0 (root ++ surrogate)) ((sk.kept.getD sk.b []).getD 0 [])

theorem keygen_rootOf (S : Bytes) (b : Nat) : RootOf (keygen S b).2 := rfl

theorem surrogates_uniform {sk : SecretKey} (hw : KeyWellFormed sk) : Uniform N sk.surrogates := by
  rw [hw.surrogates]
  split
  · exact (secrets_uniform _ _ _ _).1
  · intro x hx
    simp at hx

/-- The top layer of a signature reaches the key's root. -/
theorem layer_top {sk : SecretKey} (hw : KeyWellFormed sk) (hr : RootOf sk) {index : Nat}
    {M sig root : Bytes} (hindex : index < 2 ^ 28) (hleaf : (position index 2).2 < 2 ^ sk.b)
    (h : signLayer sk index 2 M = some (sig, root)) :
    verifyLayer sk.P index 2 M sig = some sk.root := by
  have htree := position_two_tree hindex
  unfold signLayer at h
  unfold verifyLayer
  rcases hp : position index 2 with ⟨tree, leaf⟩
  rw [hp] at h hleaf htree
  dsimp only at h hleaf htree ⊢
  subst htree
  cases hwo : wotsSign sk.P sk.S 2 0 leaf M with
  | none => simp [hwo] at h
  | some wots =>
    simp only [hwo, show ¬ (2 < 2) by decide, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hwl : wots.length = 4 + V * N := wotsSign_length hwo
    have hwc := wots_correct hwo
    rw [List.take_of_length_le (Nat.le_of_eq hwl)] at hwc
    have hu := uniform_map_on (List.range (2 ^ sk.b)) (wotsPk sk.P sk.S 2 0)
      fun j _ => wotsPk_length _ _ _ _ j
    have hlen : ((List.range (2 ^ sk.b)).map (wotsPk sk.P sk.S 2 0)).length = 2 ^ sk.b := by simp
    have hpu := path_uniform (treeNode sk.P 2 0) (fun _ _ _ => th_length _ _ _) sk.b _ hu
      hlen leaf hleaf
    have hsu := surrogates_uniform hw
    rw [List.append_assoc, List.take_left' hwl, hwc, List.drop_left' hwl]
    dsimp only
    change some (climb _ _ _ (chunks ((path sk.kept leaf sk.b).flatten ++ _) N)) = _
    unfold RootOf at hr
    rw [hw.kept] at hr ⊢
    rw [← List.flatten_append, chunks_flatten (by decide) (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hpu x hx
      · exact hsu x hx)]
    have hget : wotsPk sk.P sk.S 2 0 leaf =
        ((List.range (2 ^ sk.b)).map (wotsPk sk.P sk.S 2 0)).getD leaf [] :=
      (getD_map_range _ _ hleaf).symm
    have hplen : (path (merkle (treeNode sk.P 2 0) sk.b
        ((List.range (2 ^ sk.b)).map (wotsPk sk.P sk.S 2 0))) leaf sk.b).length = sk.b := by
      simp [path]
    unfold climb
    rw [List.zipIdx_append, List.foldl_append, hplen]
    have hc := climb_root (treeNode sk.P 2 0) (fun _ _ _ => th_length _ _ _) sk.b _ hu hlen leaf
      hleaf
    unfold climb at hc
    rw [hget, hc, hr]
    have hs := climb_surrogates (treeNode sk.P 2 0) sk.b leaf hleaf sk.surrogates 0
    rw [Nat.add_zero] at hs
    rw [Nat.zero_add]
    exact congrArg some (hs _)

end LeanKey.Spec.Correct
