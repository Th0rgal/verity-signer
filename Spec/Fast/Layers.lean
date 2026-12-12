import Spec.Fast.Opening

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes SecretKey position signLayer)

theorem flag_read (s : Buf) : load s 646 = at_ s 646 := load_at _ _ (by decide)

theorem KeyLayout.transfer {s result : Buf} {sk : SecretKey} (layout : KeyLayout s sk)
    (same : ∀ pos, 400 ≤ pos → (pos < 500 ∨ 3900 ≤ pos) → (pos < 4044 ∨ 28648 ≤ pos) →
      at_ result pos = at_ s pos) : KeyLayout result sk := by
  have field (off len : Nat) (low : 400 ≤ off) (high : off + len ≤ 500) :
      bytesAt result off len = bytesAt s off len :=
    bytesAt_congr fun pos left right => same pos (by omega) (by omega) (by omega)
  exact ⟨(field 400 32 (by decide) (by decide)).trans layout.seed,
    (field 432 18 (by decide) (by decide)).trans layout.pub,
    (field 450 32 (by decide) (by decide)).trans layout.prf,
    (field 482 18 (by decide) (by decide)).trans layout.root,
    (bytesAt_congr fun pos left right => same pos (by omega) (by omega) (by omega)).trans layout.nodes,
    layout.kept.transfer fun pos left _ => same pos (by omega) (by omega) (by omega)⟩

def LayerResult (s result : Buf) (sk : SecretKey) (dst : Nat) : Option (Bytes × Bytes) → Prop
  | none => at_ result 646 ≠ 0
  | some (sig, root) => at_ result 646 = 0 ∧ KeyLayout result sk ∧
      bytesAt result 23000 (dst - 23000 + 742) = bytesAt s 23000 (dst - 23000) ++ sig ∧
      bytesAt result 610 18 = root

def rebuild (signed : Buf) (layer tree leaf dst : UInt32) :=
  let built := levelsF (leavesF signed layer tree 4096 32 0) layer tree 4096 32 5 0
  pathF built 4096 32 leaf (dst + 652) 5 0

def lowerOutput (sk : SecretKey) (layer tree leaf : UInt32) (signature : Bytes) :=
  let leaves := (List.range 32).map fun slot => LeanKey.wotsPk sk.P sk.S layer.toNat tree.toNat slot
  let levels := LeanKey.merkle (LeanKey.treeNode sk.P layer.toNat tree.toNat) 5 leaves
  (signature ++ (LeanKey.Spec.Correct.path levels leaf.toNat 5).flatten, (levels.getD 5 []).getD 0 [])

theorem rebuild_spec (s signed : Buf) (sk : SecretKey) (layout : KeyLayout s sk)
    (layer tree leaf dst : UInt32) (valid : leaf < 32) (success : at_ signed 646 = 0)
    (low : 23000 ≤ dst.toNat) (high : dst.toNat + 742 ≤ 28648)
    (same : ∀ pos, 400 ≤ pos → (pos < 700 ∨ 772 ≤ pos) → (pos < 3100 ∨ 3888 ≤ pos) →
      (pos < dst.toNat ∨ dst.toNat + 652 ≤ pos) → at_ signed pos = at_ s pos) :
    LayerResult s (rebuild signed layer tree leaf dst) sk dst.toNat
      (some (lowerOutput sk layer tree leaf (bytesAt signed dst.toNat 652))) := by
    let built := levelsF (leavesF signed layer tree 4096 32 0) layer tree 4096 32 5 0
    let result := pathF built 4096 32 leaf (dst + 652) 5 0
    have keyed : KeyLayout signed sk := layout.transfer fun pos left right apart =>
      same pos left (by omega) (by omega) (by omega)
    obtain ⟨packed, root, frame⟩ := tree_spec signed layer tree 4096 32 5 (by decide) (by decide) (by decide)
    have off : (dst + 652).toNat = dst.toNat + 652 := by rw [UInt32.toNat_add]; simp; omega
    have path := path_spec built (referenceTree signed layer tree 32 5) 4096 32 leaf (dst + 652) 5
      (by decide) valid packed (by decide) (by unfold arena; simp; omega) (.inr (by simp; omega))
    simp only [UInt32.reduceToNat, off] at path frame root
    have stable (pos : Nat) (min : 400 ≤ pos) (msg : pos < 610 ∨ 628 ≤ pos)
        (scratch : pos < 700 ∨ 3888 ≤ pos) (work : pos < 4096 ∨ 5248 ≤ pos)
        (dest : pos < dst.toNat + 652 ∨ dst.toNat + 742 ≤ pos) : at_ result pos = at_ signed pos :=
      (path.frame pos (by omega)).trans (frame pos min msg scratch (by omega))
    have before : bytesAt result 23000 (dst.toNat - 23000) = bytesAt s 23000 (dst.toNat - 23000) := by
      apply bytesAt_congr
      intro pos left right
      exact (stable pos (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (same pos (by omega) (by omega) (by omega) (by omega))
    have signature : bytesAt result dst.toNat 652 = bytesAt signed dst.toNat 652 :=
      bytesAt_congr fun pos left right => stable pos (by omega) (by omega) (by omega) (by omega) (by omega)
    have value : bytesAt result 610 18 = bytesAt built 610 18 := path.out.bytesAt (by decide) (.inl (by omega))
    rw [lowerOutput, LayerResult, show rebuild signed layer tree leaf dst = result by rfl]
    refine ⟨(stable 646 (by decide) (by decide) (by decide) (by decide) (by omega)).trans success,
      keyed.transfer (fun pos left right apart => stable pos left (by omega) (by omega) (by omega) (by omega)), ?_, ?_⟩
    · rw [bytesAt_add, before, show 23000 + (dst.toNat - 23000) = dst.toNat by omega,
        show 742 = 652 + 18 * 5 by rfl, bytesAt_add, signature, path.bytes,
        referenceTree, leaves, keyed.pub, keyed.seed]
      rfl
    · rw [value, root, referenceTree, leaves, keyed.pub, keyed.seed]; rfl

theorem lower_reference (sk : SecretKey) (message : Bytes) (layer tree leaf : UInt32)
    (original : Nat) (lower : layer.toNat < 2)
    (whereAt : position original layer.toNat = (tree.toNat, leaf.toNat)) :
    signLayer sk original layer.toNat message = (LeanKey.wotsSign sk.P sk.S layer.toNat
      tree.toNat leaf.toNat message).map (lowerOutput sk layer tree leaf) := by
  have height : LeanKey.LAYERS.getD layer.toNat 0 = 5 := by
    rcases (show layer.toNat = 0 ∨ layer.toNat = 1 by omega) with first | second
    · rw [first]; rfl
    · rw [second]; rfl
  simp only [signLayer, whereAt, height, ite_eq_left lower]
  cases LeanKey.wotsSign sk.P sk.S layer.toNat tree.toNat leaf.toNat message <;> rfl

theorem lower_spec (s : Buf) (sk : SecretKey) (layout : KeyLayout s sk) (clean : at_ s 646 = 0)
    (layer index dst : UInt32) (original : Nat) (lower : layer.toNat < 2)
    (whereAt : position original layer.toNat = ((index >>> 5).toNat, (index &&& 31).toNat))
    (low : 23000 ≤ dst.toNat) (high : dst.toNat + 742 ≤ 28648) :
    ∀ outcome, signLayer sk original layer.toNat (bytesAt s 610 18) = outcome →
      LayerResult s (lowerF s layer index dst) sk dst.toNat outcome := by
  intro outcome eqn
  rw [← eqn]
  let tree := index >>> 5
  let leaf := index &&& 31
  let signed := wotsSignF s layer tree leaf dst
  have checked := wots_sign_spec s layer tree leaf dst clean (by omega) (by unfold arena; omega)
  have wots := checked.1
  rw [layout.pub, layout.seed] at wots
  rw [lower_reference sk _ layer tree leaf original lower whereAt, ← wots]
  have step : lowerF s layer index dst =
      if load signed 646 ≠ 0 then signed else rebuild signed layer tree leaf dst := rfl
  rw [step, flag_read]
  by_cases success : at_ signed 646 = 0
  · have valid : leaf < 32 := by
      rw [UInt32.lt_iff_toNat_lt, low_bits index 5 31 rfl]; exact Nat.mod_lt _ (by decide)
    rw [ite_eq_right (show ¬ at_ signed 646 ≠ 0 from fun wrong => wrong success), ite_eq_left success]
    exact rebuild_spec s signed sk layout layer tree leaf dst valid success low high (checked.2 success)
  · rw [ite_eq_left success, ite_eq_right success]
    exact success

def signedBytes (s : Buf) : Option Bytes :=
  if at_ s 646 = 0 then some (bytesAt s 23000 5646) else none

def finishTop (signed : Buf) (leaf : UInt32) :=
  copy (pathF signed 28648 1024 leaf 28322 10 0) 3900 28502 144

def topLayer (s : Buf) (leaf : UInt32) :=
  let signed := wotsSignF s 2 0 leaf 27670
  if load signed 646 ≠ 0 then signed else finishTop signed leaf

def topOutput (sk : SecretKey) (leaf : UInt32) (signature : Bytes) :=
  (signature ++ (LeanKey.Spec.Correct.path sk.kept leaf.toNat 10).flatten ++ sk.surrogates.flatten, sk.root)

theorem top_reference (sk : SecretKey) (standard : sk.b = 10) (message : Bytes)
    (leaf : UInt32) (original : Nat) (whereAt : position original 2 = (0, leaf.toNat)) :
    signLayer sk original 2 message = (LeanKey.wotsSign sk.P sk.S 2 0 leaf.toNat message).map
      (topOutput sk leaf) := by
  simp only [signLayer, whereAt, standard]
  cases LeanKey.wotsSign sk.P sk.S 2 0 leaf.toNat message <;> rfl

theorem finish_top (signed : Buf) (sk : SecretKey) (leaf : UInt32) (valid : leaf < 1024)
    (clean : at_ signed 646 = 0) (nodes : bytesAt signed 3900 144 = sk.surrogates.flatten)
    (packed : Packed signed sk.kept 28648 0 10) :
    signedBytes (finishTop signed leaf) = some (bytesAt signed 23000 4670 ++
      (topOutput sk leaf (bytesAt signed 27670 652)).1) := by
  let mid := pathF signed 28648 1024 leaf 28322 10 0
  have path := path_spec signed sk.kept 28648 1024 leaf 28322 10 rfl valid packed
    (by decide) (by decide) (.inl (by decide))
  have copied := copy_spec mid 3900 28502 144 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at path copied
  have full := path.append copied rfl
  rw [signedBytes, finishTop, full.frame 646 (.inl (by decide)), clean, ite_eq_left rfl,
    show 5646 = 5322 + (18 * 10 + 144) by rfl, bytesAt_add,
    full.out.bytesAt (by decide) (.inl (by decide)), show 23000 + 5322 = 28322 by rfl,
    full.bytes, path.out.bytesAt (by decide) (.inl (by decide)), nodes,
    show 5322 = 4670 + 652 by rfl, bytesAt_add, topOutput]
  simp only [List.append_assoc]

theorem top_spec (s : Buf) (sk : SecretKey) (layout : KeyLayout s sk) (standard : sk.b = 10)
    (clean : at_ s 646 = 0) (leaf : UInt32) (original : Nat) (valid : leaf < 1024)
    (whereAt : position original 2 = (0, leaf.toNat)) :
    signedBytes (topLayer s leaf) = (signLayer sk original 2 (bytesAt s 610 18)).map
      (fun pair => bytesAt s 23000 4670 ++ pair.1) := by
  let signed := wotsSignF s 2 0 leaf 27670
  have checked := wots_sign_spec s 2 0 leaf 27670 clean (by decide) (by decide)
  have wots := checked.1
  simp only [layout.pub, layout.seed, UInt32.reduceToNat] at wots
  rw [top_reference sk standard _ leaf original whereAt, ← wots, topLayer]
  simp only [flag_read]
  by_cases success : at_ signed 646 = 0
  · have same := checked.2 success
    simp only [UInt32.reduceToNat] at same
    have nodes : bytesAt signed 3900 144 = sk.surrogates.flatten :=
      (bytesAt_congr fun pos left right => same pos (by omega) (by omega) (by omega) (by omega)).trans layout.nodes
    have packed := layout.kept.transfer (mid := signed)
      (fun pos left _ => same pos (by omega) (by omega) (by omega) (by omega))
    have before : bytesAt signed 23000 4670 = bytesAt s 23000 4670 :=
      bytesAt_congr fun pos left right => same pos (by omega) (by omega) (by omega) (by omega)
    rw [ite_eq_right (show ¬ at_ signed 646 ≠ 0 from fun wrong => wrong success), ite_eq_left success,
      finish_top signed sk leaf valid success nodes packed, before]
    rfl
  · rw [ite_eq_left success, ite_eq_right success, signedBytes, ite_eq_right success]; rfl

def lastTwo (s : Buf) (index : UInt32) :=
  let mid := lowerF s 1 (index >>> 5) 26928
  if load mid 646 ≠ 0 then mid else topLayer mid (index >>> 10)

def lastTwoRef (sk : SecretKey) (index : Nat) (front message : Bytes) : Option Bytes :=
  match signLayer sk index 1 message with
  | none => none
  | some (part, root) => (signLayer sk index 2 root).map (fun pair => front ++ part ++ pair.1)

theorem last_two_spec (s : Buf) (sk : SecretKey) (layout : KeyLayout s sk) (standard : sk.b = 10)
    (clean : at_ s 646 = 0) (index : UInt32) (bounded : index.toNat < 2 ^ 28)
    (valid : (index >>> 10) < 1024) :
    signedBytes (lastTwo s index) = lastTwoRef sk index.toNat (bytesAt s 23000 3928) (bytesAt s 610 18) := by
  let mid := lowerF s 1 (index >>> 5) 26928
  have positions := layer_positions index bounded
  have step := lower_spec s sk layout clean 1 (index >>> 5) 26928 index.toNat (by decide) positions.2.1 (by decide) (by decide)
  simp only [UInt32.reduceToNat] at step
  rw [lastTwoRef, lastTwo]
  simp only [flag_read]
  cases outcome : signLayer sk index.toNat 1 (bytesAt s 610 18) with
  | none =>
    specialize step _ outcome
    rw [LayerResult] at step
    rw [ite_eq_left step, signedBytes, ite_eq_right step]
  | some pair =>
    obtain ⟨part, root⟩ := pair
    specialize step _ outcome
    rw [LayerResult] at step
    have ok := step.1
    have final := top_spec mid sk step.2.1 standard ok _ index.toNat valid positions.2.2
    have before : bytesAt mid 23000 4670 = bytesAt s 23000 3928 ++ part := step.2.2.1
    rw [step.2.2.2, before] at final
    rw [ite_eq_right (show ¬ at_ mid 646 ≠ 0 from fun wrong => wrong ok)]
    exact final

def allLayers (s : Buf) (index : UInt32) :=
  let mid := lowerF s 0 index 26186
  if load mid 646 ≠ 0 then mid else lastTwo mid index

def allLayersRef (sk : SecretKey) (index : Nat) (front message : Bytes) : Option Bytes :=
  match signLayer sk index 0 message with
  | none => none
  | some (part, root) => lastTwoRef sk index (front ++ part) root

theorem layers_spec (s : Buf) (sk : SecretKey) (layout : KeyLayout s sk) (standard : sk.b = 10)
    (clean : at_ s 646 = 0) (index : UInt32) (bounded : index.toNat < 2 ^ 28)
    (valid : (index >>> 10) < 1024) :
    signedBytes (allLayers s index) = allLayersRef sk index.toNat (bytesAt s 23000 3186) (bytesAt s 610 18) := by
  let mid := lowerF s 0 index 26186
  have step := lower_spec s sk layout clean 0 index 26186 index.toNat (by decide) (layer_positions index bounded).1
      (by decide) (by decide)
  simp only [UInt32.reduceToNat] at step
  rw [allLayersRef, allLayers]
  simp only [flag_read]
  cases outcome : signLayer sk index.toNat 0 (bytesAt s 610 18) with
  | none =>
    specialize step _ outcome
    rw [LayerResult] at step
    rw [ite_eq_left step, signedBytes, ite_eq_right step]
  | some pair =>
    obtain ⟨part, root⟩ := pair
    specialize step _ outcome
    rw [LayerResult] at step
    have ok := step.1
    have final := last_two_spec mid sk step.2.1 standard ok index bounded valid
    have before : bytesAt mid 23000 3928 = bytesAt s 23000 3186 ++ part := step.2.2.1
    rw [step.2.2.2, before] at final
    rw [ite_eq_right (show ¬ at_ mid 646 ≠ 0 from fun wrong => wrong ok)]
    exact final

end Spec.Fast
