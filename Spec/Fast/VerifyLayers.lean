import LeanKey.Fast.VerifyLayers
import Spec.Fast.VerifyWots
import Spec.Fast.VerifyPath
import Spec.Fast.Reply

namespace Spec.Fast

open LeanKey.Fast

theorem matchRoot_iff (s : Buf) (index : UInt32) :
    matchRoot s index = true ↔ ∀ pos, index.toNat ≤ pos → pos < 18 →
      at_ s (610 + pos) = at_ s (482 + pos) := by
  rw [matchRoot]
  split
  · rename_i more
    have small : index.toNat < 18 := UInt32.lt_iff_toNat_lt.mp more
    have left : (610 + index).toNat = 610 + index.toNat := by rw [UInt32.toNat_add]; simp; omega
    have right : (482 + index).toNat = 482 + index.toNat := by rw [UInt32.toNat_add]; simp; omega
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    rw [load_at _ _ (by rw [left]; unfold arena; omega), left,
      load_at _ _ (by rw [right]; unfold arena; omega), right]
    split
    · rename_i same
      rw [matchRoot_iff, inc]
      constructor
      · intro later pos low high
        by_cases here : pos = index.toNat
        · exact here.symm ▸ same
        · exact later pos (by omega) high
      · exact fun all pos low high => all pos (by omega) high
    · rename_i different
      exact ⟨fun impossible => by contradiction, fun all => (different (all _ (Nat.le_refl _) small)).elim⟩
  · rename_i done
    rw [UInt32.lt_iff_toNat_lt] at done
    exact ⟨fun _ pos low high => by simp at done; omega, fun _ => rfl⟩
termination_by (18 : UInt32).toNat - index.toNat
decreasing_by apply put_dec; assumption

theorem matchRoot_exact (s : Buf) : matchRoot s 0 = true ↔ bytesAt s 610 18 = bytesAt s 482 18 := by
  simp [matchRoot_iff, bytesAt, List.map_inj_left]

def LayerFrame (s result : Buf) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → pos ≠ 646 → (pos < 700 ∨ 776 ≤ pos) →
    (pos < 3100 ∨ 3132 ≤ pos) → (pos < 3200 ∨ 3888 ≤ pos) → at_ result pos = at_ s pos

theorem verifyLayer_exact (s : Buf) (index layer tree leaf src height : UInt32)
    (position : LeanKey.position index.toNat layer.toNat = (tree.toNat, leaf.toNat))
    (limit : height.toNat ≤ 18) (low : 26186 ≤ src.toNat) (high : src.toNat + 652 + 18 * height.toNat ≤ 28646) :
    let result := verifyLayerF s layer tree leaf src height
    readWots result = (readWots s).bind (fun msg => LeanKey.verifyLayer (bytesAt s 432 18)
      index.toNat layer.toNat msg (bytesAt s src.toNat (652 + 18 * height.toNat))) ∧ LayerFrame s result := by
  simp only [verifyLayerF, flag_read]
  have offset : (src + 652).toNat = src.toNat + 652 := by rw [UInt32.toNat_add]; simp; omega
  obtain ⟨verified, frame⟩ := verifyWots_exact s layer tree leaf src low (by omega)
  generalize verifyWotsF s layer tree leaf src = mid at verified frame ⊢
  obtain ⟨root, keep⟩ := verifyPath_exact mid layer tree leaf (src + 652) height limit (by omega) (by omega)
  have seed : bytesAt mid 432 18 = bytesAt s 432 18 :=
    bytesAt_congr fun pos lo hi => frame pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have path : bytesAt mid (src.toNat + 652) (18 * height.toNat) = bytesAt s (src.toNat + 652) (18 * height.toNat) :=
    bytesAt_congr fun pos lo _ => frame pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [seed, offset, path] at root
  by_cases clean : at_ s 646 = 0
  · rw [ite_eq_right (fun bad => bad clean)]
    rw [ite_eq_left clean] at verified
    constructor
    · rw [show readWots s = some (bytesAt s 610 18) by rw [readWots, ite_eq_left clean],
        Option.bind_some, LeanKey.verifyLayer, position]
      dsimp only
      rw [show 4 + LeanKey.V * LeanKey.N = 652 by rfl, bytesAt_add s src.toNat 652,
        List.take_left' (bytesAt_length ..), List.drop_left' (bytesAt_length ..), ← verified]
      by_cases good : at_ mid 646 = 0
      · rw [ite_eq_right (fun bad => bad good), readWots, keep 646 (by decide) (.inr (by decide)) (.inl (by decide)),
          ite_eq_left good, root, readWots, ite_eq_left good]
      · rw [ite_eq_left good, readWots, ite_eq_right good]
    · intro pos min dest notFlag scratch digits slots
      have same := frame pos min dest notFlag (by omega) digits slots
      split
      · exact same
      · exact (keep pos min dest scratch).trans same
  · simp only [ite_eq_left clean, readWots, ite_eq_right clean]
    exact ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem LayerFrame.region {s result : Buf} (frame : LayerFrame s result) (off len : Nat)
    (low : 400 ≤ off) (safe : off + len ≤ 610 ∨ 3888 ≤ off) :
    bytesAt result off len = bytesAt s off len := by
  apply bytesAt_congr
  intro pos left right
  exact frame pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def acceptsRoot (s : Buf) := if load s 646 = 0 then matchRoot s 0 else false

theorem acceptsRoot_exact (s : Buf) :
    acceptsRoot s = decide (readWots s = some (bytesAt s 482 18)) := by
  apply Bool.eq_iff_iff.mpr
  rw [acceptsRoot, flag_read, readWots, decide_eq_true_eq]
  split
  · rw [matchRoot_exact, Option.some.injEq]
  · simp

theorem composeLayers (s first second last : Buf) (index : Nat) (clean : at_ s 646 = 0)
    (one : readWots first = (readWots s).bind fun msg => LeanKey.verifyLayer (bytesAt s 432 18) index 0 msg (bytesAt s 26186 742))
    (two : readWots second = (readWots first).bind fun msg => LeanKey.verifyLayer (bytesAt first 432 18) index 1 msg (bytesAt first 26928 742))
    (three : readWots last = (readWots second).bind fun msg => LeanKey.verifyLayer (bytesAt second 432 18) index 2 msg (bytesAt second 27670 976))
    (frameOne : LayerFrame s first) (frameTwo : LayerFrame first second) (frameThree : LayerFrame second last) :
    acceptsRoot last = verifyLayers (bytesAt s 432 18) (bytesAt s 482 18) index
      (bytesAt s 610 18) (bytesAt s 26186 742) (bytesAt s 26928 742) (bytesAt s 27670 976) := by
  simp only [acceptsRoot_exact, three, frameThree.region 482 18 (by decide) (by decide),
    two, frameTwo.region 432 18 (by decide) (by decide), frameTwo.region 27670 976 (by decide) (by decide),
    frameTwo.region 482 18 (by decide) (by decide), one, frameOne.region 432 18 (by decide) (by decide),
    frameOne.region 26928 742 (by decide) (by decide), frameOne.region 27670 976 (by decide) (by decide),
    frameOne.region 482 18 (by decide) (by decide)]
  rw [readWots, ite_eq_left clean, Option.bind_some, verifyLayers]
  split
  · rename_i failed
    simp only [failed, Option.bind_none, reduceCtorEq, decide_false]
  · rename_i firstKey success
    simp only [success, Option.bind_some]
    split
    · rename_i failed
      simp only [failed, Option.bind_none, reduceCtorEq, decide_false]
    · rename_i secondKey accepted
      simp only [accepted, Option.bind_some]
      split
      · rename_i failed
        simp only [failed, reduceCtorEq, decide_false]
      · rename_i reached final
        simp only [final, Option.some.injEq]

theorem verifyLayers_exact (s : Buf) (index : UInt32) (bounded : index.toNat < 2 ^ 28)
    (clean : at_ s 646 = 0) :
    verifyLayersF s index = verifyLayers (bytesAt s 432 18) (bytesAt s 482 18) index.toNat
      (bytesAt s 610 18) (bytesAt s 26186 742) (bytesAt s 26928 742) (bytesAt s 27670 976) := by
  obtain ⟨bottom, middle, top⟩ := layer_positions index bounded
  obtain ⟨one, frameOne⟩ := verifyLayer_exact s index 0 (index >>> 5) (index &&& 31) 26186 5
    bottom (by decide) (by decide) (by decide)
  let first := verifyLayerF s 0 (index >>> 5) (index &&& 31) 26186 5
  obtain ⟨two, frameTwo⟩ := verifyLayer_exact first index 1 ((index >>> 5) >>> 5) ((index >>> 5) &&& 31)
    26928 5 middle (by decide) (by decide) (by decide)
  let second := verifyLayerF first 1 ((index >>> 5) >>> 5) ((index >>> 5) &&& 31) 26928 5
  obtain ⟨three, frameThree⟩ := verifyLayer_exact second index 2 0 (index >>> 10) 27670 18
    top (by decide) (by decide) (by decide)
  exact composeLayers s first second _ index.toNat clean one two three frameOne frameTwo frameThree

end Spec.Fast
