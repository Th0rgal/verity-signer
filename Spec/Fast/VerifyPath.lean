import LeanKey.Fast.VerifyPath
import Spec.Fast.Address
import Spec.Fast.Index
import Spec.Correct.Lists

namespace Spec.Fast

open LeanKey.Fast
open LeanKey (Bytes chunks N treeNode)

private def PathFrame (s result : Buf) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 776 ≤ pos) →
    at_ result pos = at_ s pos

private theorem path_parent (s : Buf) (layer tree level number left right : UInt32)
    (leftSafe : left.toNat + 18 ≤ 700 ∨ 776 ≤ left.toNat) (leftHigh : left.toNat + 18 ≤ 28646)
    (rightSafe : right.toNat + 18 ≤ 700 ∨ 776 ≤ right.toNat) (rightHigh : right.toNat + 18 ≤ 28646)
    (leftLow : 400 ≤ left.toNat) (rightLow : 400 ≤ right.toNat) :
    let result := verifyPathParent s layer tree level number left right
    bytesAt result 610 18 = treeNode (bytesAt s 432 18) layer.toNat tree.toNat level.toNat
      number.toNat (bytesAt s left.toNat 18 ++ bytesAt s right.toNat 18) ∧ PathFrame s result := by
  let header := address s layer tree 2 0 level number
  let ready := copy (copy header left 740 18) right 758 18
  have tag := address_writes s layer tree 2 0 level number
  have first := copy_spec header left 740 18 (by unfold arena; simp; omega)
    (by decide) (by simp; omega)
  have second := copy_spec (copy header left 740 18) right 758 18 (by unfold arena; simp; omega)
    (by decide) (by simp; omega)
  simp only [UInt32.reduceToNat] at tag first second
  have full := tag.append (first.append second rfl) rfl
  have input : Window 700 76 := by unfold Window; decide
  have output : Window 610 18 := by unfold Window; decide
  have hash := hashWork_keccak ready input output (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [verifyPathParent, hashAt, hash, show 76 = 40 + (18 + 18) by rfl, full.bytes,
      first.out.bytesAt rightLow (by omega), tag.out.bytesAt leftLow (by omega),
      tag.out.bytesAt rightLow (by omega)]
    rfl
  · intro pos min dest scratch
    exact (hashWork_frame ready 1 input output pos min dest).trans (full.frame pos scratch)

private def pathStep (pub : Bytes) (layer tree leaf : Nat) (value : Bytes) (item : Bytes × Nat) :=
  treeNode pub layer tree (item.2 + 1) (leaf / 2 ^ (item.2 + 1))
    (if leaf / 2 ^ item.2 % 2 = 0 then value ++ item.1 else item.1 ++ value)

private theorem path_next (s : Buf) (layer tree leaf path level : UInt32)
    (limit : level.toNat < 18) (low : 26838 ≤ path.toNat) (high : path.toNat + 18 ≤ 28646) :
    let mid := verifyPathNext s layer tree leaf path level
    bytesAt mid 610 18 = pathStep (bytesAt s 432 18) layer.toNat tree.toNat leaf.toNat
      (bytesAt s 610 18) (bytesAt s path.toNat 18, level.toNat) ∧ PathFrame s mid := by
  have inc : (level + 1).toNat = level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  have number : (leaf >>> (level + 1)).toNat = leaf.toNat / 2 ^ (level.toNat + 1) := by
    rw [UInt32.toNat_shiftRight, inc, Nat.mod_eq_of_lt (by omega : level.toNat + 1 < 32),
      Nat.shiftRight_eq_div_pow]
  have even : (leaf >>> level) &&& 1 = 0 ↔ leaf.toNat / 2 ^ level.toNat % 2 = 0 := by
    rw [← UInt32.toNat_inj, low_bits _ 1 1 rfl, UInt32.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : level.toNat < 32)]
    rfl
  have parent := path_parent s layer tree (level + 1) (leaf >>> (level + 1))
  simp only [number, inc] at parent
  simp only [verifyPathNext, pathStep, even]
  split
  · exact parent 610 path (by decide) (by decide) (by omega) high (by decide) (by omega)
  · exact parent path 610 (by omega) high (by decide) (by decide) (by omega) (by decide)

private theorem path_loop (s : Buf) (layer tree leaf path height level : UInt32) (rest : Nat)
    (limit : height.toNat ≤ 18) (count : level.toNat + rest = height.toNat)
    (low : 26838 ≤ path.toNat) (high : path.toNat + 18 * rest ≤ 28646) :
    let result := verifyPathLoop s layer tree leaf path height level
    let nodes := chunks (bytesAt s path.toNat (18 * rest)) N
    bytesAt result 610 18 = (nodes.zipIdx level.toNat).foldl
      (pathStep (bytesAt s 432 18) layer.toNat tree.toNat leaf.toNat) (bytesAt s 610 18) ∧
      PathFrame s result := by
  induction rest generalizing s path level with
  | zero =>
    have done : ¬ level < height := by rw [UInt32.lt_iff_toNat_lt]; omega
    rw [verifyPathLoop, dite_eq_right done]
    refine ⟨?_, fun _ _ _ _ => rfl⟩
    simp [chunks, N, bytesAt]
  | succ rest prior =>
    have more : level < height := by rw [UInt32.lt_iff_toNat_lt]; omega
    have inc : (level + 1).toNat = level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have advance : (path + 18).toNat = path.toNat + 18 := by rw [UInt32.toNat_add]; simp; omega
    let mid := verifyPathNext s layer tree leaf path level
    obtain ⟨value, frame⟩ := path_next s layer tree leaf path level (by omega) low (by omega)
    have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
      bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)
    have tail : bytesAt mid (path + 18).toNat (18 * rest) = bytesAt s (path.toNat + 18) (18 * rest) := by
      rw [advance]
      exact bytesAt_congr fun pos left _ => frame pos (by omega) (by omega) (by omega)
    obtain ⟨result, keep⟩ := prior mid (path + 18) (level + 1) (by omega) (by omega) (by omega)
    rw [verifyPathLoop, dite_eq_left more]
    change bytesAt (verifyPathLoop mid _ _ _ _ _ _) _ _ = _ ∧ PathFrame s _
    constructor
    · rw [result, pub, tail, inc, value, show 18 * (rest + 1) = 18 + 18 * rest by omega,
        bytesAt_add, LeanKey.Spec.Correct.chunks_append (by decide) (by rw [bytesAt_length]; rfl),
        List.zipIdx_cons, List.foldl_cons]
    · intro pos min dest scratch
      exact (keep pos min dest scratch).trans (frame pos min dest scratch)

theorem verifyPath_exact (s : Buf) (layer tree leaf path height : UInt32)
    (limit : height.toNat ≤ 18) (low : 26838 ≤ path.toNat)
    (high : path.toNat + 18 * height.toNat ≤ 28646) :
    let result := verifyPathF s layer tree leaf path height
    bytesAt result 610 18 = LeanKey.climb (LeanKey.treeNode (bytesAt s 432 18) layer.toNat tree.toNat)
      (bytesAt s 610 18) leaf.toNat (LeanKey.chunks (bytesAt s path.toNat (18 * height.toNat)) LeanKey.N) ∧
      ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 776 ≤ pos) →
        at_ result pos = at_ s pos := by
  exact path_loop s layer tree leaf path height 0 height.toNat limit (by simp) low high

end Spec.Fast
