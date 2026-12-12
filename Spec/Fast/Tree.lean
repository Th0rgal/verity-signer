import Spec.Fast.Path
import Spec.Fast.Wots

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes be treeNode adrs wotsPk TREE)
open LeanKey.Spec.Correct (getD_map_range merkle_succ)

def TreeFrame (s result : Buf) (start stop : Nat) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 700 ∨ 3888 ≤ pos) → (pos < start ∨ stop ≤ pos) →
    at_ result pos = at_ s pos

theorem Row.extend {s mid base index nodes} (front : Row s base index nodes)
    (written : bytesAt mid (base + 18 * index) 18 = nodes.getD index [])
    (keep : ∀ pos, base ≤ pos → pos < base + 18 * index → at_ mid pos = at_ s pos) :
    Row mid base (index + 1) nodes := by
  intro slot bound
  by_cases last : slot = index
  · exact last ▸ written
  · exact (bytesAt_congr fun pos left right => keep pos (by omega) (by omega)).trans (front slot (by omega))

def leaves (s : Buf) (layer tree count : UInt32) :=
  (List.range count.toNat).map fun index =>
    wotsPk (bytesAt s 432 18) (bytesAt s 400 32) layer.toNat tree.toNat index

theorem leaves_loop (s : Buf) (layer tree base count index : UInt32)
    (low : 4096 ≤ base.toNat) (fits : base.toNat + 18 * count.toNat ≤ arena)
    (limit : index ≤ count) (front : Row s base.toNat index.toNat (leaves s layer tree count)) :
    let result := leavesF s layer tree base count index
    Row result base.toNat count.toNat (leaves s layer tree count) ∧
      TreeFrame s result (base.toNat + 18 * index.toNat) (base.toNat + 18 * count.toNat) := by
  rw [leavesF]
  split
  · rename_i more
    have bound := UInt32.lt_iff_toNat_lt.mp more
    unfold arena at fits
    let dst := base + 18 * index
    let mid := wotsPkF s layer tree index dst
    have off : dst.toNat = base.toNat + 18 * index.toNat := by
      simp only [dst, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    obtain ⟨output, frame⟩ := wots_pk_spec s layer tree index dst (by omega) (by unfold arena; omega)
    have keep (pos : Nat) (left : 400 ≤ pos) (right : pos < 700) : at_ mid pos = at_ s pos :=
      frame pos left (.inl right) (.inl (by omega)) (.inl (by omega))
    have same : leaves mid layer tree count = leaves s layer tree count := by
      have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
        bytesAt_congr fun pos left right => keep pos (by omega) (by omega)
      have seed : bytesAt mid 400 32 = bytesAt s 400 32 :=
        bytesAt_congr fun pos left right => keep pos left (by omega)
      simp only [leaves, pub, seed]
    have next : Row mid base.toNat (index + 1).toNat (leaves mid layer tree count) := by
      rw [inc, same]
      apply front.extend
      · rw [← off, output, leaves, getD_map_range _ _ bound]
      · intro pos left right; exact frame pos (by omega) (.inr (by omega)) (.inr (by omega)) (.inl (by omega))
    obtain ⟨row, rest⟩ := leaves_loop mid layer tree base count (index + 1) low fits
      (UInt32.le_iff_toNat_le.mpr (by omega)) next
    rw [same] at row
    refine ⟨row, ?_⟩
    intro pos left work outside
    exact (rest pos left work (by omega)).trans (frame pos left (by omega) (by omega) (by omega))
  · rename_i stop
    have same : index = count := by
      rw [UInt32.lt_iff_toNat_lt] at stop
      rw [UInt32.le_iff_toNat_le] at limit
      exact UInt32.toNat_inj.mp (by omega)
    subst index
    exact ⟨front, fun _ _ _ _ => rfl⟩
termination_by count.toNat - index.toNat
decreasing_by apply put_dec; assumption

theorem leaves_spec (s : Buf) (layer tree base count : UInt32)
    (low : 4096 ≤ base.toNat) (fits : base.toNat + 18 * count.toNat ≤ arena) :
    let result := leavesF s layer tree base count 0
    Row result base.toNat count.toNat (leaves s layer tree count) ∧
      TreeFrame s result base.toNat (base.toNat + 18 * count.toNat) :=
  leaves_loop s layer tree base count 0 low fits (by simp) (fun _ bad => by simp at bad)

end Spec.Fast
