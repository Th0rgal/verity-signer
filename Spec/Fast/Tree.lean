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

def ParentFrame (s result : Buf) (start stop : Nat) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 736 ∨ 776 ≤ pos) → (pos < start ∨ stop ≤ pos) →
    at_ result pos = at_ s pos

theorem parent_step (s : Buf) (src dst index : UInt32) (pub children : Bytes)
    (layer tree level : Nat) (low : 4096 ≤ src.toNat) (high : 4096 ≤ dst.toNat)
    (readable : src.toNat + 36 ≤ arena) (fits : dst.toNat + 18 ≤ arena)
    (header : bytesAt s 700 36 = pub ++ adrsPre layer tree TREE 0 level)
    (pair : bytesAt s src.toNat 36 = children) :
    let mid := copy (put32 s 736 index) src 740 36
    let result := hashAt mid 700 76 dst
    bytesAt result dst.toNat 18 = treeNode pub layer tree level index.toNat children ∧
      ParentFrame s result dst.toNat (dst.toNat + 18) := by
  let mid := copy (put32 s 736 index) src 740 36
  have word := put32_writes s 736 index (by decide)
  have stage := copy_spec (put32 s 736 index) src 740 36 readable (by decide) (.inr (by simp; omega))
  simp only [UInt32.reduceToNat] at word stage
  have data := word.append stage rfl
  have input : Window 700 76 := by unfold Window; decide
  have output : Window dst 18 := ⟨by omega, fits⟩
  have hash := hashWork_keccak mid input output (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [hashAt, hash, show 76 = 36 + (4 + 36) by rfl, bytesAt_add,
      data.out.bytesAt (by decide) (.inl (by decide)), header, show 700 + 36 = 736 by rfl,
      data.bytes, word.out.bytesAt (by omega) (.inr (by omega)), pair, treeNode, LeanKey.th, adrs_eq]
    simp only [List.append_assoc]
    rfl
  · intro pos min scratch outside
    exact (hashWork_frame mid 1 input output pos min outside).trans (data.frame pos (by omega))

theorem parents_loop (s : Buf) (base width index : UInt32) (pub : Bytes)
    (layer tree level : Nat) (children parents : List Bytes)
    (low : 4096 ≤ base.toNat) (fits : base.toNat + 54 * width.toNat ≤ arena)
    (limit : index ≤ width)
    (header : bytesAt s 700 36 = pub ++ adrsPre layer tree TREE 0 level)
    (row : Row s base.toNat (2 * width.toNat) children)
    (front : Row s (base.toNat + 36 * width.toNat) index.toNat parents)
    (reference : ∀ slot, slot < width.toNat → parents.getD slot [] =
      treeNode pub layer tree level slot (children.getD (2 * slot) [] ++ children.getD (2 * slot + 1) [])) :
    let start := base.toNat + 36 * width.toNat
    let result := parentsF s base width index
    Row result start width.toNat parents ∧
      ParentFrame s result (start + 18 * index.toNat) (start + 18 * width.toNat) := by
  rw [parentsF]
  split
  · rename_i more
    have bound := UInt32.lt_iff_toNat_lt.mp more
    unfold arena at fits
    let src := base + 36 * index
    let dst := base + 36 * width + 18 * index
    let mid := hashAt (copy (put32 s 736 index) src 740 36) 700 76 dst
    have read : src.toNat = base.toNat + 36 * index.toNat := by
      simp only [src, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have write : dst.toNat = base.toNat + 36 * width.toNat + 18 * index.toNat := by
      simp only [dst, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have pair : bytesAt s src.toNat 36 = children.getD (2 * index.toNat) [] ++
        children.getD (2 * index.toNat + 1) [] := by
      rw [show 36 = 18 + 18 by rfl, bytesAt_add,
        show src.toNat + 18 = base.toNat + 18 * (2 * index.toNat + 1) by omega,
        show src.toNat = base.toNat + 18 * (2 * index.toNat) by omega,
        row _ (by omega), row _ (by omega)]
    obtain ⟨output, frame⟩ := parent_step s src dst index pub _ layer tree level (by omega)
      (by omega) (by unfold arena; omega) (by unfold arena; omega) header pair
    have tag : bytesAt mid 700 36 = pub ++ adrsPre layer tree TREE 0 level :=
      (bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)).trans header
    have intact : Row mid base.toNat (2 * width.toNat) children := by
      intro slot valid
      exact (bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)).trans
        (row slot valid)
    have next : Row mid (base.toNat + 36 * width.toNat) (index + 1).toNat parents := by
      rw [inc]
      apply front.extend
      · rw [← write, output, reference _ bound]
      · intro pos left right; exact frame pos (by omega) (by omega) (by omega)
    obtain ⟨result, rest⟩ := parents_loop mid base width (index + 1) pub layer tree level children parents
      low fits (UInt32.le_iff_toNat_le.mpr (by omega)) tag intact next reference
    refine ⟨result, ?_⟩
    intro pos min scratch outside
    exact (rest pos min scratch (by omega)).trans (frame pos min scratch (by omega))
  · rename_i stop
    rw [UInt32.lt_iff_toNat_lt] at stop
    rw [UInt32.le_iff_toNat_le] at limit
    have same : index = width := UInt32.toNat_inj.mp (by omega)
    subst index
    exact ⟨front, fun _ _ _ _ => rfl⟩
termination_by width.toNat - index.toNat
decreasing_by apply put_dec; assumption

open LeanKey (merkle N)
open LeanKey.Spec (Uniform merkle_level th_length be_length)

theorem tree_header (s : Buf) (layer tree level : UInt32) :
    bytesAt (address s layer tree 2 0 level 0) 700 36 =
      bytesAt s 432 18 ++ adrsPre layer.toNat tree.toNat TREE 0 level.toNat := by
  have data := (address_writes s layer tree 2 0 level 0).bytes
  rw [show 40 = 36 + 4 by rfl, bytesAt_add, adrs_eq, ← List.append_assoc] at data
  exact (List.append_inj data (by simp only [bytesAt_length, List.length_append, adrsPre_length])).1

def LevelsFrame (s result : Buf) (start stop : Nat) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 776 ≤ pos) →
    (pos < start ∨ stop ≤ pos) → at_ result pos = at_ s pos

theorem levels_loop (s : Buf) (layer tree base width height level : UInt32) (rest : Nat)
    (pub : Bytes) (bottom : List Bytes) (uniform : Uniform N bottom)
    (size : bottom.length = 2 ^ height.toNat) (key : bytesAt s 432 18 = pub)
    (depth : height.toNat = level.toNat + rest) (wide : width.toNat = 2 ^ rest)
    (low : 4096 ≤ base.toNat) (fits : base.toNat + 36 * width.toNat ≤ arena)
    (row : Row s base.toNat width.toNat
      ((merkle (treeNode pub layer.toNat tree.toNat) height.toNat bottom).getD level.toNat [])) :
    let levels := merkle (treeNode pub layer.toNat tree.toNat) height.toNat bottom
    let result := levelsF s layer tree base width height level
    Packed result levels base.toNat level.toNat rest ∧
      bytesAt result 610 18 = (levels.getD height.toNat []).getD 0 [] ∧
      LevelsFrame s result (base.toNat + 18 * width.toNat) (base.toNat + 36 * width.toNat) := by
  let node := treeNode pub layer.toNat tree.toNat
  let levels := merkle node height.toNat bottom
  induction rest generalizing s base width level with
  | zero =>
    have stop : ¬ level < height := by rw [UInt32.lt_iff_toNat_lt]; omega
    have saved := copy_spec s base 610 18 (by simp; omega) (by decide) (.inr (by simp; omega))
    simp only [UInt32.reduceToNat] at saved
    rw [levelsF, dite_eq_right stop]
    rw [wide] at row
    refine ⟨?_, ?_, fun pos _ outside _ _ => saved.frame pos outside⟩
    · exact Packed.transfer (rest := 0) row fun pos left _ => saved.frame pos (by omega)
    · have value := row 0 (by decide)
      simp only [Nat.mul_zero, Nat.add_zero] at value depth
      rw [saved.bytes, value, ← show level.toNat = height.toNat from depth.symm]
  | succ rest ih =>
    have more : level < height := by rw [UInt32.lt_iff_toNat_lt]; omega
    have inc : (level + 1).toNat = level.toNat + 1 := by
      have bound := height.toNat_lt
      rw [UInt32.toNat_add]; simp; omega
    let half := width >>> 1
    let next := base + 18 * width
    let tagged := address s layer tree 2 0 (level + 1) 0
    let mid := parentsF tagged base half 0
    have reduced : half.toNat = 2 ^ rest := by
      rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, wide, Nat.pow_succ]; simp
    have twice : width.toNat = 2 * half.toNat := by rw [wide, reduced, Nat.pow_succ, Nat.mul_comm]
    unfold arena at fits
    have offset : next.toNat = base.toNat + 18 * width.toNat := by
      simp only [next, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have tag := address_writes s layer tree 2 0 (level + 1) 0
    have header := tree_header s layer tree (level + 1)
    rw [key, inc] at header
    have current : Row tagged base.toNat (2 * half.toNat) (levels.getD level.toNat []) := by
      intro slot valid
      exact (bytesAt_congr fun pos left _ => tag.frame pos (by omega)).trans (row slot (by omega))
    have length := (merkle_level node (fun _ _ _ => th_length _ _ _) height.toNat bottom uniform
      level.toNat (by omega)).1
    rw [size, show 2 ^ height.toNat = 2 ^ level.toNat * width.toNat by rw [depth, Nat.pow_add, wide],
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at length
    obtain ⟨built, frame⟩ := parents_loop tagged base half 0 pub layer.toNat tree.toNat
      (level.toNat + 1) _ (levels.getD (level.toNat + 1) []) low (by unfold arena; omega)
      (by simp) header current (fun _ bad => by simp at bad)
      (fun slot valid => merkle_succ node bottom _ _ (by omega) slot (by rw [length]; omega))
    simp only [UInt32.reduceToNat, Nat.mul_zero, Nat.add_zero] at frame
    have keep (pos : Nat) (min : 400 ≤ pos) (scratch : pos < 700 ∨ 776 ≤ pos)
        (outside : pos < next.toNat ∨ next.toNat + 18 * half.toNat ≤ pos) : at_ mid pos = at_ s pos :=
      (frame pos min (by omega) (by omega)).trans (tag.frame pos (by omega))
    have same : bytesAt mid 432 18 = pub :=
      (bytesAt_congr fun pos left right => keep pos (by omega) (by omega) (by omega)).trans key
    rw [← show next.toNat = base.toNat + 36 * half.toNat by omega, ← inc] at built
    obtain ⟨packed, root, later⟩ := ih mid next half (level + 1) same (by omega) reduced
      (by omega) (by unfold arena; omega) built
    dsimp only
    rw [levelsF, dite_eq_left more, Packed]
    refine ⟨⟨?_, ?_⟩, root, ?_⟩
    · rw [← wide]
      intro slot valid
      apply Eq.trans _ (row slot valid)
      apply bytesAt_congr
      intro pos left right
      exact (later pos (by omega) (by omega) (by omega) (by omega)).trans
        (keep pos (by omega) (by omega) (by omega))
    · rw [offset, inc, wide] at packed
      exact packed
    · intro pos min rootFree scratch outside
      exact (later pos min rootFree scratch (by omega)).trans (keep pos min scratch (by omega))

def referenceTree (s : Buf) (layer tree width height : UInt32) :=
  merkle (treeNode (bytesAt s 432 18) layer.toNat tree.toNat) height.toNat (leaves s layer tree width)

theorem tree_spec (s : Buf) (layer tree base width height : UInt32)
    (wide : width.toNat = 2 ^ height.toNat) (low : 4096 ≤ base.toNat)
    (fits : base.toNat + 36 * width.toNat ≤ arena) :
    let levels := referenceTree s layer tree width height
    let result := levelsF (leavesF s layer tree base width 0) layer tree base width height 0
    Packed result levels base.toNat 0 height.toNat ∧
      bytesAt result 610 18 = (levels.getD height.toNat []).getD 0 [] ∧
      ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 3888 ≤ pos) →
        (pos < base.toNat ∨ base.toNat + 36 * width.toNat ≤ pos) → at_ result pos = at_ s pos := by
  let mid := leavesF s layer tree base width 0
  let bottom := leaves s layer tree width
  obtain ⟨row, frame⟩ := leaves_spec s layer tree base width low (by omega)
  have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
    bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)
  have uniform : Uniform N bottom := LeanKey.Spec.uniform_map_on _ _ (fun _ _ => th_length _ _ _)
  have size : bottom.length = 2 ^ height.toNat := by simp [bottom, leaves, wide]
  have first : (referenceTree s layer tree width height).getD 0 [] = bottom := by
    rw [referenceTree, LeanKey.Spec.Correct.merkle_getD _ _ _ _ (by omega)]
    rfl
  have initial : Row mid base.toNat width.toNat ((referenceTree s layer tree width height).getD 0 []) :=
    first.symm ▸ row
  obtain ⟨packed, root, later⟩ := levels_loop mid layer tree base width height 0 height.toNat
    _ bottom uniform size pub (by simp) wide low fits initial
  refine ⟨packed, root, ?_⟩
  intro pos min rootFree scratch outside
  exact (later pos min rootFree (by omega) (by omega)).trans (frame pos min scratch (by omega))

end Spec.Fast
