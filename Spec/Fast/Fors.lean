import Spec.Fast.Tree

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes forsNode FORS_TREE A)

theorem fors_step (s : Buf) (src dst stride index : UInt32) (pub : Bytes)
    (tree leaf column level slot : Nat) (low : 4096 ≤ src.toNat) (high : 4096 ≤ dst.toNat)
    (short : stride.toNat ≤ 36) (readable : src.toNat + stride.toNat ≤ arena)
    (fits : dst.toNat + 18 ≤ arena) (number : index.toNat = column * 2 ^ (A - level) + slot)
    (header : bytesAt s 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf level) :
    let mid := copy (put32 s 736 index) src 740 stride
    let result := hashAt mid 700 (40 + stride) dst
    bytesAt result dst.toNat 18 = forsNode pub tree leaf column level slot
      (bytesAt s src.toNat stride.toNat) ∧ ParentFrame s result dst.toNat (dst.toNat + 18) := by
  let mid := copy (put32 s 736 index) src 740 stride
  have word := put32_writes s 736 index (by decide)
  have stage := copy_spec (put32 s 736 index) src 740 stride readable
    (by unfold arena; simp; omega) (.inr (by simp; omega))
  simp only [UInt32.reduceToNat] at word stage
  have data := word.append stage rfl
  have length : (40 + stride).toNat = 36 + (4 + stride.toNat) := by
    rw [UInt32.toNat_add]; simp; omega
  have input : Window 700 (40 + stride) := ⟨by decide, by unfold arena; rw [length]; simp; omega⟩
  have output : Window dst 18 := ⟨by omega, fits⟩
  have hash := hashWork_keccak mid input output (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [hashAt, hash, length, bytesAt_add, data.out.bytesAt (by decide) (.inl (by decide)),
      header, show 700 + 36 = 736 by rfl, data.bytes, word.out.bytesAt (by omega) (.inr (by omega)),
      number, forsNode, LeanKey.th, adrs_eq]
    simp only [List.append_assoc]
    rfl
  · intro pos min scratch outside
    exact (hashWork_frame mid 1 input output pos min outside).trans (data.frame pos (by omega))

theorem fors_level (s : Buf) (base width stride index : UInt32) (pub : Bytes)
    (tree leaf column level : Nat) (nodes : List Bytes)
    (origin : base.toNat = column * 2 ^ (A - level)) (small : base.toNat ≤ 16384)
    (size : width.toNat ≤ 1024) (step : stride.toNat = 18 ∨ stride.toNat = 36)
    (limit : index ≤ width) (header : bytesAt s 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf level)
    (front : Row s 4096 index.toNat nodes)
    (pending : ∀ slot, index.toNat ≤ slot → slot < width.toNat → nodes.getD slot [] =
      forsNode pub tree leaf column level slot (bytesAt s (4096 + stride.toNat * slot) stride.toNat)) :
    let result := forsLevel s base width stride index
    Row result 4096 width.toNat nodes ∧
      ParentFrame s result (4096 + 18 * index.toNat) (4096 + 18 * width.toNat) := by
  rw [forsLevel]
  split
  · rename_i more
    have bound := UInt32.lt_iff_toNat_lt.mp more
    let src := 4096 + stride * index
    let dst := 4096 + 18 * index
    let mid := hashAt (copy (put32 s 736 (base + index)) src 740 stride) 700 (40 + stride) dst
    have read : src.toNat = 4096 + stride.toNat * index.toNat := by
      simp only [src, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
      rcases step with same | same <;> rw [same] <;> omega
    have write : dst.toNat = 4096 + 18 * index.toNat := by
      simp only [dst, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have number : (base + index).toNat = column * 2 ^ (A - level) + index.toNat := by
      rw [UInt32.toNat_add, ← origin]; omega
    have range : 4096 ≤ src.toNat ∧ src.toNat + stride.toNat ≤ arena := by
      unfold arena; rw [read]; rcases step with same | same <;> rw [same] <;> constructor <;> omega
    obtain ⟨value, frame⟩ := fors_step s src dst stride (base + index) pub tree leaf column level
      index.toNat range.1 (by omega) (by omega) range.2 (by unfold arena; omega) number header
    have tag : bytesAt mid 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf level :=
      (bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)).trans header
    have next : Row mid 4096 (index + 1).toNat nodes := by
      rw [inc]
      apply front.extend
      · rw [← write, value, read, pending _ (by omega) bound]
      · intro pos left right; exact frame pos (by omega) (by omega) (by omega)
    have later (slot : Nat) (left : (index + 1).toNat ≤ slot) (right : slot < width.toNat) :
        nodes.getD slot [] = forsNode pub tree leaf column level slot
          (bytesAt mid (4096 + stride.toNat * slot) stride.toNat) := by
      rw [pending slot (by omega) right]
      apply congrArg
      symm
      apply bytesAt_congr
      intro pos start stop
      have after : dst.toNat + 18 ≤ pos := by
        rcases step with same | same <;> rw [same] at start <;> omega
      exact frame pos (by omega) (by omega) (.inr after)
    obtain ⟨result, rest⟩ := fors_level mid base width stride (index + 1) pub tree leaf column level
      nodes origin small size step (UInt32.le_iff_toNat_le.mpr (by omega)) tag next later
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
open LeanKey.Spec (Uniform merkle_level th_length)
open LeanKey.Spec.Correct (merkle_succ getD_map_zipIdx)

def forsLeaves (pub : Bytes) (tree leaf column : Nat) (keys : List Bytes) :=
  keys.zipIdx.map fun item => forsNode pub tree leaf column 0 item.2 item.1

theorem fors_leaves (s : Buf) (column : UInt32) (pub : Bytes) (tree leaf : Nat)
    (keys : List Bytes) (small : column.toNat < 16) (count : keys.length = 1024)
    (header : bytesAt s 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf 0)
    (secrets : Row s 4096 1024 keys) :
    let result := forsLevel s (column * 1024) 1024 18 0
    Row result 4096 1024 (forsLeaves pub tree leaf column.toNat keys) ∧
      ParentFrame s result 4096 22528 := by
  have origin : (column * 1024).toNat = column.toNat * 2 ^ (A - 0) := by
    rw [UInt32.toNat_mul, Nat.mod_eq_of_lt]
    · rfl
    · simp; omega
  apply fors_level s (column * 1024) 1024 18 0 pub tree leaf column.toNat 0 _ origin
    (by rw [origin]; change column.toNat * 1024 ≤ 16384; omega)
    (by decide) (by decide) (by decide) header (fun _ bad => by simp at bad)
  intro slot _ bound
  rw [forsLeaves, getD_map_zipIdx _ _ [] _ _ slot (by rw [count]; exact bound), Nat.zero_add,
    ← secrets slot bound]
  rfl

theorem fors_parents (s : Buf) (column width : UInt32) (pub : Bytes) (tree leaf level : Nat)
    (bottom : List Bytes) (small : column.toNat < 16) (depth : level < A)
    (wide : width.toNat = 2 ^ (A - (level + 1))) (size : bottom.length = 2 ^ A)
    (uniform : Uniform N bottom)
    (header : bytesAt s 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf (level + 1))
    (current : Row s 4096 (2 * width.toNat)
      ((merkle (forsNode pub tree leaf column.toNat) A bottom).getD level [])) :
    let result := forsLevel s (column * width) width 36 0
    Row result 4096 width.toNat
      ((merkle (forsNode pub tree leaf column.toNat) A bottom).getD (level + 1) []) ∧
      ParentFrame s result 4096 (4096 + 18 * width.toNat) := by
  let node := forsNode pub tree leaf column.toNat
  have limited : width.toNat ≤ 1024 := by
    rw [wide]; exact Nat.pow_le_pow_right (by decide) (show A - (level + 1) ≤ 10 by unfold A; omega)
  have cap : column.toNat * width.toNat ≤ 16384 := Nat.mul_le_mul (by omega : column.toNat ≤ 16) limited
  have origin : (column * width).toNat = column.toNat * 2 ^ (A - (level + 1)) := by
    rw [UInt32.toNat_mul, Nat.mod_eq_of_lt (by omega), ← wide]
  have length := (merkle_level node (fun _ _ _ => th_length _ _ _) A bottom uniform level (by omega)).1
  have split : 2 ^ A = 2 ^ level * (2 * width.toNat) := by
    rw [wide, ← Nat.pow_succ', ← Nat.pow_add, show level + (A - (level + 1) + 1) = A by omega]
  rw [size, split, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at length
  apply fors_level s (column * width) width 36 0 pub tree leaf column.toNat (level + 1) _ origin
    (by rw [origin, ← wide]; exact cap) limited (by decide) (by simp) header (fun _ bad => by simp at bad)
  intro slot _ bound
  rw [merkle_succ node bottom A level depth slot (by rw [length]; omega)]
  simp only [UInt32.reduceToNat]
  rw [show 36 = 18 + 18 by rfl, bytesAt_add,
    show 4096 + (18 + 18) * slot + 18 = 4096 + 18 * (2 * slot + 1) by omega,
    show 4096 + (18 + 18) * slot = 4096 + 18 * (2 * slot) by omega,
    current _ (by omega), current _ (by omega)]

def ForsFrame (s result : Buf) (column start stop : Nat) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 732 ∨ 776 ≤ pos) → (pos < 4096 ∨ 22528 ≤ pos) →
    (pos < 22528 + 18 * column ∨ 22528 + 18 * column + 18 ≤ pos) →
    (pos < start ∨ stop ≤ pos) → at_ result pos = at_ s pos

theorem fors_header (s : Buf) (pub : Bytes) (tree leaf : Nat) (height : UInt32)
    (inc : (height + 1).toNat = height.toNat + 1)
    (header : bytesAt s 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf height.toNat) :
    bytesAt (put32 s 732 (height + 1)) 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf (height.toNat + 1) := by
  have word := put32_writes s 732 (height + 1) (by decide)
  simp only [UInt32.reduceToNat, inc] at word
  rw [show 36 = 32 + 4 by rfl, bytesAt_add, adrsPre, ← List.append_assoc] at header ⊢
  rw [word.out.bytesAt (by decide) (.inl (by decide)), show 700 + 32 = 732 by rfl, word.bytes,
    List.append_inj_left' header (by rw [bytesAt_length, LeanKey.Spec.be_length])]

theorem fors_path (s : Buf) (column selected sigOff height : UInt32) (rest : Nat)
    (pub : Bytes) (tree leaf : Nat) (bottom : List Bytes)
    (small : column.toNat < 16) (valid : selected.toNat < 1024)
    (dest : sigOff.toNat = 23018 + 198 * column.toNat) (depth : height.toNat + rest = 10)
    (size : bottom.length = 2 ^ A) (uniform : Uniform N bottom)
    (header : bytesAt s 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf height.toNat)
    (current : Row s 4096 (2 ^ rest)
      ((merkle (forsNode pub tree leaf column.toNat) A bottom).getD height.toNat [])) :
    let levels := merkle (forsNode pub tree leaf column.toNat) A bottom
    let result := forsPath s column selected sigOff height
    let start := sigOff.toNat + 18 * (height.toNat + 1)
    bytesAt result start (18 * rest) = ((List.range' height.toNat rest).map fun level =>
      (levels.getD level []).getD ((selected.toNat / 2 ^ level).xor 1) []).flatten ∧
    bytesAt result (22528 + 18 * column.toNat) 18 = (levels.getD A []).getD 0 [] ∧
    ForsFrame s result column.toNat start (sigOff.toNat + 198) := by
  induction rest generalizing s height with
  | zero =>
    have done : ¬ height < 10 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have out : (22528 + 18 * column).toNat = 22528 + 18 * column.toNat := by
      simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have saved := copy_spec s 4096 (22528 + 18 * column) 18 (by decide)
      (by unfold arena; rw [out]; simp; omega) (.inl (by rw [out]; simp; omega))
    simp only [UInt32.reduceToNat, out] at saved
    rw [forsPath, dite_eq_right done]
    refine ⟨by simp [bytesAt], ?_, fun pos _ _ _ apart _ => saved.frame pos apart⟩
    have root := current 0 (by decide)
    rw [show height.toNat = A by unfold A; omega] at root
    exact saved.bytes.trans root
  | succ rest prior =>
    have more : height < 10 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have inc : (height + 1).toNat = height.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    let sibling := (selected >>> height) ^^^ 1
    let width := (512 : UInt32) >>> height
    let src := 4096 + 18 * sibling
    let dst := sigOff + 18 * (height + 1)
    let copied := copy s src dst 18
    let tagged := put32 copied 732 (height + 1)
    let mid := forsLevel tagged (column * width) width 36 0
    have shift (value : UInt32) : (value >>> height).toNat = value.toNat / 2 ^ height.toNat := by
      rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    have wide : width.toNat = 2 ^ rest := by
      rw [shift, show (512 : UInt32).toNat = 2 ^ height.toNat * 2 ^ rest by
        rw [← Nat.pow_add, show height.toNat + rest = 9 by omega]; rfl,
        Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have widthBound : width.toNat ≤ 512 := by rw [shift]; exact Nat.div_le_self _ _
    have index : sibling.toNat = (selected.toNat / 2 ^ height.toNat).xor 1 := by
      rw [UInt32.toNat_xor, shift]; rfl
    have bound : sibling.toNat < 2 ^ (rest + 1) := by
      rw [index]; apply Nat.xor_lt_two_pow
      · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
          show rest + 1 + height.toNat = 10 by omega]; exact valid
      · rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := rest); omega
    have read : src.toNat = 4096 + 18 * sibling.toNat := by
      rw [Nat.pow_succ] at bound
      simp only [src, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have write : dst.toNat = sigOff.toNat + 18 * (height.toNat + 1) := by
      simp only [dst, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat, inc]; omega
    have saved := copy_spec s src dst 18 (by unfold arena; rw [Nat.pow_succ] at bound; simp; omega)
      (by unfold arena; simp; omega) (.inl (by rw [Nat.pow_succ] at bound; simp; omega))
    simp only [UInt32.reduceToNat, read, write] at saved
    have word := put32_writes copied 732 (height + 1) (by decide)
    simp only [UInt32.reduceToNat] at word
    have tag := fors_header copied pub tree leaf height inc
      ((saved.out.bytesAt (by decide) (.inl (by omega))).trans header)
    have row : Row tagged 4096 (2 * width.toNat)
        ((merkle (forsNode pub tree leaf column.toNat) A bottom).getD height.toNat []) := by
      intro slot limit
      apply Eq.trans _ (current slot (by rw [Nat.pow_succ]; omega))
      apply bytesAt_congr
      intro pos left right
      exact (word.frame pos (by omega)).trans (saved.frame pos (by omega))
    obtain ⟨built, frame⟩ := fors_parents tagged column width pub tree leaf height.toNat bottom small
      (by unfold A; omega) (by rw [wide, show A - (height.toNat + 1) = rest by unfold A; omega])
      size uniform tag row
    have next : bytesAt mid 700 36 = pub ++ adrsPre 0 tree FORS_TREE leaf (height + 1).toNat := by
      rw [inc]; exact (bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)).trans tag
    rw [wide, ← inc] at built
    obtain ⟨tail, root, later⟩ := prior mid (height + 1) (by omega) next built
    rw [forsPath, dite_eq_left more]
    refine ⟨?_, root, ?_⟩
    · have kept : bytesAt (forsPath mid column selected sigOff (height + 1))
          (sigOff.toNat + 18 * (height.toNat + 1)) 18 = bytesAt copied (sigOff.toNat + 18 * (height.toNat + 1)) 18 := by
        apply bytesAt_congr
        intro pos left right
        exact (later pos (by omega) (by omega) (by omega) (by omega) (by omega)).trans
          ((frame pos (by omega) (by omega) (by omega)).trans (word.frame pos (by omega)))
      rw [inc] at tail
      dsimp only
      rw [show 18 * (rest + 1) = 18 + 18 * rest by omega, bytesAt_add, kept, saved.bytes,
        current _ bound, index, List.range'_succ, List.map_cons, List.flatten_cons,
        show sigOff.toNat + 18 * (height.toNat + 1) + 18 = sigOff.toNat + 18 * (height.toNat + 1 + 1) by omega, tail]
    · intro pos min scratch work rootFree outside
      exact (later pos min scratch work rootFree (by omega)).trans ((frame pos min (by omega) (by omega)).trans
        ((word.frame pos (by omega)).trans (saved.frame pos (by omega))))

end Spec.Fast
