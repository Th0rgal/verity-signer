import Spec.Fast.Address
import Spec.Correct.Merkle
import LeanKey.Fast.Signer

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes)

def Row (s : Buf) (base width : Nat) (nodes : List Bytes) : Prop :=
  ∀ index, index < width → bytesAt s (base + 18 * index) 18 = nodes.getD index []

def Packed (s : Buf) (levels : List (List Bytes)) (base level : Nat) : Nat → Prop
  | 0 => Row s base 1 (levels.getD level [])
  | rest + 1 => Row s base (2 ^ (rest + 1)) (levels.getD level []) ∧
      Packed s levels (base + 18 * 2 ^ (rest + 1)) (level + 1) rest

theorem Packed.transfer {s mid : Buf} {levels base level rest}
    (packed : Packed s levels base level rest)
    (same : ∀ pos, base ≤ pos → pos < base + 36 * 2 ^ rest → at_ mid pos = at_ s pos) :
    Packed mid levels base level rest := by
  induction rest generalizing base level with
  | zero =>
    rw [Packed] at packed ⊢
    intro index small
    exact (bytesAt_congr (fun pos left right => same pos (by omega) (by omega))).trans (packed index small)
  | succ rest prior =>
    rw [Packed] at packed ⊢
    rw [Nat.pow_succ] at same
    constructor
    · intro index small
      rw [Nat.pow_succ] at small
      exact (bytesAt_congr (fun pos left right => same pos (by omega) (by omega))).trans
        (packed.1 index (by rwa [Nat.pow_succ]))
    · apply prior packed.2
      rw [Nat.pow_succ]
      intro pos left right; exact same pos (by omega) (by omega)

theorem path_loop (s : Buf) (levels : List (List Bytes)) (original rest : Nat)
    (base width leaf dst height level : UInt32)
    (count : level.toNat + rest = height.toNat) (wide : width.toNat = 2 ^ rest)
    (shift : leaf.toNat = original / 2 ^ level.toNat) (valid : leaf < width)
    (packed : Packed s levels base.toNat level.toNat rest)
    (fits : base.toNat + 36 * width.toNat ≤ arena) (space : dst.toNat + 18 * rest ≤ arena)
    (apart : dst.toNat + 18 * rest ≤ base.toNat ∨ base.toNat + 36 * width.toNat ≤ dst.toNat) :
    Writes s (pathF s base width leaf dst height level) dst.toNat (18 * rest)
      (((List.range' level.toNat rest).map fun pos =>
        (levels.getD pos []).getD ((original / 2 ^ pos).xor 1) []).flatten) := by
  induction rest generalizing s base width leaf dst level with
  | zero =>
    rw [pathF, dite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)]
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ rest prior =>
    have more : level < height := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have small := UInt32.lt_iff_toNat_lt.mp valid
    have sibling : (leaf ^^^ 1).toNat < 2 ^ (rest + 1) := by
      rw [UInt32.toNat_xor]
      exact Nat.xor_lt_two_pow (by omega) (by simp)
    unfold arena at fits space
    have src : (base + 18 * (leaf ^^^ 1)).toNat = base.toNat + 18 * (leaf ^^^ 1).toNat := by
      simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have next : (base + 18 * width).toNat = base.toNat + 18 * width.toNat := by
      simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have advance : (dst + 18).toNat = dst.toNat + 18 := by rw [UInt32.toNat_add]; simp; omega
    have inc : (level + 1).toNat = level.toNat + 1 := by
      have := height.toNat_lt; rw [UInt32.toNat_add]; simp; omega
    have half (value : UInt32) : (value >>> 1).toNat = value.toNat / 2 := by
      rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have copied := copy_spec s (base + 18 * (leaf ^^^ 1)) dst 18
      (by unfold arena; simp only [UInt32.reduceToNat]; omega) (by unfold arena; simp; omega)
      (by simp only [UInt32.reduceToNat]; omega)
    simp only [UInt32.reduceToNat, src] at copied
    rw [Packed] at packed
    have node := packed.1 _ sibling
    rw [node, UInt32.toNat_xor, shift, show (1 : UInt32).toNat = 1 by rfl] at copied
    have reduced : (width >>> 1).toNat = 2 ^ rest := by rw [half, wide, Nat.pow_succ]; omega
    have twice : width.toNat = 2 ^ rest * 2 := by rw [wide, Nat.pow_succ]
    have tail := prior (copy s (base + 18 * (leaf ^^^ 1)) dst 18) (base + 18 * width)
      (width >>> 1) (leaf >>> 1) (dst + 18) (level + 1) (by omega) reduced
      (by rw [half, shift, inc, Nat.div_div_eq_div_mul, Nat.pow_succ])
      (by rw [UInt32.lt_iff_toNat_lt, half, reduced]; omega)
      (by rw [next, wide, inc]; apply packed.2.transfer; intro pos left right
          exact copied.frame pos (by omega))
      (by unfold arena; omega) (by unfold arena; omega) (by omega)
    rw [pathF, dite_eq_left more, List.range'_succ, List.map_cons, List.flatten_cons,
      show 18 * (rest + 1) = 18 + 18 * rest by omega]
    rw [inc] at tail
    exact copied.append tail advance

theorem path_spec (s : Buf) (levels : List (List Bytes)) (base width leaf dst height : UInt32)
    (wide : width.toNat = 2 ^ height.toNat) (valid : leaf < width)
    (packed : Packed s levels base.toNat 0 height.toNat)
    (fits : base.toNat + 36 * width.toNat ≤ arena) (space : dst.toNat + 18 * height.toNat ≤ arena)
    (apart : dst.toNat + 18 * height.toNat ≤ base.toNat ∨ base.toNat + 36 * width.toNat ≤ dst.toNat) :
    Writes s (pathF s base width leaf dst height 0) dst.toNat (18 * height.toNat)
      (LeanKey.Spec.Correct.path levels leaf.toNat height.toNat).flatten := by
  rw [LeanKey.Spec.Correct.path, List.range_eq_range']
  exact path_loop s levels leaf.toNat height.toNat base width leaf dst height 0 (by simp) wide
    (by simp) valid packed fits space apart

end Spec.Fast
