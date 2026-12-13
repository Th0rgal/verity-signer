import verification.RV32LevelsEntry

set_option autoImplicit false

namespace LeanKey.Machine.LevelRange

open LeanKey.Fast

def width (level : Fin 11) : UInt32 := 1024 >>> level.val.toUInt32

def base (level : Fin 11) : UInt32 := 65512 - 36 * width level

def count (level : Fin 11) := width level >>> 1

def src (level : Fin 11) (index : UInt32) := base level + 36 * index

def dst (level : Fin 11) (index : UInt32) := base level + 36 * count level + 18 * index

theorem step : ∀ level : Fin 11, level.val < 10 →
    0 < count level ∧ count level = width (level + 1) ∧
    base level + 18 * width level = base (level + 1) ∧
    base level + 36 * count level = base (level + 1) ∧
    level.val.toUInt32 + 1 = (level + 1).val.toUInt32 ∧ (level + 1).val = level.val + 1 := by
  decide +kernel

theorem shape : ∀ level : Fin 11, level.val < 10 →
    28648 ≤ (base level).toNat ∧ (count level).toNat ≤ 512 ∧
    (base level).toNat + 54 * (count level).toNat ≤ 65494 := by
  decide +kernel

theorem bounds {level : Fin 11} (active : level.val < 10) {index : UInt32} (inside : index < count level) :
    28648 ≤ (src level index).toNat ∧ (src level index).toNat + 36 ≤ (base (level + 1)).toNat ∧
    (base (level + 1)).toNat ≤ (dst level index).toNat ∧ (dst level index).toNat + 18 ≤ 65494 := by
  obtain ⟨lo, maxCount, endBound⟩ := shape level active
  change index.toNat < (count level).toNat at inside
  have next := (step level active).2.2.2.1
  rw [src, dst, ← next]
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : 36 * index.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 18 * index.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 36 * (count level).toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (base level).toNat + 36 * index.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (base level).toNat + 36 * (count level).toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem guards {level : Fin 11} (active : level.val < 10) {index : UInt32} (inside : index < count level) :
    src level index ≤ 65500 ∧ 0xffff01a1 ≤ dst level index + 0xffff0011 := by
  obtain ⟨lo, left, right, hi⟩ := bounds active inside
  simp only [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

theorem root : base 10 = 65476 ∧ width 10 = 1 ∧ base 0 = 28648 ∧ width 0 = 1024 := by decide

end LeanKey.Machine.LevelRange

#print axioms LeanKey.Machine.LevelRange.step
#print axioms LeanKey.Machine.LevelRange.shape
#print axioms LeanKey.Machine.LevelRange.bounds
#print axioms LeanKey.Machine.LevelRange.guards
#print axioms LeanKey.Machine.LevelRange.root
