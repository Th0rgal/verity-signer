import LeanNative.Semantics.RV32Leaf

set_option autoImplicit false

namespace LeanKey.Machine.XorIndex

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x60064138

def image : List UInt8 := [0x8e, 0x0d, 0x33, 0x85, 0xb4, 0x01]

def indexed (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  let offset := regs 27 <<< 3
  if r = 10 then regs 9 + offset else if r = 27 then offset else regs r

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Reg → UInt32) :
    RV32Leaf.run fetch 2 ⟨entry, regs⟩ = some ⟨0x6006413e, indexed regs⟩ := by
  simp only [Loaded, entry, image, UInt32.reduceAdd] at loaded
  rw [run_next (inst := .cshift true 27 3) (by
    change fetchInst fetch 0x60064138 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [run_next (inst := .alu .add 10 9 27) (by
    change fetchInst fetch 0x6006413a = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write, entry]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  simp [indexed, zero]
  rfl

theorem arithmetic (regs : Reg → UInt32) (active : regs 27 ≤ 16) :
    (indexed regs 27).toNat = (regs 27).toNat * 8 ∧
    indexed regs 10 = regs 9 + UInt32.ofNat ((regs 27).toNat * 8) := by
  have bound : (regs 27).toNat ≤ 16 := active
  have offset : (regs 27 <<< 3).toNat = (regs 27).toNat * 8 := by
    rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (regs 27).toNat * 8 % 4294967296 = _
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · exact offset
  · change regs 9 + (regs 27 <<< 3) = _
    rw [← offset, UInt32.ofNat_toNat]

end LeanKey.Machine.XorIndex

#print axioms LeanKey.Machine.XorIndex.run
#print axioms LeanKey.Machine.XorIndex.arithmetic
