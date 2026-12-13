import verification.RV32LeavesEntry
import verification.RV32LeavesBack
import verification.RV32LeafHashCall

set_option autoImplicit false

namespace LeanKey.Machine.LeafIndex

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def offset (index : UInt32) := 28648 + 18 * index

theorem bounds {index : UInt32} (active : index < 1024) :
    (offset index).toNat = 28648 + 18 * index.toNat ∧ 28648 ≤ (offset index).toNat ∧
    (offset index).toNat + 18 ≤ 47080 := by
  change index.toNat < 1024 at active
  simp only [offset, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
  have limit := Nat.mul_le_mul_left 18 (Nat.le_of_lt_succ active : index.toNat ≤ 1023)
  have high := Nat.add_le_add_left limit 28648
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt limit (by decide : 18 * 1023 < 2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt high (by decide : 28648 + 18 * 1023 < 2 ^ 32))]
  exact ⟨rfl, Nat.le_add_right .., Nat.add_le_add_right high 18⟩

def dst (index : UInt32) (active : index < 1024) : Region :=
  Region.mk' (offset index) 18 (Nat.le_trans (by decide) (bounds active).2.1)
    (Nat.le_trans (bounds active).2.2 (by decide))

theorem hash (buf : Buf) {index : UInt32} (active : index < 1024) :
    hashAt buf 3200 688 (offset index) =
      sponge 1 (Region.mk' 3200 688 (by decide) (by decide)) (dst index active) buf := by
  obtain ⟨_, lo, hi⟩ := bounds active
  have fits : offset index ≤ 65536 := by change (offset index).toNat ≤ 65536; omega
  have size : 18 ≤ 65536 - offset index := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ fits]
    change 18 ≤ 65536 - (offset index).toNat; omega
  rw [hashAt, hashWork, dite_eq_left ⟨by decide, by decide, by decide,
    show 400 ≤ offset index from Nat.le_trans (by decide) lo, fits, size⟩]
  rfl

theorem guard {index : UInt32} (active : index < 1024) :
    (0xffff01a1 : UInt32) ≤ 0xffff0011 + offset index := by
  obtain ⟨_, lo, hi⟩ := bounds active
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
  simp only [UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

structure Live (index : UInt32) (live : Frame.Regs) : Prop where
  stack : live 2 = 0x611fff80
  ptr : live 9 = Wipe.base
  count : live 18 = 1024
  tree : live 19 = 0
  layer : live 20 = 2
  dst : live 21 = offset index
  seeds : live 22 = 3240
  chunk : live 23 = 3200
  leaf : live 25 = index
  base : live 26 = Wipe.base + 2047
  limit : live 27 = 0xffff01a1

theorem restored {index : UInt32} {before after : Frame.Regs} (prior : Live index before)
    (stack : after 2 = before 2) (abi : SpongeReturn.Restored after before) : Live index after := by
  obtain ⟨_, _, ptr, count, tree, layer, dst, seeds, chunk, _, leaf, base, limit⟩ := abi
  exact ⟨stack.trans prior.stack, ptr.trans prior.ptr, count.trans prior.count, tree.trans prior.tree,
    layer.trans prior.layer, dst.trans prior.dst, seeds.trans prior.seeds, chunk.trans prior.chunk,
    leaf.trans prior.leaf, base.trans prior.base, limit.trans prior.limit⟩

theorem next {index : UInt32} {live : Frame.Regs} (prior : Live index live) :
    Live (index + 1) (LeavesBack.registers live) := by
  refine ⟨prior.stack, prior.ptr, prior.count, prior.tree, prior.layer, ?_, prior.seeds, prior.chunk,
    congrArg (· + 1) prior.leaf, prior.base, prior.limit⟩
  change live 21 + 18 = _
  rw [prior.dst, offset, offset, UInt32.mul_add, UInt32.mul_one, UInt32.add_assoc]

def Above (before after : RV32Memory.Bytes) := ∀ addr, 0x611fff80 ≤ addr → after addr = before addr

theorem Above.trans {first mid last} (left : Above first mid) (right : Above mid last) : Above first last :=
  fun addr high => (right addr high).trans (left addr high)

structure Ready (index : UInt32) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x60069e92
  arena : mid.cpu.regs 10 = Wipe.base
  live : Live index mid.cpu.regs
  rep : Frame.Represents mid.data buf
  slot : RV32Word.load mid.data (0x611fff80 + 8) = 0xffff0011

theorem slot {before after : RV32Memory.Bytes} (same : Above before after) :
    RV32Word.load after (0x611fff80 + 8) = RV32Word.load before (0x611fff80 + 8) := by
  apply RV32Word.load_congr <;> apply same <;> decide

end LeanKey.Machine.LeafIndex

#print axioms LeanKey.Machine.LeafIndex.bounds
#print axioms LeanKey.Machine.LeafIndex.hash
#print axioms LeanKey.Machine.LeafIndex.guard
#print axioms LeanKey.Machine.LeafIndex.restored
#print axioms LeanKey.Machine.LeafIndex.next
#print axioms LeanKey.Machine.LeafIndex.Above.trans
#print axioms LeanKey.Machine.LeafIndex.slot
