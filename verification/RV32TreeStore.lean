import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.TreeStore

open LeanNative LeanNative.RV32Leaf
open RV32Memory (Bytes Writable put)

def entry : UInt32 := 0x60065d26
def image : List UInt8 := [
  0x93, 0x54, 0x0a, 0x01, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff,
  0xe7, 0x80, 0x60, 0x71, 0xa3, 0x07, 0x04, 0x2c, 0x23, 0x08, 0x04, 0x2c,
  0xa3, 0x08, 0x04, 0x2c, 0x23, 0x09, 0x04, 0x2c, 0xa3, 0x09, 0x04, 0x2c,
  0x23, 0x0a, 0x94, 0x2c, 0x93, 0x54, 0x8a, 0x00, 0x01, 0x45, 0x81, 0x45,
  0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xe0, 0x6e, 0xa3, 0x0a, 0x94, 0x2c,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xe0, 0x6d,
  0x23, 0x0b, 0x44, 0x2d]

def written (data : RV32Memory.Bytes) (tree : UInt32) : RV32Memory.Bytes :=
  let data := put data (Wipe.base + 719) 0
  let data := put data (Wipe.base + 720) 0
  let data := put data (Wipe.base + 721) 0
  let data := put data (Wipe.base + 722) 0
  let data := put data (Wipe.base + 723) 0
  let data := put data (Wipe.base + 724) (tree >>> 16).toUInt8
  let data := put data (Wipe.base + 725) (tree >>> 8).toUInt8
  put data (Wipe.base + 726) tree.toUInt8

local macro "shiftAt " pc:num amt:num " using " bytes:ident : tactic =>
  `(tactic| rw [RV32Memory.reg_next (.srli 9 20 $amt) (by
    change fetchInst _ $pc = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)])

local macro "callAt " pc:num imm:num rest:num " using " fetch:ident bytes:ident runtime:ident : tactic =>
  `(tactic| (have code : BoxCall.Code $fetch $pc 0xffffc000 $imm := by
               unfold BoxCall.Code
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]
               decide +kernel
             simp only [execute, RV32Memory.write, entry, UInt32.reduceAdd]
             rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call $runtime code _) _ _) $rest]))

local macro "storeAt " pc:num src:num off:num " using " bytes:ident ptr:ident permits:ident : tactic =>
  `(tactic| (rw [RV32Memory.store_next ⟨8, $src, $off⟩]
             case notReg =>
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl
             case decoded =>
               change RV32Memory.storeAt _ $pc = _
               simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl
             case permitted =>
               simp [RV32Memory.Store.address, RV32Memory.write, execute, State.read,
                 State.write, Wipe.called, ($ptr)]
               apply $permits <;> decide))

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (ptr : regs 8 = Wipe.base) (permits : Wipe.Permits allowed) :
    ∃ final, RV32Memory.run fetch allowed 34 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60065d72, final⟩, written data (regs 20)⟩ ∧ Preserved regs final ∧ final 8 = Wipe.base := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  shiftAt 0x60065d26 16 using loaded
  callAt 0x60065d2a 0x716 25 using fetch loaded runtime
  storeAt 0x60065d36 0 719 using loaded ptr permits
  storeAt 0x60065d3a 0 720 using loaded ptr permits
  storeAt 0x60065d3e 0 721 using loaded ptr permits
  storeAt 0x60065d42 0 722 using loaded ptr permits
  storeAt 0x60065d46 0 723 using loaded ptr permits
  storeAt 0x60065d4a 9 724 using loaded ptr permits
  shiftAt 0x60065d4e 8 using loaded
  callAt 0x60065d52 0x6ee 10 using fetch loaded runtime
  storeAt 0x60065d5e 9 725 using loaded ptr permits
  callAt 0x60065d62 0x6de 1 using fetch loaded runtime
  storeAt 0x60065d6e 20 726 using loaded ptr permits
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, State.read, State.write,
    Wipe.called, written, ptr]
  refine ⟨_, ⟨rfl, rfl⟩, ?_, ptr⟩
  · provePreserved

end LeanKey.Machine.TreeStore

#print axioms LeanKey.Machine.TreeStore.run
