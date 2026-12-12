import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.PutWord

open LeanNative LeanNative.RV32Leaf
open RV32Memory (Bytes Writable put)

inductive Block where
  | leaf | word2 | word3

def entry : Block → UInt32
  | .leaf => 0x60065d82
  | .word2 => 0x60065dce
  | .word3 => 0x60065e1a

def source : Block → Reg
  | .leaf => 23
  | .word2 => 22
  | .word3 => 18

def offset : Block → UInt32
  | .leaf => 728
  | .word2 => 732
  | .word3 => 736

def image : Block → List UInt8
  | .leaf => [
    0x93, 0xd4, 0x8b, 0x01, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff,
    0xe7, 0x80, 0xa0, 0x6b, 0x23, 0x0c, 0x94, 0x2c, 0x93, 0xd4, 0x0b, 0x01,
    0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x6a,
    0xa3, 0x0c, 0x94, 0x2c, 0x93, 0xd4, 0x8b, 0x00, 0x01, 0x45, 0x81, 0x45,
    0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x69, 0x23, 0x0d, 0x94, 0x2c,
    0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x68,
    0xa3, 0x0d, 0x74, 0x2d]
  | .word2 => [
    0x93, 0x54, 0x8b, 0x01, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff,
    0xe7, 0x80, 0xe0, 0x66, 0x23, 0x0e, 0x94, 0x2c, 0x93, 0x54, 0x0b, 0x01,
    0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xa0, 0x65,
    0xa3, 0x0e, 0x94, 0x2c, 0x93, 0x54, 0x8b, 0x00, 0x01, 0x45, 0x81, 0x45,
    0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x64, 0x23, 0x0f, 0x94, 0x2c,
    0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x63,
    0xa3, 0x0f, 0x64, 0x2d]
  | .word3 => [
    0x93, 0x54, 0x89, 0x01, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff,
    0xe7, 0x80, 0x20, 0x62, 0x23, 0x00, 0x94, 0x2e, 0x93, 0x54, 0x09, 0x01,
    0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xe0, 0x60,
    0xa3, 0x00, 0x94, 0x2e, 0x93, 0x54, 0x89, 0x00, 0x01, 0x45, 0x81, 0x45,
    0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xa0, 0x5f, 0x23, 0x01, 0x94, 0x2e,
    0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xa0, 0x5e,
    0xa3, 0x01, 0x24, 0x2f]

def written (data : Bytes) (off value : UInt32) : Bytes :=
  let data := put data (Wipe.base + off) (value >>> 24).toUInt8
  let data := put data (Wipe.base + (off + 1)) (value >>> 16).toUInt8
  let data := put data (Wipe.base + (off + 2)) (value >>> 8).toUInt8
  put data (Wipe.base + (off + 3)) value.toUInt8

local macro "shiftAt " pc:num src:num amt:num " using " bytes:ident : tactic =>
  `(tactic| rw [RV32Memory.reg_next (.srli 9 $src $amt) (by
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

theorem run (block : Block) {fetch : Fetch} (loaded : Loaded fetch (entry block) (image block))
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (ptr : regs 8 = Wipe.base) (permits : Wipe.Permits allowed) :
    ∃ final, RV32Memory.run fetch allowed 39 ⟨⟨entry block, regs⟩, data⟩ =
      some ⟨⟨entry block + 76, final⟩, written data (offset block) (regs (source block))⟩ ∧
      Preserved regs final ∧ final 8 = Wipe.base := by
  cases block <;> simp only [Loaded, image, entry, offset, source, UInt32.reduceAdd] at loaded ⊢
  case leaf =>
    shiftAt 0x60065d82 23 24 using loaded
    callAt 0x60065d86 0x6ba 30 using fetch loaded runtime
    storeAt 0x60065d92 9 728 using loaded ptr permits
    shiftAt 0x60065d96 23 16 using loaded
    callAt 0x60065d9a 0x6a6 20 using fetch loaded runtime
    storeAt 0x60065da6 9 729 using loaded ptr permits
    shiftAt 0x60065daa 23 8 using loaded
    callAt 0x60065dae 0x692 10 using fetch loaded runtime
    storeAt 0x60065dba 9 730 using loaded ptr permits
    callAt 0x60065dbe 0x682 1 using fetch loaded runtime
    storeAt 0x60065dca 23 731 using loaded ptr permits
    simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, State.read, State.write,
      Wipe.called, written, ptr]
    exact ⟨_, ⟨rfl, rfl⟩, by provePreserved, ptr⟩
  case word2 =>
    shiftAt 0x60065dce 22 24 using loaded
    callAt 0x60065dd2 0x66e 30 using fetch loaded runtime
    storeAt 0x60065dde 9 732 using loaded ptr permits
    shiftAt 0x60065de2 22 16 using loaded
    callAt 0x60065de6 0x65a 20 using fetch loaded runtime
    storeAt 0x60065df2 9 733 using loaded ptr permits
    shiftAt 0x60065df6 22 8 using loaded
    callAt 0x60065dfa 0x646 10 using fetch loaded runtime
    storeAt 0x60065e06 9 734 using loaded ptr permits
    callAt 0x60065e0a 0x636 1 using fetch loaded runtime
    storeAt 0x60065e16 22 735 using loaded ptr permits
    simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, State.read, State.write,
      Wipe.called, written, ptr]
    exact ⟨_, ⟨rfl, rfl⟩, by provePreserved, ptr⟩
  case word3 =>
    shiftAt 0x60065e1a 18 24 using loaded
    callAt 0x60065e1e 0x622 30 using fetch loaded runtime
    storeAt 0x60065e2a 9 736 using loaded ptr permits
    shiftAt 0x60065e2e 18 16 using loaded
    callAt 0x60065e32 0x60e 20 using fetch loaded runtime
    storeAt 0x60065e3e 9 737 using loaded ptr permits
    shiftAt 0x60065e42 18 8 using loaded
    callAt 0x60065e46 0x5fa 10 using fetch loaded runtime
    storeAt 0x60065e52 9 738 using loaded ptr permits
    callAt 0x60065e56 0x5ea 1 using fetch loaded runtime
    storeAt 0x60065e62 18 739 using loaded ptr permits
    simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, State.read, State.write,
      Wipe.called, written, ptr]
    exact ⟨_, ⟨rfl, rfl⟩, by provePreserved, ptr⟩

end LeanKey.Machine.PutWord

#print axioms LeanKey.Machine.PutWord.run
