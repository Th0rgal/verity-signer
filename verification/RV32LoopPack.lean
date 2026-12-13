import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.LoopPack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def lower : List Assignment := [
  ⟨11, .binary false .add 8 27⟩, ⟨12, .addWord 11 8⟩, ⟨12, .binary false .sltu 0 12⟩,
  ⟨12, .addi 0xffffffff⟩, ⟨15, .reload 48⟩, ⟨12, .binary true .and 12 15⟩,
  ⟨13, .reload 56⟩, ⟨12, .binary true .xor 12 13⟩, ⟨12, .immediate .and 12 255⟩,
  ⟨13, .addWord 11 9⟩, ⟨13, .binary false .sltu 0 13⟩, ⟨13, .addi 0xffffffff⟩,
  ⟨13, .binary true .and 13 15⟩, ⟨14, .reload 72⟩, ⟨13, .binary true .xor 13 14⟩,
  ⟨13, .immediate .and 13 255⟩, ⟨13, .shift true 8⟩, ⟨12, .binary true .or 12 13⟩,
  ⟨13, .addWord 11 10⟩, ⟨13, .binary false .sltu 0 13⟩, ⟨13, .addi 0xffffffff⟩,
  ⟨13, .binary true .and 13 15⟩, ⟨14, .reload 68⟩, ⟨13, .binary true .xor 13 14⟩,
  ⟨13, .immediate .and 13 255⟩, ⟨13, .shift true 16⟩, ⟨14, .addWord 11 11⟩,
  ⟨14, .binary false .sltu 0 14⟩, ⟨14, .addi 0xffffffff⟩, ⟨14, .binary true .and 14 15⟩,
  ⟨9, .reload 64⟩, ⟨14, .binary true .xor 14 9⟩, ⟨14, .shift true 24⟩,
  ⟨13, .binary true .or 13 14⟩, ⟨25, .binary false .or 13 12⟩]

def upper : List Assignment := [
  ⟨12, .addWord 11 12⟩, ⟨12, .binary false .sltu 0 12⟩, ⟨12, .addi 0xffffffff⟩,
  ⟨12, .binary true .and 12 15⟩, ⟨13, .reload 60⟩, ⟨12, .binary true .xor 12 13⟩,
  ⟨12, .immediate .and 12 255⟩, ⟨13, .addWord 11 13⟩, ⟨13, .binary false .sltu 0 13⟩,
  ⟨13, .addi 0xffffffff⟩, ⟨13, .binary true .and 13 15⟩, ⟨13, .binary false .xor 16 13⟩,
  ⟨13, .immediate .and 13 255⟩, ⟨13, .shift true 8⟩, ⟨12, .binary true .or 12 13⟩,
  ⟨13, .addWord 11 14⟩, ⟨13, .binary false .sltu 0 13⟩, ⟨13, .addi 0xffffffff⟩,
  ⟨13, .binary true .and 13 15⟩, ⟨13, .binary false .xor 26 13⟩, ⟨13, .immediate .and 13 255⟩,
  ⟨13, .shift true 16⟩, ⟨14, .binary true .add 0 8⟩, ⟨8, .binary false .or 13 12⟩]

def last : List Assignment := [
  ⟨11, .addi 15⟩, ⟨11, .binary false .sltu 0 11⟩, ⟨11, .addi 0xffffffff⟩,
  ⟨11, .binary true .and 11 15⟩, ⟨12, .binary false .xor 14 20⟩, ⟨12, .immediate .sltu 12 1⟩,
  ⟨12, .shift true 7⟩, ⟨10, .binary true .xor 10 12⟩, ⟨10, .binary true .xor 10 11⟩]

def block := lower ++ upper ++ last
def Code (fetch : Fetch) := check fetch 0x6006479c block = true
instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : Permits allowed (regs 2) block) :
    RV32Memory.run fetch allowed 68 ⟨⟨0x6006479c, regs⟩, data⟩ =
      some ⟨⟨0x6006485c, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) (block := block) (pc := 0x6006479c) code access data
  rw [show finish 0x6006479c block = 0x6006485c by decide +kernel] at ran
  exact ran

end LeanKey.Machine.LoopPack

#print axioms LeanKey.Machine.LoopPack.run
#print axioms LeanNative.RV32Block.validate
