import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.PackBlock

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def lower : List Assignment := [
  ⟨12, .reload 16⟩, ⟨12, .binary true .xor 12 15⟩, ⟨12, .binary false .sltu 0 12⟩,
  ⟨12, .addi 0xffffffff⟩, ⟨12, .binary true .and 12 14⟩, ⟨13, .reload 8⟩,
  ⟨12, .binary true .xor 12 13⟩, ⟨12, .immediate .and 12 255⟩, ⟨12, .shift true 8⟩,
  ⟨11, .binary true .or 11 12⟩, ⟨12, .binary false .xor 26 15⟩, ⟨12, .binary false .sltu 0 12⟩,
  ⟨12, .addi 0xffffffff⟩, ⟨12, .binary true .and 12 14⟩, ⟨13, .reload 12⟩,
  ⟨12, .binary true .xor 12 13⟩, ⟨12, .immediate .and 12 255⟩, ⟨12, .shift true 16⟩,
  ⟨13, .binary false .xor 18 15⟩, ⟨13, .binary false .sltu 0 13⟩, ⟨13, .addi 0xffffffff⟩,
  ⟨13, .binary true .and 13 14⟩, ⟨13, .binary true .xor 13 8⟩, ⟨13, .shift true 24⟩,
  ⟨12, .binary true .or 12 13⟩, ⟨26, .binary false .or 12 11⟩]

def upper : List Assignment := [
  ⟨11, .binary false .xor 23 15⟩, ⟨11, .binary false .sltu 0 11⟩, ⟨11, .addi 0xffffffff⟩,
  ⟨11, .binary true .and 11 14⟩, ⟨12, .reload 4⟩, ⟨11, .binary true .xor 11 12⟩,
  ⟨11, .immediate .and 11 255⟩, ⟨12, .binary false .xor 19 15⟩, ⟨12, .binary false .sltu 0 12⟩,
  ⟨12, .addi 0xffffffff⟩, ⟨12, .binary true .and 12 14⟩, ⟨12, .binary true .xor 12 9⟩,
  ⟨12, .immediate .and 12 255⟩, ⟨12, .shift true 8⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨12, .binary false .xor 24 15⟩, ⟨12, .binary false .sltu 0 12⟩, ⟨12, .addi 0xffffffff⟩,
  ⟨12, .binary true .and 12 14⟩, ⟨12, .binary false .xor 16 12⟩, ⟨12, .immediate .and 12 255⟩,
  ⟨12, .shift true 16⟩, ⟨8, .binary false .or 12 11⟩]

def last : List Assignment := [
  ⟨11, .binary false .xor 20 15⟩, ⟨11, .binary false .sltu 0 11⟩, ⟨11, .addi 0xffffffff⟩,
  ⟨11, .binary true .and 11 14⟩, ⟨12, .reload 112⟩, ⟨12, .addWord 12 0xffffff79⟩,
  ⟨12, .immediate .sltu 12 1⟩, ⟨12, .shift true 7⟩, ⟨10, .binary true .xor 10 12⟩,
  ⟨10, .binary true .xor 10 11⟩, ⟨25, .reload 116⟩, ⟨21, .reload 20⟩]

def block := lower ++ upper ++ last
def Code (fetch : Fetch) := check fetch 0x600644ac block = true
instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : Permits allowed (regs 2) block) :
    RV32Memory.run fetch allowed 61 ⟨⟨0x600644ac, regs⟩, data⟩ =
      some ⟨⟨0x60064554, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) (block := block) (pc := 0x600644ac) code access data
  rw [show finish 0x600644ac block = 0x60064554 by decide +kernel] at ran
  exact ran

end LeanKey.Machine.PackBlock

#print axioms LeanKey.Machine.PackBlock.run
#print axioms LeanNative.RV32Block.validate
