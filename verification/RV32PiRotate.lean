import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.PiRotate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def block : List Assignment := [
  ⟨12, .binary false .sll 10 27⟩, ⟨13, .shiftWord false 11 1⟩, ⟨14, .immediate .xor 27 0xffffffff⟩,
  ⟨13, .binary false .srl 13 14⟩, ⟨12, .binary true .or 12 13⟩, ⟨11, .binary false .sll 11 27⟩,
  ⟨10, .shift false 1⟩, ⟨10, .binary false .srl 10 14⟩, ⟨8, .binary false .or 11 10⟩,
  ⟨20, .shiftWord false 8 24⟩, ⟨22, .shiftWord false 8 16⟩, ⟨23, .shiftWord false 8 8⟩,
  ⟨27, .shiftWord false 12 24⟩, ⟨9, .shiftWord false 12 16⟩, ⟨19, .shiftWord false 12 8⟩,
  ⟨24, .shift true 3⟩, ⟨25, .reloadWord 376⟩, ⟨24, .binary true .add 24 25⟩]

def Code (fetch : Fetch) := check fetch 0x60062e64 block = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : RV32Memory.wordAllowed allowed (regs 2 + 376) = true) :
    RV32Memory.run fetch allowed 18 ⟨⟨0x60062e64, regs⟩, data⟩ =
      some ⟨⟨0x60062ea4, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) (block := block) (pc := 0x60062e64) code
    (allowed := allowed) (by simp only [block, Permits, true_and, and_true]; exact access) data
  rw [show finish 0x60062e64 block = 0x60062ea4 by decide +kernel] at ran
  exact ran

def half (lo hi amount : UInt32) :=
  (lo <<< (amount &&& 31)) ||| ((hi >>> 1) >>> ((amount ^^^ 0xffffffff) &&& 31))

theorem output (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    let live := result regs data
    let base := RV32Word.load data (regs 2 + 376)
    live 2 = regs 2 ∧ live 18 = regs 18 ∧ live 21 = regs 21 ∧ live 26 = regs 26 ∧
    live 25 = base ∧ live 24 = (regs 24 <<< 3) + base ∧
    live 12 = half (regs 10) (regs 11) (regs 27) ∧ live 8 = half (regs 11) (regs 10) (regs 27) ∧
    live 19 = live 12 >>> 8 ∧ live 9 = live 12 >>> 16 ∧ live 27 = live 12 >>> 24 ∧
    live 23 = live 8 >>> 8 ∧ live 22 = live 8 >>> 16 ∧ live 20 = live 8 >>> 24 := by
  simp [result, block, update, value, Op.eval, half]
  repeat' first | rfl | constructor

end LeanKey.Machine.PiRotate

#print axioms LeanKey.Machine.PiRotate.run
#print axioms LeanKey.Machine.PiRotate.output
