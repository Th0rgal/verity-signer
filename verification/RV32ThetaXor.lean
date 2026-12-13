import verification.RV32LaneXor

set_option autoImplicit false

namespace LeanKey.Machine.ThetaXor

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block
open LaneXor (pair pair_xor)

def block : List Assignment := [
  ⟨11, .reloadWord 364⟩, ⟨13, .reloadWord 356⟩, ⟨11, .binary true .xor 11 13⟩,
  ⟨13, .reloadWord 368⟩, ⟨14, .reloadWord 360⟩, ⟨13, .binary true .xor 13 14⟩,
  ⟨14, .reloadWord 348⟩, ⟨15, .reloadWord 340⟩, ⟨14, .binary true .xor 14 15⟩,
  ⟨11, .binary true .xor 11 14⟩, ⟨14, .reloadWord 352⟩, ⟨15, .reloadWord 344⟩,
  ⟨14, .binary true .xor 14 15⟩, ⟨13, .binary true .xor 13 14⟩, ⟨14, .reloadWord 332⟩,
  ⟨15, .reloadWord 324⟩, ⟨14, .binary true .xor 14 15⟩, ⟨11, .binary true .xor 11 14⟩,
  ⟨14, .reloadWord 336⟩, ⟨15, .reloadWord 328⟩, ⟨14, .binary true .xor 14 15⟩,
  ⟨13, .binary true .xor 13 14⟩, ⟨9, .binary false .xor 13 10⟩, ⟨8, .binary false .xor 11 12⟩,
  ⟨19, .shiftWord false 8 8⟩, ⟨20, .shiftWord false 9 8⟩, ⟨21, .shiftWord false 8 16⟩,
  ⟨22, .shiftWord false 9 16⟩, ⟨18, .shiftWord false 8 24⟩, ⟨23, .shiftWord false 9 24⟩]

def Code (fetch : Fetch) := check fetch 0x60062d74 block = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem access {allowed : RV32Memory.Writable} {regs : Reg → UInt32}
    (slots : ∀ i : Fin 108, RV32Memory.wordAllowed allowed (regs 2 + UInt32.ofNat (4 * i.val)) = true) :
    Permits allowed (regs 2) block := by
  simp only [block, Permits, true_and, and_true]
  exact ⟨slots 91, slots 89, slots 92, slots 90, slots 87, slots 85,
    slots 88, slots 86, slots 83, slots 81, slots 84, slots 82⟩

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (permits : Permits allowed (regs 2) block) :
    RV32Memory.run fetch allowed 30 ⟨⟨0x60062d74, regs⟩, data⟩ =
      some ⟨⟨0x60062dd8, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) (block := block) (pc := 0x60062d74) code permits data
  rw [show finish 0x60062d74 block = 0x60062dd8 by decide +kernel] at ran
  exact ran

theorem preserved (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    result regs data 2 = regs 2 ∧ result regs data 24 = regs 24 := ⟨rfl, rfl⟩

theorem value (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    let word := fun off => RV32Word.load data (regs 2 + off)
    let final := result regs data
    pair (final 9) (final 8) =
      pair (word 368) (word 364) ^^^
        (pair (word 360) (word 356) ^^^ pair (word 352) (word 348) ^^^
         pair (word 344) (word 340) ^^^ pair (word 336) (word 332) ^^^ pair (word 328) (word 324)) ^^^
        pair (regs 10) (regs 12) := by
  let word := fun off => RV32Word.load data (regs 2 + off)
  change pair
    (((word 368 ^^^ word 360) ^^^ (word 352 ^^^ word 344) ^^^ (word 336 ^^^ word 328)) ^^^ regs 10)
    (((word 364 ^^^ word 356) ^^^ (word 348 ^^^ word 340) ^^^ (word 332 ^^^ word 324)) ^^^ regs 12) = _
  simp only [pair_xor, UInt64.xor_assoc, word]

end LeanKey.Machine.ThetaXor

#print axioms LeanKey.Machine.ThetaXor.access
#print axioms LeanKey.Machine.ThetaXor.run
#print axioms LeanKey.Machine.ThetaXor.preserved
#print axioms LeanKey.Machine.ThetaXor.value
