import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.ThetaBlock

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def firstWords : List Assignment := [
  ⟨10, .reloadWord 316⟩, ⟨10, .shift true 8⟩, ⟨11, .reloadWord 320⟩,
  ⟨10, .binary true .or 10 11⟩, ⟨11, .reloadWord 312⟩, ⟨11, .shift true 16⟩,
  ⟨12, .reloadWord 308⟩, ⟨12, .shift true 24⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨10, .binary true .or 10 11⟩, ⟨11, .reloadWord 300⟩, ⟨11, .shift true 8⟩,
  ⟨12, .reloadWord 304⟩, ⟨11, .binary true .or 11 12⟩, ⟨12, .reloadWord 296⟩,
  ⟨12, .shift true 16⟩, ⟨13, .reloadWord 292⟩, ⟨13, .shift true 24⟩,
  ⟨12, .binary true .or 12 13⟩, ⟨11, .binary true .or 11 12⟩, ⟨12, .reloadWord 284⟩,
  ⟨12, .shift true 8⟩, ⟨13, .reloadWord 288⟩, ⟨12, .binary true .or 12 13⟩,
  ⟨13, .reloadWord 280⟩, ⟨13, .shift true 16⟩, ⟨14, .reloadWord 276⟩,
  ⟨14, .shift true 24⟩, ⟨13, .binary true .or 13 14⟩, ⟨12, .binary true .or 12 13⟩,
  ⟨13, .reloadWord 268⟩, ⟨13, .shift true 8⟩, ⟨14, .reloadWord 272⟩,
  ⟨13, .binary true .or 13 14⟩, ⟨14, .reloadWord 264⟩, ⟨14, .shift true 16⟩,
  ⟨15, .reloadWord 260⟩, ⟨15, .shift true 24⟩, ⟨14, .binary true .or 14 15⟩,
  ⟨13, .binary true .or 13 14⟩, ⟨10, .binary true .xor 10 12⟩, ⟨11, .binary true .xor 11 13⟩]

def nextWords : List Assignment := [
  ⟨12, .reload 252⟩, ⟨12, .shift true 8⟩, ⟨13, .reloadWord 256⟩,
  ⟨12, .binary true .or 12 13⟩, ⟨13, .reload 248⟩, ⟨13, .shift true 16⟩,
  ⟨14, .reload 244⟩, ⟨14, .shift true 24⟩, ⟨13, .binary true .or 13 14⟩,
  ⟨12, .binary true .or 12 13⟩, ⟨13, .reload 236⟩, ⟨13, .shift true 8⟩,
  ⟨14, .reload 240⟩, ⟨13, .binary true .or 13 14⟩, ⟨14, .reload 232⟩,
  ⟨14, .shift true 16⟩, ⟨15, .reload 228⟩, ⟨15, .shift true 24⟩,
  ⟨14, .binary true .or 14 15⟩, ⟨13, .binary true .or 13 14⟩, ⟨14, .reload 220⟩,
  ⟨14, .shift true 8⟩, ⟨15, .reload 224⟩, ⟨14, .binary true .or 14 15⟩,
  ⟨15, .reload 216⟩, ⟨15, .shift true 16⟩, ⟨21, .shift true 24⟩,
  ⟨15, .binary false .or 15 21⟩, ⟨14, .binary true .or 14 15⟩]

def combine : List Assignment := [
  ⟨23, .shift true 8⟩, ⟨15, .binary false .or 8 23⟩, ⟨24, .shift true 16⟩,
  ⟨26, .shift true 24⟩, ⟨8, .binary false .or 24 26⟩, ⟨24, .reloadWord 376⟩,
  ⟨15, .binary true .or 15 8⟩, ⟨12, .binary true .xor 12 14⟩, ⟨10, .binary true .xor 10 12⟩,
  ⟨13, .binary true .xor 13 15⟩, ⟨11, .binary true .xor 11 13⟩, ⟨27, .shift true 8⟩,
  ⟨12, .binary false .or 27 25⟩, ⟨22, .shift true 16⟩, ⟨18, .shift true 24⟩,
  ⟨13, .binary false .or 22 18⟩, ⟨12, .binary true .or 12 13⟩]

def block := firstWords ++ nextWords ++ combine

def Code (fetch : Fetch) := check fetch 0x60062c6e block = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem access {allowed : RV32Memory.Writable} {regs : Reg → UInt32}
    (slots : ∀ i : Fin 108, RV32Memory.wordAllowed allowed (regs 2 + UInt32.ofNat (4 * i.val)) = true) :
    Permits allowed (regs 2) block := by
  simp only [block, firstWords, nextWords, combine, List.cons_append, List.nil_append,
    Permits, true_and, and_true]
  exact ⟨slots 79, slots 80, slots 78, slots 77, slots 75, slots 76, slots 74, slots 73,
    slots 71, slots 72, slots 70, slots 69, slots 67, slots 68, slots 66, slots 65,
    slots 63, slots 64, slots 62, slots 61, slots 59, slots 60, slots 58, slots 57,
    slots 55, slots 56, slots 54, slots 94⟩

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (permits : Permits allowed (regs 2) block) :
    RV32Memory.run fetch allowed 88 ⟨⟨0x60062c6e, regs⟩, data⟩ =
      some ⟨⟨0x60062d4c, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) (block := block) (pc := 0x60062c6e) code permits data
  rw [show finish 0x60062c6e block = 0x60062d4c by decide +kernel] at ran
  exact ran

end LeanKey.Machine.ThetaBlock

#print axioms LeanKey.Machine.ThetaBlock.access
#print axioms LeanKey.Machine.ThetaBlock.run
