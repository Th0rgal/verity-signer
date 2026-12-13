import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.PiBlock

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def part0 : List Assignment := [
  ⟨10, .reloadWord 364⟩, ⟨10, .shift true 8⟩, ⟨11, .reloadWord 368⟩,
  ⟨10, .binary true .or 10 11⟩, ⟨11, .reloadWord 360⟩, ⟨11, .shift true 16⟩,
  ⟨12, .reloadWord 356⟩, ⟨12, .shift true 24⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨16, .binary false .or 10 11⟩, ⟨10, .reloadWord 348⟩, ⟨10, .shift true 8⟩,
  ⟨11, .reloadWord 352⟩, ⟨10, .binary true .or 10 11⟩, ⟨11, .reloadWord 344⟩,
  ⟨11, .shift true 16⟩, ⟨12, .reloadWord 340⟩, ⟨12, .shift true 24⟩,
  ⟨11, .binary true .or 11 12⟩, ⟨17, .binary false .or 10 11⟩, ⟨10, .reloadWord 332⟩,
  ⟨10, .shift true 8⟩, ⟨11, .reloadWord 336⟩, ⟨10, .binary true .or 10 11⟩,
  ⟨11, .reloadWord 328⟩, ⟨11, .shift true 16⟩, ⟨12, .reloadWord 324⟩,
  ⟨12, .shift true 24⟩, ⟨11, .binary true .or 11 12⟩, ⟨5, .binary false .or 10 11⟩]

def part1 : List Assignment := [
  ⟨10, .reloadWord 316⟩, ⟨10, .shift true 8⟩, ⟨11, .reloadWord 320⟩,
  ⟨10, .binary true .or 10 11⟩, ⟨11, .reloadWord 312⟩, ⟨11, .shift true 16⟩,
  ⟨12, .reloadWord 308⟩, ⟨12, .shift true 24⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨6, .binary false .or 10 11⟩, ⟨10, .reloadWord 300⟩, ⟨10, .shift true 8⟩,
  ⟨11, .reloadWord 304⟩, ⟨10, .binary true .or 10 11⟩, ⟨11, .reloadWord 296⟩,
  ⟨11, .shift true 16⟩, ⟨12, .reloadWord 292⟩, ⟨12, .shift true 24⟩,
  ⟨11, .binary true .or 11 12⟩, ⟨7, .binary false .or 10 11⟩, ⟨10, .reloadWord 284⟩,
  ⟨10, .shift true 8⟩, ⟨11, .reloadWord 288⟩, ⟨10, .binary true .or 10 11⟩,
  ⟨11, .reloadWord 280⟩, ⟨11, .shift true 16⟩, ⟨12, .reloadWord 276⟩,
  ⟨12, .shift true 24⟩, ⟨11, .binary true .or 11 12⟩, ⟨28, .binary false .or 10 11⟩]

def part2 : List Assignment := [
  ⟨10, .reloadWord 272⟩, ⟨10, .shift true 8⟩, ⟨11, .reload 180⟩,
  ⟨10, .binary true .or 10 11⟩, ⟨11, .reloadWord 268⟩, ⟨11, .shift true 16⟩,
  ⟨12, .reloadWord 264⟩, ⟨12, .shift true 24⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨29, .binary false .or 10 11⟩, ⟨10, .reloadWord 256⟩, ⟨10, .shift true 8⟩,
  ⟨11, .reloadWord 260⟩, ⟨10, .binary true .or 10 11⟩, ⟨11, .reload 252⟩,
  ⟨11, .shift true 16⟩, ⟨12, .reload 248⟩, ⟨12, .shift true 24⟩,
  ⟨11, .binary true .or 11 12⟩, ⟨31, .binary false .or 10 11⟩, ⟨10, .reload 240⟩,
  ⟨10, .shift true 8⟩, ⟨11, .reload 244⟩, ⟨10, .binary true .or 10 11⟩,
  ⟨11, .reload 236⟩, ⟨11, .shift true 16⟩, ⟨12, .reload 232⟩,
  ⟨12, .shift true 24⟩, ⟨11, .binary true .or 11 12⟩, ⟨30, .binary false .or 10 11⟩]

def part3 : List Assignment := [
  ⟨11, .reload 224⟩, ⟨11, .shift true 8⟩, ⟨10, .reload 228⟩,
  ⟨11, .binary true .or 11 10⟩, ⟨12, .reload 220⟩, ⟨12, .shift true 16⟩,
  ⟨13, .reload 216⟩, ⟨13, .shift true 24⟩, ⟨12, .binary true .or 12 13⟩,
  ⟨1, .binary false .or 11 12⟩, ⟨12, .reload 208⟩, ⟨12, .shift true 8⟩,
  ⟨10, .reload 212⟩, ⟨12, .binary true .or 12 10⟩, ⟨13, .reload 204⟩,
  ⟨13, .shift true 16⟩, ⟨14, .reload 200⟩, ⟨14, .shift true 24⟩,
  ⟨13, .binary true .or 13 14⟩, ⟨18, .binary false .or 12 13⟩, ⟨13, .reload 192⟩,
  ⟨13, .shift true 8⟩, ⟨10, .reload 196⟩, ⟨13, .binary true .or 13 10⟩,
  ⟨14, .reload 188⟩, ⟨14, .shift true 16⟩, ⟨15, .reload 184⟩,
  ⟨15, .shift true 24⟩, ⟨14, .binary true .or 14 15⟩, ⟨13, .binary true .or 13 14⟩]

def part4 : List Assignment := [
  ⟨14, .shiftWord true 8 8⟩, ⟨14, .binary false .or 14 20⟩, ⟨15, .reload 176⟩,
  ⟨15, .shift true 16⟩, ⟨8, .reload 172⟩, ⟨8, .shift true 24⟩,
  ⟨15, .binary true .or 15 8⟩, ⟨14, .binary true .or 14 15⟩, ⟨15, .reload 164⟩,
  ⟨15, .shift true 8⟩, ⟨10, .reload 168⟩, ⟨15, .binary true .or 15 10⟩,
  ⟨8, .reload 160⟩, ⟨8, .shift true 16⟩, ⟨10, .reload 156⟩,
  ⟨10, .shift true 24⟩, ⟨10, .binary true .or 10 8⟩, ⟨10, .binary true .or 10 15⟩,
  ⟨15, .reload 148⟩, ⟨15, .shift true 8⟩, ⟨11, .reload 152⟩,
  ⟨15, .binary true .or 15 11⟩, ⟨8, .reload 144⟩, ⟨8, .shift true 16⟩,
  ⟨12, .binary true .add 0 9⟩, ⟨9, .reload 140⟩, ⟨9, .shift true 24⟩,
  ⟨8, .binary true .or 8 9⟩, ⟨15, .binary true .or 15 8⟩, ⟨8, .reload 132⟩]

def part5 : List Assignment := [
  ⟨8, .shift true 8⟩, ⟨11, .reload 136⟩, ⟨8, .binary true .or 8 11⟩,
  ⟨9, .reload 128⟩, ⟨9, .shift true 16⟩, ⟨11, .reload 124⟩,
  ⟨11, .shift true 24⟩, ⟨11, .binary true .or 11 9⟩, ⟨11, .binary true .or 11 8⟩,
  ⟨14, .binary true .xor 14 15⟩, ⟨10, .binary true .xor 10 11⟩, ⟨11, .reload 116⟩,
  ⟨11, .shift true 8⟩, ⟨15, .reload 120⟩, ⟨11, .binary true .or 11 15⟩,
  ⟨15, .reload 112⟩, ⟨15, .shift true 16⟩, ⟨8, .reload 108⟩,
  ⟨8, .shift true 24⟩, ⟨15, .binary true .or 15 8⟩, ⟨11, .binary true .or 11 15⟩,
  ⟨15, .reload 100⟩, ⟨15, .shift true 8⟩, ⟨8, .reload 104⟩,
  ⟨15, .binary true .or 15 8⟩, ⟨8, .reload 96⟩, ⟨8, .shift true 16⟩,
  ⟨9, .reload 92⟩, ⟨9, .shift true 24⟩, ⟨8, .binary true .or 8 9⟩]

def part6 : List Assignment := [
  ⟨15, .binary true .or 15 8⟩, ⟨8, .reload 84⟩, ⟨8, .shift true 8⟩,
  ⟨9, .reload 88⟩, ⟨8, .binary true .or 8 9⟩, ⟨9, .reload 80⟩,
  ⟨9, .shift true 16⟩, ⟨23, .reload 76⟩, ⟨23, .shift true 24⟩,
  ⟨9, .binary false .or 9 23⟩, ⟨23, .binary false .or 8 9⟩, ⟨9, .reload 68⟩,
  ⟨9, .shift true 8⟩, ⟨8, .reload 72⟩, ⟨9, .binary true .or 9 8⟩,
  ⟨8, .reload 64⟩, ⟨8, .shift true 16⟩, ⟨20, .reload 56⟩,
  ⟨20, .shift true 24⟩, ⟨8, .binary false .or 8 20⟩, ⟨8, .binary true .or 8 9⟩,
  ⟨11, .binary false .xor 11 23⟩, ⟨11, .binary true .xor 11 14⟩, ⟨15, .binary true .xor 15 8⟩,
  ⟨10, .binary true .xor 10 15⟩, ⟨14, .reload 52⟩, ⟨14, .shift true 8⟩,
  ⟨15, .reload 60⟩, ⟨14, .binary true .or 14 15⟩, ⟨15, .reload 48⟩]

def part7 : List Assignment := [
  ⟨15, .shift true 16⟩, ⟨8, .reload 44⟩, ⟨8, .shift true 24⟩,
  ⟨15, .binary true .or 15 8⟩, ⟨14, .binary true .or 14 15⟩, ⟨15, .reload 36⟩,
  ⟨15, .shift true 8⟩, ⟨8, .reload 40⟩, ⟨15, .binary true .or 15 8⟩,
  ⟨8, .shiftWord true 12 16⟩, ⟨22, .shift true 24⟩, ⟨8, .binary false .or 8 22⟩,
  ⟨15, .binary true .or 15 8⟩, ⟨10, .binary true .xor 10 15⟩, ⟨11, .binary true .xor 11 14⟩,
  ⟨14, .shiftWord false 10 31⟩, ⟨15, .shiftWord true 11 1⟩, ⟨14, .binary true .or 14 15⟩,
  ⟨10, .shift true 1⟩, ⟨11, .shift false 31⟩, ⟨10, .binary true .or 10 11⟩,
  ⟨11, .binary false .xor 5 16⟩, ⟨15, .binary false .xor 6 17⟩, ⟨9, .binary false .xor 28 31⟩,
  ⟨15, .binary true .xor 15 9⟩, ⟨9, .binary false .xor 7 29⟩, ⟨11, .binary true .xor 11 9⟩,
  ⟨13, .binary false .xor 1 13⟩, ⟨13, .binary true .xor 13 15⟩, ⟨12, .binary false .xor 30 18⟩]

def part8 : List Assignment := [
  ⟨11, .binary true .xor 11 12⟩, ⟨12, .binary false .xor 13 10⟩, ⟨13, .shiftWord true 27 26⟩,
  ⟨13, .shift false 31⟩, ⟨11, .binary true .xor 11 14⟩, ⟨10, .binary true .add 0 12⟩]

def block := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8

def Code (fetch : Fetch) := check fetch 0x600636a0 block = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem access {allowed : RV32Memory.Writable} {regs : Reg → UInt32}
    (slots : ∀ i : Fin 108, RV32Memory.wordAllowed allowed (regs 2 + UInt32.ofNat (4 * i.val)) = true) :
    Permits allowed (regs 2) block := by
  simp only [block, part0, part1, part2, part3, part4, part5, part6, part7, part8, List.cons_append, List.nil_append,
    Permits, true_and, and_true]
  exact ⟨slots 91, slots 92, slots 90, slots 89, slots 87, slots 88, slots 86, slots 85, slots 83,
    slots 84, slots 82, slots 81, slots 79, slots 80, slots 78, slots 77, slots 75, slots 76,
    slots 74, slots 73, slots 71, slots 72, slots 70, slots 69, slots 68, slots 45, slots 67,
    slots 66, slots 64, slots 65, slots 63, slots 62, slots 60, slots 61, slots 59, slots 58,
    slots 56, slots 57, slots 55, slots 54, slots 52, slots 53, slots 51, slots 50, slots 48,
    slots 49, slots 47, slots 46, slots 44, slots 43, slots 41, slots 42, slots 40, slots 39,
    slots 37, slots 38, slots 36, slots 35, slots 33, slots 34, slots 32, slots 31, slots 29,
    slots 30, slots 28, slots 27, slots 25, slots 26, slots 24, slots 23, slots 21, slots 22,
    slots 20, slots 19, slots 17, slots 18, slots 16, slots 14, slots 13, slots 15, slots 12,
    slots 11, slots 9, slots 10⟩

set_option maxRecDepth 4096 in
theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (permits : Permits allowed (regs 2) block) :
    RV32Memory.run fetch allowed 246 ⟨⟨0x600636a0, regs⟩, data⟩ =
      some ⟨⟨0x60063900, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) (block := block) (pc := 0x600636a0) code permits data
  rw [show finish 0x600636a0 block = 0x60063900 by decide +kernel] at ran
  exact ran

end LeanKey.Machine.PiBlock

#print axioms LeanKey.Machine.PiBlock.access
#print axioms LeanKey.Machine.PiBlock.run
