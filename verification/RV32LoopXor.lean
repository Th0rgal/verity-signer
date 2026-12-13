import verification.RV32LaneXor

set_option autoImplicit false

namespace LeanKey.Machine.LoopXor

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def block : List Assignment := [
  ⟨26, .reload 104⟩, ⟨11, .shiftWord true 22 8⟩, ⟨11, .binary false .or 11 23⟩,
  ⟨12, .shiftWord true 24 16⟩, ⟨13, .reload 96⟩, ⟨13, .shift true 24⟩,
  ⟨12, .binary true .or 12 13⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨12, .reload 88⟩, ⟨12, .shift true 8⟩, ⟨13, .reload 92⟩, ⟨12, .binary true .or 12 13⟩,
  ⟨13, .reload 84⟩, ⟨13, .shift true 16⟩, ⟨14, .reload 80⟩, ⟨14, .shift true 24⟩,
  ⟨13, .binary true .or 13 14⟩, ⟨12, .binary true .or 12 13⟩, ⟨10, .shift true 24⟩,
  ⟨10, .binary true .or 10 8⟩, ⟨8, .binary false .xor 10 12⟩, ⟨9, .binary false .xor 25 11⟩]

def Code (fetch : Fetch) := check fetch 0x6006485c block = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : Permits allowed (regs 2) block) :
    RV32Memory.run fetch allowed 22 ⟨⟨0x6006485c, regs⟩, data⟩ =
      some ⟨⟨0x60064892, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) (pc := 0x6006485c) code access data
  rw [show finish 0x6006485c block = 0x60064892 by decide +kernel] at ran
  exact ran

end LeanKey.Machine.LoopXor

#print axioms LeanKey.Machine.LoopXor.run
