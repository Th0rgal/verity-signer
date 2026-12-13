import verification.RV32PackBlock

set_option autoImplicit false

namespace LeanKey.Machine.LaneXor

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def block : List Assignment := [
  ⟨11, .reload 56⟩, ⟨11, .shift true 8⟩, ⟨12, .reload 60⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨12, .reload 44⟩, ⟨12, .shift true 16⟩, ⟨13, .reload 40⟩, ⟨13, .shift true 24⟩,
  ⟨12, .binary true .or 12 13⟩, ⟨11, .binary true .or 11 12⟩,
  ⟨12, .reload 32⟩, ⟨12, .shift true 8⟩, ⟨13, .reload 36⟩, ⟨12, .binary true .or 12 13⟩,
  ⟨13, .reload 28⟩, ⟨13, .shift true 16⟩, ⟨14, .reload 24⟩, ⟨14, .shift true 24⟩,
  ⟨13, .binary true .or 13 14⟩, ⟨12, .binary true .or 12 13⟩, ⟨10, .shift true 24⟩,
  ⟨10, .binary true .or 10 8⟩, ⟨22, .binary false .xor 10 12⟩, ⟨8, .binary false .xor 26 11⟩]

def Code (fetch : Fetch) := fetchInst fetch 0x60064554 = some (.jump 0x132) ∧
  check fetch 0x60064686 block = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  block.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : Permits allowed (regs 2) block) :
    RV32Memory.run fetch allowed 25 ⟨⟨0x60064554, regs⟩, data⟩ =
      some ⟨⟨0x600646ba, result regs data⟩, data⟩ := by
  have ran := validate (regs := regs) code.2 access data
  rw [show finish 0x60064686 block = 0x600646ba by decide +kernel] at ran
  rw [RV32Memory.reg_next (.jump 0x132) (by exact code.1)]
  exact ran

def pair (low high : UInt32) := low.toUInt64 ||| (high.toUInt64 <<< 32)

theorem pair_xor (low high left right : UInt32) :
    pair (low ^^^ left) (high ^^^ right) = pair low high ^^^ pair left right := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  simp only [pair, UInt32.toUInt64_xor, UInt64.shiftLeft_xor, UInt64.toBitVec_xor,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_setWidth,
    show ((32 : UInt64).toBitVec % 64).toNat = 32 from rfl]
  by_cases upper : 32 ≤ index
  · simp [BitVec.getLsbD_of_ge low.toBitVec index upper, BitVec.getLsbD_of_ge left.toBitVec index upper]
  · simp [Nat.lt_of_not_ge upper]

end LeanKey.Machine.LaneXor

#print axioms LeanKey.Machine.LaneXor.run
#print axioms LeanKey.Machine.LaneXor.pair_xor
