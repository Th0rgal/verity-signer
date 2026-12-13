import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.SqueezePack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def common : List Assignment := [
  ⟨23, .shift true 8⟩, ⟨12, .binary false .or 22 23⟩,
  ⟨21, .shift true 16⟩, ⟨18, .shift true 24⟩, ⟨13, .binary false .or 21 18⟩,
  ⟨11, .shiftWord true 24 3⟩, ⟨10, .immediate .and 11 56⟩, ⟨14, .addWord 10 0xffffffe0⟩,
  ⟨12, .binary true .or 12 13⟩]

def fromLow : List Assignment := [
  ⟨26, .shift true 8⟩, ⟨13, .binary false .or 26 20⟩,
  ⟨27, .shift true 16⟩, ⟨19, .shift true 24⟩, ⟨14, .binary false .or 27 19⟩,
  ⟨13, .binary true .or 13 14⟩, ⟨11, .binary false .srl 13 11⟩,
  ⟨12, .shift true 1⟩, ⟨10, .immediate .xor 10 0xffffffff⟩,
  ⟨10, .binary false .sll 12 10⟩, ⟨10, .binary true .or 10 11⟩]

def Code (fetch : Fetch) : Prop :=
  check fetch 0x600658f4 common = true ∧
  fetchInst fetch 0x60065910 = some (.signedBranch true 14 0 10) ∧
  fetchInst fetch 0x60065914 = some (.alu .srl 10 12 10) ∧
  fetchInst fetch 0x60065918 = some (.jump 34) ∧
  check fetch 0x6006591a fromLow = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def amount (index : UInt32) := (index <<< 3) &&& (56 : UInt32)
def lowPath (index : UInt32) := (amount index + 0xffffffe0).toInt32 < 0
instance (index : UInt32) : Decidable (lowPath index) := by unfold lowPath; infer_instance

def steps (index : UInt32) : Nat := if lowPath index then 21 else 12

def registers (live : Reg → UInt32) : Reg → UInt32 :=
  let mid := common.foldl (update (fun _ => 0)) live
  if lowPath (live 24) then fromLow.foldl (update (fun _ => 0)) mid
  else (State.mk 0 mid).write 10 (Op.srl.eval (mid 12) (mid 10)) |>.regs

theorem run {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (live : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed (steps (live 24)) ⟨⟨0x600658f4, live⟩, data⟩ =
      some ⟨⟨0x6006593a, registers live⟩, data⟩ := by
  obtain ⟨start, branch, shift, jump, tail⟩ := code
  let mid := common.foldl (update (fun _ => 0)) live
  have ran : RV32Memory.run fetch allowed 9 ⟨⟨0x600658f4, live⟩, data⟩ =
      some ⟨⟨0x60065910, mid⟩, data⟩ :=
    validate (block := common) start (by simp [common, Permits]) data
  have flag : mid 14 = amount (live 24) + 0xffffffe0 := by rfl
  have branchPC : execute ⟨0x60065910, mid⟩ (.signedBranch true 14 0 10) =
      ⟨if lowPath (live 24) then 0x6006591a else 0x60065914, mid⟩ := by
    change (State.mk (0x60065910 + (if (decide ((mid 14).toInt32 < 0) == true) then 10 else 4)) mid) = _
    rw [flag]
    unfold lowPath
    by_cases h : (amount (live 24) + 0xffffffe0).toInt32 < 0
    · rw [decide_eq_true h, ite_eq_left h]; rfl
    · rw [decide_eq_false h, ite_eq_right h]; rfl
  by_cases low : lowPath (live 24)
  · have suffix : RV32Memory.run fetch allowed 11 ⟨⟨0x6006591a, mid⟩, data⟩ =
        some ⟨⟨0x6006593a, fromLow.foldl (update (fun _ => 0)) mid⟩, data⟩ :=
      validate (block := fromLow) tail (by simp [fromLow, Permits]) data
    rw [steps, ite_eq_left low, show 21 = 9 + 12 by decide, RV32Memory.run_append ran,
      RV32Memory.reg_next _ branch, branchPC, ite_eq_left low]
    simpa only [registers, ite_eq_left low] using suffix
  · rw [steps, ite_eq_right low, show 12 = 9 + 3 by decide, RV32Memory.run_append ran,
      RV32Memory.reg_next _ branch, branchPC, ite_eq_right low,
      RV32Memory.reg_next _ shift, RV32Memory.reg_next _ jump]
    simp only [registers, ite_eq_right low]
    rfl

def pack (a b c d : UInt32) := (a ||| (b <<< 8)) ||| ((c <<< 16) ||| (d <<< 24))

def lowWord (live : Reg → UInt32) := pack (live 20) (live 26) (live 27) (live 19)
def highWord (live : Reg → UInt32) := pack (live 22) (live 23) (live 21) (live 18)

def selectedByte (lo hi index : UInt32) : UInt8 :=
  ((if index.toNat % 8 < 4 then lo else hi) >>> ((index.toNat % 4) * 8).toUInt32).toUInt8

private theorem masked (index mask : UInt32) (small : mask.toNat < 64) :
    ((index <<< 3) &&& mask).toNat = (8 * (index.toNat % 8)) &&& mask.toNat := by
  let shifted := (index <<< 3).toNat
  have bound : shifted &&& mask.toNat < 64 := Nat.lt_of_le_of_lt Nat.and_le_right small
  have trunc : shifted % 64 = 8 * (index.toNat % 8) := by
    simp only [shifted, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (index.toNat * 8 % 4294967296) % 64 = _
    omega
  rw [UInt32.toNat_and]
  change shifted &&& mask.toNat = _
  rw [← Nat.mod_eq_of_lt bound, show 64 = 2^6 by decide, Nat.and_mod_two_pow,
    Nat.mod_eq_of_lt small, trunc]

private theorem counts (index : UInt32) :
    let k := index.toNat % 8
    amount index = (8 * k).toUInt32 ∧
    ((index <<< 3) &&& 31) = ((k % 4) * 8).toUInt32 := by
  let i : Fin 8 := ⟨index.toNat % 8, Nat.mod_lt _ (by decide)⟩
  have fields : ∀ j : Fin 8, ((8 * j.val) &&& 56) = (8 * j.val).toUInt32.toNat ∧
      ((8 * j.val) &&& 31) = ((j.val % 4) * 8).toUInt32.toNat := by decide +kernel
  exact ⟨UInt32.toNat_inj.mp ((masked index 56 (by decide)).trans (fields i).1),
    UInt32.toNat_inj.mp ((masked index 31 (by decide)).trans (fields i).2)⟩

theorem lowPath_iff (index : UInt32) : lowPath index ↔ index.toNat % 8 < 4 := by
  let i : Fin 8 := ⟨index.toNat % 8, Nat.mod_lt _ (by decide)⟩
  have sign : ∀ j : Fin 8, ((8 * j.val).toUInt32 + 0xffffffe0).toInt32 < 0 ↔ j.val < 4 := by
    decide +kernel
  unfold lowPath
  rw [(counts index).1]
  exact sign i

private theorem carry (hi shift : UInt32) (large : 7 ≤ (shift.toBitVec % 32).toNat) :
    ((hi <<< 1 <<< shift).toUInt8) = 0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft', show ((1 : UInt32).toBitVec % 32).toNat = 1 from rfl]
  by_cases cut : i < (shift.toBitVec % 32).toNat
  · simp only [cut, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    simp
  · have zero : i - (shift.toBitVec % 32).toNat = 0 := by omega
    simp only [zero, show decide (0 < 1) = true from rfl, Bool.not_true, Bool.and_false, Bool.false_and]
    simp

theorem output (live : Reg → UInt32) :
    (registers live 10).toUInt8 = selectedByte (lowWord live) (highWord live) (live 24) := by
  let i : Fin 8 := ⟨(live 24).toNat % 8, Nat.mod_lt _ (by decide)⟩
  have facts : ∀ j : Fin 8, let n := (8 * j.val).toUInt32
      (n &&& 31) = ((j.val % 4) * 8).toUInt32 ∧
      (j.val < 4 → 7 ≤ (((n ^^^ 0xffffffff) &&& 31).toBitVec % 32).toNat) := by decide +kernel
  obtain ⟨shift, large⟩ := facts i
  obtain ⟨amt, raw⟩ := counts (live 24)
  have pick : lowPath (live 24) ↔ i.val < 4 := lowPath_iff _
  have mod4 : (live 24).toNat % 4 = i.val % 4 := by dsimp [i]; omega
  unfold selectedByte
  rw [mod4]
  by_cases h : i.val < 4
  · rw [ite_eq_left h, registers, ite_eq_left (pick.mpr h)]
    let packed := ((live 26 <<< 8) ||| live 20) ||| ((live 27 <<< 16) ||| (live 19 <<< 24))
    let c := (highWord live <<< 1) <<< ((amount (live 24) ^^^ 0xffffffff) &&& 31)
    change (c ||| (packed >>> ((live 24 <<< 3) &&& 31))).toUInt8 = _
    dsimp only [c, packed]
    rw [UInt32.toUInt8_or, amt, carry _ _ (large h), UInt8.zero_or, raw,
      UInt32.or_comm (live 26 <<< 8) (live 20)]
    rfl
  · rw [ite_eq_right h, registers, ite_eq_right (fun l => h (pick.mp l))]
    change (highWord live >>> (amount (live 24) &&& 31)).toUInt8 = _
    rw [amt, shift]

end LeanKey.Machine.SqueezePack

#print axioms LeanKey.Machine.SqueezePack.lowPath_iff
#print axioms LeanKey.Machine.SqueezePack.run
#print axioms LeanKey.Machine.SqueezePack.output
