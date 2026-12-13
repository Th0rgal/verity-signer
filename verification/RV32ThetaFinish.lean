import verification.RV32LaneXor
import verification.RV32Wipe
import LeanKey.Keccak

set_option autoImplicit false

namespace LeanKey.Machine.ThetaFinish

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LaneXor

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60062d4c = none ∧ storeAt fetch 0x60062d4c = none ∧
  stackAt fetch 0x60062d4c = none ∧ loadAt fetch 0x60062d4c = some ⟨24, 13, 175⟩ ∧
  fetchInst fetch 0x60062d50 = some (.cshift true 19 8) ∧
  fetchInst fetch 0x60062d52 = some (.alu .or 14 9 19) ∧
  fetchInst fetch 0x60062d56 = some (.cshift true 20 16) ∧
  fetchInst fetch 0x60062d58 = some (.cshift true 13 24) ∧
  fetchInst fetch 0x60062d5a = some (.alu .or 13 20 13) ∧
  fetchInst fetch 0x60062d5e = some (.compact .or 13 13 14) ∧
  fetchInst fetch 0x60062d60 = some (.compact .xor 11 11 13) ∧
  fetchInst fetch 0x60062d62 = some (.compact .xor 10 10 12) ∧
  fetchInst fetch 0x60062d64 = some (.srli 12 10 31) ∧
  fetchInst fetch 0x60062d68 = some (.slli 13 11 1) ∧
  fetchInst fetch 0x60062d6c = some (.compact .or 12 12 13) ∧
  fetchInst fetch 0x60062d6e = some (.cshift true 10 1) ∧
  fetchInst fetch 0x60062d70 = some (.cshift false 11 31) ∧
  fetchInst fetch 0x60062d72 = some (.compact .or 10 10 11)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def packed (regs : Reg → UInt32) (data : RV32Memory.Bytes) : UInt32 :=
  ((regs 20 <<< 16) ||| ((data (Wipe.base + 175)).toUInt32 <<< 24)) |||
    (regs 9 ||| (regs 19 <<< 8))

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (r : Reg) : UInt32 :=
  let lo := regs 10 ^^^ regs 12
  let hi := regs 11 ^^^ packed regs data
  if r = 10 then (lo <<< 1) ||| (hi >>> 31) else
  if r = 11 then hi >>> 31 else
  if r = 12 then (lo >>> 31) ||| (hi <<< 1) else
  if r = 13 then hi <<< 1 else
  if r = 14 then regs 9 ||| (regs 19 <<< 8) else
  if r = 19 then regs 19 <<< 8 else if r = 20 then regs 20 <<< 16 else regs r

theorem rot1 (lo hi : UInt32) :
    pair ((lo <<< 1) ||| (hi >>> 31)) ((lo >>> 31) ||| (hi <<< 1)) =
      Keccak.rot (pair lo hi) 1 := by
  change _ = (pair lo hi <<< 1) ||| (pair lo hi >>> 63)
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hiBound
  simp only [pair, UInt64.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_ushiftRight]
  iterate 64
    cases i
    · simp (config := { ground := true }) (disch := decide) [BitVec.getLsbD_of_ge]
    rename_i i
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 64 i) hiBound)

theorem rotated (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    pair (registers regs data 10) (registers regs data 12) =
      Keccak.rot (pair (regs 10 ^^^ regs 12) (regs 11 ^^^ packed regs data)) 1 :=
  rot1 _ _

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (base : regs 24 = Wipe.base) (readable : allowed (Wipe.base + 175) = true) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x60062d4c, regs⟩, data⟩ =
      some ⟨⟨0x60062d74, registers regs data⟩, data⟩ := by
  obtain ⟨nr, ns, nt, lb, i50, i52, i56, i58, i5a, i5e, i60, i62, i64, i68, i6c, i6e, i70, i72⟩ := code
  rw [load_next ⟨24, 13, 175⟩ nr ns nt lb (by change allowed (regs 24 + 175) = true; rwa [base])]
  rw [reg_next _ i50,
    reg_next _ i52,
    reg_next _ i56,
    reg_next _ i58,
    reg_next _ i5a,
    reg_next _ i5e,
    reg_next _ i60,
    reg_next _ i62,
    reg_next _ i64,
    reg_next _ i68,
    reg_next _ i6c,
    reg_next _ i6e,
    reg_next _ i70,
    reg_next _ i72]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, readByte, Load.address, base]
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h12 : r = 12
  · subst r; rfl
  by_cases h13 : r = 13
  · subst r; rfl
  by_cases h14 : r = 14
  · subst r; rfl
  by_cases h19 : r = 19
  · subst r; rfl
  by_cases h20 : r = 20
  · subst r; rfl
  simp [registers, *]

end LeanKey.Machine.ThetaFinish

#print axioms LeanKey.Machine.ThetaFinish.run
#print axioms LeanKey.Machine.ThetaFinish.rot1
#print axioms LeanKey.Machine.ThetaFinish.rotated
