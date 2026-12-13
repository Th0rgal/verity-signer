import SailFragment
import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.SailValues

open LeanRV32D.Functions LeanNative.RV32Leaf

def sailBranchField (word : Nat) := encdec_bop_backwards (BitVec.ofNat 3 (word / 4096))

theorem branch_fields :
    (decode32 0x00b66363 = some (.branch true 12 11 6) ∧
      sailBranchField 0x00b66363 = pure .BLTU) ∧
    (decode32 0x00b67a63 = some (.branch false 12 11 20) ∧
      sailBranchField 0x00b67a63 = pure .BGEU) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem unsigned_lt (left right : UInt32) :
    zopz0zI_u left.toBitVec right.toBitVec = decide (left < right) := by
  simp only [zopz0zI_u, Sail.BitVec.toNatInt, UInt32.lt_iff_toNat_lt,
    UInt32.toNat_toBitVec]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact Int.ofNat_lt

theorem unsigned_ge (left right : UInt32) :
    zopz0zKzJ_u left.toBitVec right.toBitVec = !decide (left < right) := by
  simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt, UInt32.lt_iff_toNat_lt,
    UInt32.toNat_toBitVec, ge_iff_le]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact Int.ofNat_le.trans Nat.not_lt.symm

theorem sltu (left right : UInt32) :
    (Op.sltu.eval left right).toBitVec =
      zero_extend (m := 32) (bool_to_bit (zopz0zI_u left.toBitVec right.toBitVec)) := by
  rw [unsigned_lt]
  simp only [Op.eval]
  split
  · rename_i less
    rw [decide_eq_true less]; rfl
  · rename_i notLess
    rw [decide_eq_false notLess]; rfl

theorem branch_pc (state : State) (onLess : Bool) (src1 src2 : Reg) (offset : UInt32) :
    let left := (state.read src1).toBitVec
    let right := (state.read src2).toBitVec
    let taken := if onLess then zopz0zI_u left right else zopz0zKzJ_u left right
    (execute state (.branch onLess src1 src2 offset)).pc =
      state.pc + (if taken then offset else 4) := by
  simp only [execute, unsigned_lt, unsigned_ge]
  cases onLess <;> cases decide (state.read src1 < state.read src2) <;> rfl

theorem sltu_effect (src1 src2 dst : LeanRV32D.regidx) :
    execute_RTYPE src2 src1 dst .SLTU = (do
      wX_bits dst (← do
        let left ← rX_bits src1
        let right ← rX_bits src2
        pure (Op.sltu.eval (UInt32.ofBitVec left) (UInt32.ofBitVec right)).toBitVec)
      pure RETIRE_SUCCESS) := by
  simp only [sltu]
  rfl

theorem andi_effect (src dst : LeanRV32D.regidx) (imm : BitVec 12) :
    execute_ITYPE imm src dst .ANDI = (do
      let mask := UInt32.ofBitVec (sign_extend (m := 32) imm)
      wX_bits dst (← do
        let value ← rX_bits src
        pure (Op.and.eval (UInt32.ofBitVec value) mask).toBitVec)
      pure RETIRE_SUCCESS) := by rfl

theorem candi_expansion (imm : BitVec 6) (compact : LeanRV32D.cregidx) :
    execute_C_ANDI imm compact = .ExecuteAs
      (.ITYPE (sign_extend (m := 12) imm, creg2reg_idx compact, creg2reg_idx compact, .ANDI)) := rfl

set_option maxHeartbeats 4000000 in
theorem candi_fields : ∀ compact : Fin 8, ∀ imm : Fin 64,
    let half := 0x8801 + (imm.val / 32) * 4096 + compact.val * 128 + (imm.val % 32) * 4
    let .Regidx dst := creg2reg_idx (.Cregidx (BitVec.ofNat 3 compact.val))
    let mask := sign_extend (m := 32) (sign_extend (m := 12) (BitVec.ofNat 6 imm.val))
    decode16 half = some (.candi dst.toFin (UInt32.ofBitVec mask)) := by decide +kernel

theorem clw_expansion (imm : BitVec 5) (src dst : LeanRV32D.cregidx) :
    execute_C_LW imm src dst = .ExecuteAs (.LOAD (zero_extend (m := 12) (imm ++ 0#2),
      creg2reg_idx src, creg2reg_idx dst, false, 4)) := rfl

def clwBytes (src dst imm : Nat) : Fetch :=
  let half := 0x4000 + imm / 2 % 8 * 1024 + src * 128 + imm % 2 * 64 + imm / 16 * 32 + dst * 4
  fun addr => if addr = 0 then some half.toUInt8 else if addr = 1 then some (half / 256).toUInt8 else none

set_option maxHeartbeats 12000000 in
theorem clw_fields : ∀ src dst : Fin 8, ∀ imm : Fin 32,
    let .Regidx base := creg2reg_idx (.Cregidx (BitVec.ofNat 3 src.val))
    let .Regidx dest := creg2reg_idx (.Cregidx (BitVec.ofNat 3 dst.val))
    let off := zero_extend (m := 32) (BitVec.ofNat 5 imm.val ++ 0#2)
    LeanNative.RV32Memory.compactAt (clwBytes src.val dst.val imm.val) 0 =
      some ⟨base.toFin, dest.toFin, UInt32.ofBitVec off⟩ := by decide +kernel

theorem clw_mutant : LeanNative.RV32Memory.compactAt (clwBytes 2 3 16) 0 ≠
    some ⟨10, 11, 4⟩ := by decide +kernel

theorem sltiu_effect (src dst : LeanRV32D.regidx) (imm : BitVec 12) :
    execute_ITYPE imm src dst .SLTIU = (do
      let bound := UInt32.ofBitVec (sign_extend (m := 32) imm)
      wX_bits dst (← do
        let value ← rX_bits src
        pure (Op.sltu.eval (UInt32.ofBitVec value) bound).toBitVec)
      pure RETIRE_SUCCESS) := by
  simp only [sltu]
  rfl

theorem compressed_shifts (src : LeanRV32D.regidx) (compact : LeanRV32D.cregidx)
    (amount : BitVec 6) :
    execute_C_SLLI amount src = .ExecuteAs (.SHIFTIOP (amount, src, src, .SLLI)) ∧
    execute_C_SRLI amount compact = .ExecuteAs
      (.SHIFTIOP (amount, creg2reg_idx compact, creg2reg_idx compact, .SRLI)) := ⟨rfl, rfl⟩

private theorem shift_amount : ∀ amount : Fin 32,
    (Sail.BitVec.extractLsb (BitVec.ofNat 6 amount.val) (log2_xlen - 1) 0 : BitVec 5).toNat =
      ((UInt32.ofNat amount.val).toBitVec % 32).toNat := by decide +kernel

theorem shift_values (value : BitVec 32) (amount : Fin 32) :
    let bits := (Sail.BitVec.extractLsb (BitVec.ofNat 6 amount.val) (log2_xlen - 1) 0 : BitVec 5)
    Sail.shift_bits_left value bits = (UInt32.ofBitVec value <<< UInt32.ofNat amount.val).toBitVec ∧
    Sail.shift_bits_right value bits = (UInt32.ofBitVec value >>> UInt32.ofNat amount.val).toBitVec := by
  dsimp only
  simp only [Sail.shift_bits_left, Sail.shift_bits_right, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', shift_amount, and_self]

theorem shift_effect (src dst : LeanRV32D.regidx) (amount : Fin 32) :
    execute_SHIFTIOP (BitVec.ofNat 6 amount.val) src dst .SLLI = (do
      wX_bits dst (← do
        let value ← rX_bits src
        pure (UInt32.ofBitVec value <<< UInt32.ofNat amount.val).toBitVec)
      pure RETIRE_SUCCESS) ∧
    execute_SHIFTIOP (BitVec.ofNat 6 amount.val) src dst .SRLI = (do
      wX_bits dst (← do
        let value ← rX_bits src
        pure (UInt32.ofBitVec value >>> UInt32.ofNat amount.val).toBitVec)
      pure RETIRE_SUCCESS) := by
  simp only [← (shift_values _ amount).1, ← (shift_values _ amount).2]
  exact ⟨rfl, rfl⟩

theorem mul_fields :
    encdec_mul_op_backwards 0#3 = pure ⟨.Low, .Signed, .Signed⟩ ∧
    encdec_mul_op_backwards 3#3 = pure ⟨.High, .Unsigned, .Unsigned⟩ := ⟨rfl, rfl⟩

theorem mul_low (left right : BitVec 32) :
    mult_to_bits_half .Signed .Signed left right .Low =
      (Op.mul.eval (UInt32.ofBitVec left) (UInt32.ofBitVec right)).toBitVec := by
  have truncate (num : Int) : ((BitVec.ofInt 65 num).extractLsb' 0 64).extractLsb 31 0 =
      BitVec.ofInt 32 num := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb_toNat, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt,
      Nat.shiftRight_zero]
    omega
  change ((BitVec.ofInt 65 (left.toInt * right.toInt)).extractLsb' 0 64).extractLsb 31 0 = _
  have recover (word : BitVec 32) : BitVec.ofInt 32 word.toInt = word := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toInt]
    have bound := word.isLt
    split <;> omega
  rw [truncate, BitVec.ofInt_mul, recover, recover]
  rfl

theorem mul_high (left right : BitVec 32) :
    mult_to_bits_half .Unsigned .Unsigned left right .High =
      (Op.mulhu.eval (UInt32.ofBitVec left) (UInt32.ofBitVec right)).toBitVec := by
  change ((BitVec.ofInt 65 ((left.toNat : Int) * right.toNat)).extractLsb' 0 64).extractLsb 63 32 =
    BitVec.ofNat 32 (left.toNat * right.toNat / 2^32)
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb_toNat, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem mul_effect (src1 src2 dst : LeanRV32D.regidx) (high : Bool) :
    execute_MUL src2 src1 dst (if high then ⟨.High, .Unsigned, .Unsigned⟩
      else ⟨.Low, .Signed, .Signed⟩) = (do
      let left ← rX_bits src1
      let right ← rX_bits src2
      let op : Op := if high then .mulhu else .mul
      wX_bits dst (op.eval (UInt32.ofBitVec left) (UInt32.ofBitVec right)).toBitVec
      pure RETIRE_SUCCESS) := by
  cases high <;> simp only [Bool.false_eq_true, ↓reduceIte, ← mul_low, ← mul_high] <;> rfl

theorem jr_expansion (src : LeanRV32D.regidx) :
    execute_C_JR src = .ExecuteAs (.JALR (0#12, src, .Regidx 0#5)) := by rfl

theorem return_target (target : BitVec 32) :
    Sail.BitVec.update (target + sign_extend (m := 32) (0#12)) 0 0#1 =
      (UInt32.ofBitVec target &&& 0xfffffffe).toBitVec := by
  change ((0xfffffffe#32 &&& (target + 0#32)) ||| 0#32) = target &&& 0xfffffffe#32
  rw [BitVec.add_zero, BitVec.or_zero, BitVec.and_comm]

theorem return_effect (src : LeanRV32D.regidx)
    (jump : BitVec 32 → LeanRV32D.SailM LeanRV32D.ExecutionResult)
    (update : LeanRV32D.regidx → LeanRV32D.SailM Unit) :
    jalrWithHooks jump update 0#12 src zreg = (do
      let link ← get_next_pc ()
      let target ← pure ((← rX_bits src) + sign_extend (m := 32) (0#12))
      match ← jump (UInt32.ofBitVec target &&& 0xfffffffe).toBitVec with
      | .Retire_Success () =>
        update src
        wX_bits zreg link
        pure (.Retire_Success ())
      | failure => pure failure) := by
  have mask (target : BitVec 32) : Sail.BitVec.update target 0 0#1 =
      (UInt32.ofBitVec target &&& 0xfffffffe).toBitVec := by
    simpa only [show sign_extend (m := 32) (0#12) = 0#32 from rfl, BitVec.add_zero] using
      return_target target
  simp only [jalrWithHooks, mask]
  rfl

theorem jal_fields :
    decode32 0xd58ff06f = some (.jal 0 0xfffff558) ∧
    sign_extend (m := 32) (1#1 ++ 0xff#8 ++ 0#1 ++ 0x2ac#10 ++ 0#1) = 0xfffff558#32 ∧
    (0x6006390c : UInt32) + 0xfffff558 = 0x60062e64 := by decide +kernel

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Register in
theorem jal_effect (jump : BitVec 32 → LeanRV32D.SailM LeanRV32D.ExecutionResult) :
    jalWithHook jump (0x1ff558#21) zreg = (do
      let link ← get_next_pc ()
      match ← jump ((← readReg PC) + 0xfffff558#32) with
      | .Retire_Success () =>
        wX_bits zreg link
        pure (.Retire_Success ())
      | failure => pure failure) := by rfl

theorem squeeze_fields :
    decode32 0x007c6513 = some (.aluImm .or 10 24 7) ∧
    decode32 0x00074563 = some (.signedBranch true 14 0 10) ∧
    sailBranchField 0x00074563 = pure .BLT ∧
    decode32 0x00075563 = some (.signedBranch false 14 0 10) ∧
    sailBranchField 0x00075563 = pure .BGE := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ori_effect (src dst : LeanRV32D.regidx) (imm : BitVec 12) :
    execute_ITYPE imm src dst .ORI = (do
      let mask := UInt32.ofBitVec (sign_extend (m := 32) imm)
      wX_bits dst (← do
        let value ← rX_bits src
        pure (Op.or.eval (UInt32.ofBitVec value) mask).toBitVec)
      pure RETIRE_SUCCESS) := by rfl

theorem signed_lt (left right : UInt32) :
    zopz0zI_s left.toBitVec right.toBitVec = decide (left.toInt32 < right.toInt32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [zopz0zI_s, decide_eq_true_eq, Int32.lt_iff_toInt_lt]
  rfl

theorem signed_ge (left right : UInt32) :
    zopz0zKzJ_s left.toBitVec right.toBitVec = !decide (left.toInt32 < right.toInt32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [zopz0zKzJ_s, ge_iff_le, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Int32.lt_iff_toInt_lt, Int.not_lt]
  rfl

theorem signed_pc (state : State) (onLess : Bool) (src1 src2 : Reg) (offset : UInt32) :
    let left := (state.read src1).toBitVec
    let right := (state.read src2).toBitVec
    let taken := if onLess then zopz0zI_s left right else zopz0zKzJ_s left right
    (execute state (.signedBranch onLess src1 src2 offset)).pc =
      state.pc + (if taken then offset else 4) := by
  simp only [execute, signed_lt, signed_ge]
  cases onLess <;> cases decide ((state.read src1).toInt32 < (state.read src2).toInt32) <;> rfl

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Register in
theorem signed_effect (jump : BitVec 32 → LeanRV32D.SailM LeanRV32D.ExecutionResult)
    (equal unequal : BitVec 32 → BitVec 32 → Bool)
    (imm : BitVec 13) (src1 src2 : LeanRV32D.regidx) (onLess : Bool) :
    branchWithHook jump equal unequal imm src2 src1 (if onLess then .BLT else .BGE) = (do
      let taken ← (do
        let left ← rX_bits src1
        let right ← rX_bits src2
        let less := decide ((UInt32.ofBitVec left).toInt32 < (UInt32.ofBitVec right).toInt32)
        pure (if onLess then less else !less) : LeanRV32D.SailM Bool)
      if taken then jump ((← readReg PC) + sign_extend (m := 32) imm) else pure RETIRE_SUCCESS) := by
  cases onLess
  · simp only [Bool.false_eq_true, ↓reduceIte, ← signed_ge]; rfl
  · simp only [↓reduceIte, ← signed_lt]; rfl

theorem reversed_mutant :
    (Op.sltu.eval 4 7).toBitVec ≠ zero_extend (m := 32)
      (bool_to_bit (zopz0zI_u (7#32) (4#32))) := by decide +kernel

end LeanKey.SailValues

#print axioms LeanKey.SailValues.unsigned_lt
#print axioms LeanKey.SailValues.squeeze_fields
#print axioms LeanKey.SailValues.ori_effect
#print axioms LeanKey.SailValues.signed_lt
#print axioms LeanKey.SailValues.signed_ge
#print axioms LeanKey.SailValues.signed_pc
#print axioms LeanKey.SailValues.signed_effect
#print axioms LeanKey.SailValues.jal_fields
#print axioms LeanKey.SailValues.jal_effect
#print axioms LeanKey.SailValues.branch_fields
#print axioms LeanKey.SailValues.unsigned_ge
#print axioms LeanKey.SailValues.sltu
#print axioms LeanKey.SailValues.branch_pc
#print axioms LeanKey.SailValues.reversed_mutant
#print axioms LeanKey.SailValues.sltu_effect
#print axioms LeanKey.SailValues.andi_effect
#print axioms LeanKey.SailValues.candi_fields
#print axioms LeanKey.SailValues.candi_expansion
#print axioms LeanKey.SailValues.clw_expansion
#print axioms LeanKey.SailValues.clw_fields
#print axioms LeanKey.SailValues.clw_mutant
#print axioms LeanKey.SailValues.sltiu_effect
#print axioms LeanKey.SailValues.compressed_shifts
#print axioms LeanKey.SailValues.shift_values
#print axioms LeanKey.SailValues.shift_effect
#print axioms LeanKey.SailValues.jr_expansion
#print axioms LeanKey.SailValues.mul_fields
#print axioms LeanKey.SailValues.mul_low
#print axioms LeanKey.SailValues.mul_high
#print axioms LeanKey.SailValues.mul_effect
#print axioms LeanKey.SailValues.return_target
#print axioms LeanKey.SailValues.return_effect
