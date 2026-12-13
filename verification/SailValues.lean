import SailFragment
import LeanNative.Semantics.RV32Leaf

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

theorem reversed_mutant :
    (Op.sltu.eval 4 7).toBitVec ≠ zero_extend (m := 32)
      (bool_to_bit (zopz0zI_u (7#32) (4#32))) := by decide +kernel

end LeanKey.SailValues

#print axioms LeanKey.SailValues.unsigned_lt
#print axioms LeanKey.SailValues.branch_fields
#print axioms LeanKey.SailValues.unsigned_ge
#print axioms LeanKey.SailValues.sltu
#print axioms LeanKey.SailValues.branch_pc
#print axioms LeanKey.SailValues.reversed_mutant
#print axioms LeanKey.SailValues.sltu_effect
#print axioms LeanKey.SailValues.andi_effect
#print axioms LeanKey.SailValues.candi_fields
#print axioms LeanKey.SailValues.candi_expansion
#print axioms LeanKey.SailValues.sltiu_effect
#print axioms LeanKey.SailValues.compressed_shifts
#print axioms LeanKey.SailValues.shift_values
#print axioms LeanKey.SailValues.shift_effect
#print axioms LeanKey.SailValues.jr_expansion
#print axioms LeanKey.SailValues.return_target
#print axioms LeanKey.SailValues.return_effect
