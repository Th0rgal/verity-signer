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
#print axioms LeanKey.SailValues.jr_expansion
#print axioms LeanKey.SailValues.return_target
#print axioms LeanKey.SailValues.return_effect
