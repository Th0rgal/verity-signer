import verification.RV32SealRange
import Init.Data.UInt.Bitwise

set_option autoImplicit false

namespace LeanKey.Machine.SealSuffix

open LeanNative LeanNative.RV32Leaf
open RV32Memory (Bytes Writable put)

def entry : UInt32 := 0x6006604e
def image : List UInt8 := [
  0x33, 0x05, 0x9a, 0x00, 0x23, 0x00, 0x05, 0x00, 0x85, 0x04, 0x63, 0x80, 0x34, 0x03,
  0x13, 0xd4, 0x04, 0x01, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80,
  0x00, 0x3e, 0x6d, 0xd0, 0x23, 0x03, 0x2a, 0x29, 0x85, 0x04, 0xe3, 0x94, 0x34, 0xff]

open SealRange (Kept)

local macro "regStep " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| rw [RV32Memory.reg_next $inst (by
    try simp [execute, State.read, State.write, Op.eval, RV32Memory.write]
    change fetchInst _ $pc = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)])

set_option maxRecDepth 4096

theorem iteration {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (base : regs 20 = Wipe.base)
    (limit : regs 19 = 65536) (index : regs 9 < 65536)
    (permit : allowed (Wipe.base + regs 9) = true) :
    ∃ final, RV32Memory.run fetch allowed 14 ⟨⟨0x6006605c, regs⟩, data⟩ =
      some ⟨⟨if regs 9 + 1 = 65536 then 0x60066078 else 0x6006605c, final⟩,
        put data (Wipe.base + regs 9) 0⟩ ∧
      final 9 = regs 9 + 1 ∧ final 19 = regs 19 ∧ final 20 = regs 20 ∧ Kept regs final := by
  have zero : regs 9 >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp index)
  change regs 9 >>> UInt32.ofNat (16 : Fin 32).val = 0 at zero
  simp only [Loaded, image, entry, Wipe.boxPC, Wipe.boxBytes, UInt32.reduceAdd] at loaded runtime
  regStep 0x6006605c (.srli 8 9 16) using loaded
  regStep 0x60066060 (.li 10 0) using loaded
  regStep 0x60066062 (.li 11 0) using loaded
  regStep 0x60066064 (.auipc 1 0xffffc000) using loaded
  regStep 0x60066068 (.jalr 1 1 0x3e0) using loaded
  regStep 0x60062444 (.compact .or 10 10 11) using runtime
  regStep 0x60062446 (.equality true false 10 0 6) using runtime
  regStep 0x60062448 (.li 10 1) using runtime
  regStep 0x6006244a (.jr 1) using runtime
  regStep 0x6006606c (.equality true true 8 0 0xffffffe2) using loaded
  simp [execute, State.read, State.write, Op.eval, zero]
  regStep 0x6006604e (.alu .add 10 20 9) using loaded
  rw [RV32Memory.store_next ⟨10, 0, 0⟩]
  case notReg =>
    change fetchInst _ 0x60066052 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl
  case decoded =>
    change RV32Memory.storeAt _ 0x60066052 = _
    simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, loaded]; rfl
  case permitted => simpa [RV32Memory.Store.address, execute, Op.eval, State.read, State.write, base] using permit
  regStep 0x60066056 (.addi 9 1) using loaded
  regStep 0x60066058 (.equality false true 9 19 32) using loaded
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute, Op.eval,
    State.read, State.write, base, limit]
  refine ⟨_, ⟨?_, rfl⟩, rfl, limit, base, ?_⟩
  · split <;> simp_all
  · intro reg member
    have disjoint : ∀ r : Reg, (r = 2 ∨ r = 3 ∨ r = 4 ∨ 21 ≤ r ∧ r ≤ 27) →
        r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 1 ∧ r ≠ 11 ∧ r ≠ 8 := by decide
    have unchanged := disjoint reg member
    simp [unchanged]

end LeanKey.Machine.SealSuffix

#print axioms LeanKey.Machine.SealSuffix.iteration
