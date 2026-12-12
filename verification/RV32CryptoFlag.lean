import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.CryptoFlag

open LeanNative LeanNative.RV32Leaf

def Region (fetch : Fetch) (pc success : UInt32) : Prop :=
  fetchInst fetch pc = some (.compact .add 9 0 10) ∧
  BoxCall.Code fetch (pc + 2) 0xfffee000 (Wipe.boxPC - (pc + 6 + 0xfffee000)) ∧
  fetchInst fetch (pc + 14) = some (.equality false false 9 8 (0x60073f3e - (pc + 14))) ∧
  fetchInst fetch (pc + 18) = none ∧ RV32Memory.storeAt fetch (pc + 18) = none ∧
  RV32Memory.stackAt fetch (pc + 18) = none ∧
  RV32Memory.loadAt fetch (pc + 18) = some ⟨8, 10, 0x286⟩ ∧
  fetchInst fetch (pc + 22) = some (.equality true true 10 0 (success - (pc + 22))) ∧
  BoxCall.Code fetch (pc + 24) 0xfffee000 (Wipe.boxPC - (pc + 28 + 0xfffee000))

instance (fetch : Fetch) (pc success : UInt32) : Decidable (Region fetch pc success) := by
  unfold Region
  infer_instance

def Layout (fetch : Fetch) : Prop :=
  Region fetch 0x60073ed6 0x60073fda ∧ Region fetch 0x60073fec 0x6007403c

instance (fetch : Fetch) : Decidable (Layout fetch) := by unfold Layout; infer_instance

theorem run {fetch : Fetch} {pc success : UInt32} (code : Region fetch pc success)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : RV32Memory.Writable)
    (access : allowed (Wipe.base + 0x286) = true) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (ptr : regs 10 = Wipe.base) (saved : regs 8 = Wipe.base) :
    ∃ last, RV32Memory.run fetch allowed (if data (Wipe.base + 0x286) = 0 then 12 else 20)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨if data (Wipe.base + 0x286) = 0 then success else pc + 36,
        last⟩, data⟩ ∧ Preserved regs last := by
  obtain ⟨move, first, check, nr, ns, nt, load, branch, failure⟩ := code
  let moved := execute ⟨pc, regs⟩ (.compact .add 9 0 10)
  let middle := Wipe.called moved.regs (pc + 14)
  have checked : RV32Leaf.run fetch 10 ⟨pc, regs⟩ = some ⟨pc + 18, middle⟩ := by
    rw [run_next (inst := .compact .add 9 0 10) move]
    change RV32Leaf.run fetch 9 ⟨pc + 2, moved.regs⟩ = _
    rw [run_append (BoxCall.call runtime first moved.regs) 1]
    rw [run_next (inst := .equality false false 9 8 _) (by simpa [UInt32.add_assoc] using check)]
    simp [RV32Leaf.run, execute, moved, middle, State.read, State.write, Wipe.called, Op.eval,
      ptr, saved, UInt32.add_assoc]
  let output := (State.mk (pc + 22) middle).write 10 (data (Wipe.base + 0x286)).toUInt32
  have same : middle 8 = Wipe.base := by simpa [middle, moved, execute, State.write, Wipe.called] using saved
  have flag : RV32Memory.run fetch allowed 2 ⟨⟨pc + 18, middle⟩, data⟩ =
      some ⟨⟨if data (Wipe.base + 0x286) = 0 then success else pc + 24, output.regs⟩, data⟩ := by
    rw [RV32Memory.load_next ⟨8, 10, 0x286⟩]
    case notReg => exact nr
    case notByte => exact ns
    case notStack => exact nt
    case decoded => exact load
    case permitted => simpa [RV32Memory.Load.address, State.read, same] using access
    rw [RV32Memory.reg_next (.equality true true 10 0 _) (by
      simpa [RV32Memory.readByte, State.write, UInt32.add_assoc] using branch)]
    have zero : (data (Wipe.base + 0x286)).toUInt32 = 0 ↔ data (Wipe.base + 0x286) = 0 :=
      @UInt8.toUInt32_inj _ (0 : UInt8)
    by_cases h : data (Wipe.base + 0x286) = 0 <;>
      simp [RV32Memory.run, RV32Memory.readByte, RV32Memory.Load.address, execute, State.read,
        State.write, output, same, zero, h, UInt32.add_assoc]
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  have ran := (RV32Memory.run_append (RV32Memory.lift_run checked allowed data) 2).trans flag
  by_cases h : data (Wipe.base + 0x286) = 0
  · simp only [ite_eq_left h] at ran ⊢
    exact ⟨_, ran, by provePreserved⟩
  · simp only [ite_eq_right h] at ran ⊢
    have call := RV32Memory.lift_run (BoxCall.call runtime failure output.regs) allowed data
    rw [UInt32.add_assoc] at call
    exact ⟨_, (RV32Memory.run_append ran 8).trans call, by provePreserved⟩

end LeanKey.Machine.CryptoFlag

#print axioms LeanKey.Machine.CryptoFlag.run
