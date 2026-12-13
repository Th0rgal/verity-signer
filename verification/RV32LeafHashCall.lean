import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LeafHashCall

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006a7fa = some (.branch true 10 27 0xfffff67c) ∧
  fetchInst fetch 0x6006a7fe = some (.li 10 1) ∧
  fetchInst fetch 0x6006a800 = some (.immediate 12 0 688) ∧
  fetchInst fetch 0x6006a804 = some (.li 14 18) ∧
  fetchInst fetch 0x6006a806 = some (.compact .add 11 0 23) ∧
  fetchInst fetch 0x6006a808 = some (.compact .add 13 0 21) ∧
  fetchInst fetch 0x6006a80a = some (.compact .add 15 0 9) ∧
  fetchInst fetch 0x6006a80c = some (.auipc 1 0xffffa000) ∧
  fetchInst fetch 0x6006a810 = some (.jalr 1 1 0x5ca)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006a814 else
  if r = 10 then 1 else
  if r = 11 then live 23 else
  if r = 12 then 688 else
  if r = 13 then live 21 else
  if r = 14 then 18 else
  if r = 15 then live 9 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (valid : live 27 ≤ live 10) :
    RV32Memory.run fetch allowed 9 ⟨⟨0x6006a7fa, live⟩, data⟩ =
      some ⟨⟨0x60064dd6, registers live⟩, data⟩ := by
  obtain ⟨branch, arg10, arg12, arg14, arg11, arg13, arg15, upper, jump⟩ := code
  rw [reg_next _ branch]
  simp [execute, State.read, UInt32.not_lt.mpr valid]
  rw [reg_next _ arg10, reg_next _ arg12, reg_next _ arg14,
    reg_next _ arg11, reg_next _ arg13, reg_next _ arg15,
    reg_next _ upper, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers]

theorem first {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (word : UInt32)
    (sum : live 10 = word + live 21) (slot : word = 0xffff0011)
    (dst : live 21 = 28648) (limit : live 27 = 0xffff01a1) :
    RV32Memory.run fetch allowed 9 ⟨⟨0x6006a7fa, live⟩, data⟩ =
      some ⟨⟨0x60064dd6, registers live⟩, data⟩ := by
  apply run code
  rw [sum, slot, dst, limit]
  decide

end LeanKey.Machine.LeafHashCall

#print axioms LeanKey.Machine.LeafHashCall.Code
#print axioms LeanKey.Machine.LeafHashCall.run
#print axioms LeanKey.Machine.LeafHashCall.first
