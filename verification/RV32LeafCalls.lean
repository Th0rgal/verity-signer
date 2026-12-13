import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LeafCalls

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

namespace SeedSponge

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006a2a6 = some (.li 10 31) ∧
  fetchInst fetch 0x6006a2a8 = some (.immediate 11 0 700) ∧
  fetchInst fetch 0x6006a2ac = some (.immediate 12 0 72) ∧
  fetchInst fetch 0x6006a2b0 = some (.immediate 14 0 648) ∧
  fetchInst fetch 0x6006a2b4 = some (.compact .add 13 0 22) ∧
  fetchInst fetch 0x6006a2b6 = some (.compact .add 15 0 9) ∧
  fetchInst fetch 0x6006a2b8 = some (.auipc 1 0xffffb000) ∧
  fetchInst fetch 0x6006a2bc = some (.jalr 1 1 0xfffffb1e)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006a2c0 else
  if r = 10 then 31 else
  if r = 11 then 700 else
  if r = 12 then 72 else
  if r = 13 then live 22 else
  if r = 14 then 648 else
  if r = 15 then live 9 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x6006a2a6, live⟩, data⟩ =
      some ⟨⟨0x60064dd6, registers live⟩, data⟩ := by
  obtain ⟨arg10, arg11, arg12, arg14, arg13, arg15, upper, jump⟩ := code
  rw [reg_next _ arg10, reg_next _ arg11, reg_next _ arg12,
    reg_next _ arg14, reg_next _ arg13, reg_next _ arg15,
    reg_next _ upper, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers]

end SeedSponge

namespace SecondAddress

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006a2c0 = some (.compact .add 11 0 20) ∧
  fetchInst fetch 0x6006a2c2 = some (.compact .add 12 0 19) ∧
  fetchInst fetch 0x6006a2c4 = some (.li 13 0) ∧
  fetchInst fetch 0x6006a2c6 = some (.compact .add 14 0 25) ∧
  fetchInst fetch 0x6006a2c8 = some (.li 15 0) ∧
  fetchInst fetch 0x6006a2ca = some (.li 16 0) ∧
  fetchInst fetch 0x6006a2cc = some (.auipc 1 0xffffb000) ∧
  fetchInst fetch 0x6006a2d0 = some (.jalr 1 1 0x7a0)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006a2d4 else
  if r = 11 then live 20 else
  if r = 12 then live 19 else
  if r = 13 then 0 else
  if r = 14 then live 25 else
  if r = 15 then 0 else
  if r = 16 then 0 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x6006a2c0, live⟩, data⟩ =
      some ⟨⟨0x60065a6c, registers live⟩, data⟩ := by
  obtain ⟨arg11, arg12, arg13, arg14, arg15, arg16, upper, jump⟩ := code
  rw [reg_next _ arg11, reg_next _ arg12, reg_next _ arg13,
    reg_next _ arg14, reg_next _ arg15, reg_next _ arg16,
    reg_next _ upper, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers]

end SecondAddress

namespace WotsChains

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006a2d4 = some (.compact .add 10 0 9) ∧
  fetchInst fetch 0x6006a2d6 = some (.li 11 0) ∧
  fetchInst fetch 0x6006a2d8 = some (.li 12 0) ∧
  fetchInst fetch 0x6006a2da = some (.auipc 1 0xffffc000) ∧
  fetchInst fetch 0x6006a2de = some (.jalr 1 1 0xfffffdf4)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006a2e2 else
  if r = 10 then live 9 else
  if r = 11 then 0 else
  if r = 12 then 0 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x6006a2d4, live⟩, data⟩ =
      some ⟨⟨0x600660ce, registers live⟩, data⟩ := by
  obtain ⟨arg10, arg11, arg12, upper, jump⟩ := code
  rw [reg_next _ arg10, reg_next _ arg11, reg_next _ arg12,
    reg_next _ upper, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers]

end WotsChains

namespace ThirdAddress

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006a2e2 = some (.li 13 1) ∧
  fetchInst fetch 0x6006a2e4 = some (.compact .add 11 0 20) ∧
  fetchInst fetch 0x6006a2e6 = some (.compact .add 12 0 19) ∧
  fetchInst fetch 0x6006a2e8 = some (.compact .add 14 0 25) ∧
  fetchInst fetch 0x6006a2ea = some (.li 15 0) ∧
  fetchInst fetch 0x6006a2ec = some (.li 16 0) ∧
  fetchInst fetch 0x6006a2ee = some (.auipc 1 0xffffb000) ∧
  fetchInst fetch 0x6006a2f2 = some (.jalr 1 1 0x77e)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006a2f6 else
  if r = 11 then live 20 else
  if r = 12 then live 19 else
  if r = 13 then 1 else
  if r = 14 then live 25 else
  if r = 15 then 0 else
  if r = 16 then 0 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x6006a2e2, live⟩, data⟩ =
      some ⟨⟨0x60065a6c, registers live⟩, data⟩ := by
  obtain ⟨arg13, arg11, arg12, arg14, arg15, arg16, upper, jump⟩ := code
  rw [reg_next _ arg13, reg_next _ arg11, reg_next _ arg12,
    reg_next _ arg14, reg_next _ arg15, reg_next _ arg16,
    reg_next _ upper, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers]

end ThirdAddress

end LeanKey.Machine.LeafCalls

#print axioms LeanKey.Machine.LeafCalls.SeedSponge.run
#print axioms LeanKey.Machine.LeafCalls.SecondAddress.run
#print axioms LeanKey.Machine.LeafCalls.WotsChains.run
#print axioms LeanKey.Machine.LeafCalls.ThirdAddress.run
