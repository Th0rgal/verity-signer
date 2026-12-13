import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.WotsMode

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600660f4 = some (.compact .add 20 0 12) ∧
  fetchInst fetch 0x600660f6 = some (.aluImm .and 8 11 255) ∧
  BoxCall.Code fetch 0x600660fa 0xffffc000 0x346 ∧
  fetchInst fetch 0x60066106 = none ∧ storeAt fetch 0x60066106 = none ∧
  stackAt fetch 0x60066106 = some ⟨true, 8, 16⟩ ∧
  fetchInst fetch 0x60066108 = some (.immediate 10 0 0x61000000) ∧
  fetchInst fetch 0x6006610c = some (.immediate 10 10 0) ∧
  fetchInst fetch 0x60066110 = some (.equality true true 8 0 30) ∧
  fetchInst fetch 0x6006612e = some (.li 11 15) ∧
  fetchInst fetch 0x60066130 = none ∧ storeAt fetch 0x60066130 = none ∧
  stackAt fetch 0x60066130 = some ⟨true, 11, 72⟩ ∧
  fetchInst fetch 0x60066132 = some (.equality false true 18 10 24)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x60066106 else if r = 8 then 0 else if r = 10 then Wipe.base else
  if r = 11 then 15 else if r = 20 then live 12 else live r

def saved (data : Bytes) (sp : UInt32) : Bytes :=
  RV32Word.store (RV32Word.store data (sp + 16) 0) (sp + 72) 15

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes)
    (mode : live 11 = 0) (base : live 18 = Wipe.base)
    (flag : wordAllowed allowed (live 2 + 16) = true)
    (digit : wordAllowed allowed (live 2 + 72) = true) :
    RV32Memory.run fetch allowed 17 ⟨⟨0x600660f4, live⟩, data⟩ =
      some ⟨⟨0x6006614a, registers live⟩, saved data (live 2)⟩ := by
  obtain ⟨mv, mask, call, nr, ns, st, upper, add, branch, li, nr', ns', st', eq⟩ := code
  rw [reg_next _ mv, reg_next _ mask]
  simp [execute, State.read, State.write, Op.eval, mode]
  rw [show 15 = 8 + 7 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed data) 7]
  rw [stack_next _ nr ns st (by exact flag), reg_next _ upper, reg_next _ add, reg_next _ branch]
  simp [stackExec, StackOp.address, execute, State.read, State.write, Wipe.called]
  rw [reg_next _ li, stack_next _ nr' ns' st' (by exact digit), reg_next _ eq]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, base,
    Wipe.base, saved]
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers, Wipe.base]

end LeanKey.Machine.WotsMode

#print axioms LeanKey.Machine.WotsMode.Code
#print axioms LeanKey.Machine.WotsMode.run
