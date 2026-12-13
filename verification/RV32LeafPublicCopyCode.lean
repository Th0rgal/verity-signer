import verification.RV32LeafCopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LeafPublicCopy

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def pc (n : Nat) := (0x6006a2f6 : UInt32) + (32 * n).toUInt32

def Last (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x6006a7d6 ∧ fetchInst fetch 0x6006a7e2 = none ∧
  storeAt fetch 0x6006a7e2 = none ∧ stackAt fetch 0x6006a7e2 = none ∧
  loadAt fetch 0x6006a7e2 = some ⟨9, 8, 739⟩ ∧ CopyBlock.Call fetch 0x6006a7e6 ∧
  fetchInst fetch 0x6006a7f2 = none ∧ storeAt fetch 0x6006a7f2 = none ∧
  stackAt fetch 0x6006a7f2 = some ⟨false, 10, 8⟩ ∧
  fetchInst fetch 0x6006a7f4 = some (.compact .add 10 10 21) ∧
  fetchInst fetch 0x6006a7f6 = none ∧ storeAt fetch 0x6006a7f6 = some ⟨26, 8, 1192⟩

instance (fetch : Fetch) : Decidable (Last fetch) := by unfold Last; infer_instance

def Code (fetch : Fetch) (i : Fin 40) : Prop :=
  if i.val < 39 then LeafCopy.Block fetch (pc i.val) 9 26 8 (700 + i.val.toUInt32) (1153 + i.val.toUInt32)
  else Last fetch

instance (fetch : Fetch) (i : Fin 40) : Decidable (Code fetch i) := by unfold Code; split <;> infer_instance

def lastRegs (live : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 10 then RV32Word.load data (live 2 + 8) + live 21
  else LeafCopy.registers live 0x6006a7f2 8 (data (live 9 + 739)) r

theorem lastRun {fetch : Fetch} (code : Last fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes)
    (read : allowed (live 9 + 739) = true) (write : allowed (live 26 + 1192) = true)
    (stack : wordAllowed allowed (live 2 + 8) = true) :
    RV32Memory.run fetch allowed 20 ⟨⟨0x6006a7d6, live⟩, data⟩ =
      some ⟨⟨0x6006a7fa, lastRegs live data⟩, put data (live 26 + 1192) (data (live 9 + 739))⟩ := by
  obtain ⟨call, nr, ns, nt, lb, call', nr', ns', lw, add, nr'', sb⟩ := code
  rw [show 20 = 8 + 12 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime call live) allowed data) 12,
    load_next _ nr ns nt lb (by exact read)]
  change RV32Memory.run fetch allowed (8 + 3) ⟨⟨0x6006a7e6, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call' _) allowed _) 3,
    stack_next _ nr' ns' lw (by exact stack), reg_next _ add, store_next _ nr'' sb (by exact write)]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, RV32Memory.write, Store.address,
    Load.address, State.read, State.write, Wipe.called]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  by_cases tmp : r = 8
  · subst r; rfl
  by_cases a0 : r = 10
  · subst r; rfl
  by_cases a1 : r = 11
  · subst r; rfl
  by_cases ra : r = 1
  · subst r; rfl
  simp [lastRegs, LeafCopy.registers, Wipe.called, *]

end LeanKey.Machine.LeafPublicCopy

#print axioms LeanKey.Machine.LeafPublicCopy.Code
#print axioms LeanKey.Machine.LeafPublicCopy.lastRun
