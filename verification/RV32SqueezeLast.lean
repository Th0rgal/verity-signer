import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeLast

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) :=
  fetchInst fetch 0x600658d4 = some (.aluImm .or 10 24 7) ∧
  fetchInst fetch 0x600658d8 = some (.compact .add 8 0 18) ∧
  fetchInst fetch 0x600658da = some (.compact .add 10 10 18) ∧
  fetchInst fetch 0x600658dc = none ∧ storeAt fetch 0x600658dc = none ∧
  stackAt fetch 0x600658dc = none ∧ loadAt fetch 0x600658dc = some ⟨10, 18, 0⟩ ∧
  CopyBlock.Call fetch 0x600658e0 ∧
  fetchInst fetch 0x600658ec = some (.li 15 1) ∧
  fetchInst fetch 0x600658ee = none ∧ storeAt fetch 0x600658ee = none ∧
  stackAt fetch 0x600658ee = some ⟨false, 10, 24⟩ ∧
  fetchInst fetch 0x600658f0 = some (.equality false true 10 15 0x84)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def address (live : Reg → UInt32) := (live 24 ||| 7) + live 18

def registers (live : Reg → UInt32) (data : Bytes) (reg : Reg) :=
  if reg = 10 then RV32Word.load data (live 2 + 24)
  else if reg = 15 then 1
  else if reg = 18 then (data (address live)).toUInt32
  else if reg = 8 then live 18
  else Wipe.called live 0x600658ec reg

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes)
    (byte : allowed (address live) = true) (word : wordAllowed allowed (live 2 + 24) = true)
    (guardOk : RV32Word.load data (live 2 + 24) ≠ 1) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x600658d4, live⟩, data⟩ =
      some ⟨⟨0x600658f4, registers live data⟩, data⟩ := by
  obtain ⟨mask, copy, add, nr, ns, nw, read, call, one, nreg, nstore, reload, gate⟩ := code
  rw [reg_next _ mask, reg_next _ copy, reg_next _ add,
    load_next _ nr ns nw read (by
      simpa [Load.address, execute, Op.eval, State.read, State.write, address] using byte)]
  change RV32Memory.run fetch allowed (8 + 3) ⟨⟨0x600658e0, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 3,
    reg_next _ one, stack_next _ nreg nstore reload (by exact word), reg_next _ gate]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, stackExec, StackOp.address,
    Load.address, Wipe.called, guardOk]
  funext reg
  by_cases zero : reg = 0
  · subst reg; rfl
  by_cases ten : reg = 10
  · subst reg; rfl
  by_cases fifteen : reg = 15
  · subst reg; rfl
  by_cases eighteen : reg = 18
  · subst reg; rfl
  by_cases eight : reg = 8
  · subst reg; rfl
  simp [registers, Wipe.called, zero, ten, fifteen, eighteen, eight]

theorem offsets (index : Fin 50) :
    (index.val.toUInt32 ||| 7) = (index.val.toUInt32 &&& 0xfffffff8) + 7 ∧
    0xffff01b0 + (index.val.toUInt32 + 1) ≠ 1 := by
  revert index; decide +kernel

end LeanKey.Machine.SqueezeLast

#print axioms LeanKey.Machine.SqueezeLast.run
#print axioms LeanKey.Machine.SqueezeLast.offsets
