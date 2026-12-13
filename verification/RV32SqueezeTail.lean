import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeTail

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006593a = some (.compact .add 18 0 8) ∧
  fetchInst fetch 0x6006593c = some (.addi 24 1) ∧
  fetchInst fetch 0x6006593e = none ∧ storeAt fetch 0x6006593e = some ⟨25, 10, 0⟩ ∧
  fetchInst fetch 0x60065942 = some (.compact .add 20 0 8) ∧
  fetchInst fetch 0x60065944 = some (.immediate 10 0 136) ∧
  fetchInst fetch 0x60065948 = some (.equality false false 24 10 (0 - 0x116)) ∧
  fetchInst fetch 0x60065832 = some (.addi 9 1) ∧
  fetchInst fetch 0x60065834 = none ∧ storeAt fetch 0x60065834 = none ∧
  stackAt fetch 0x60065834 = some ⟨false, 10, 16⟩ ∧
  fetchInst fetch 0x60065836 = some (.compact .add 10 10 9) ∧
  fetchInst fetch 0x60065838 = some (.addi 25 1) ∧
  fetchInst fetch 0x6006583a = some (.equality false true 10 15 0x11a)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def saved (live : Reg → UInt32) (data : Bytes) := put data (live 25) (live 10).toUInt8

theorem load_saved (live : Reg → UInt32) (data : Bytes)
    (apart : ∀ j : Fin 4, live 2 + 16 + j.val.toUInt32 ≠ live 25) :
    RV32Word.load (saved live data) (live 2 + 16) = RV32Word.load data (live 2 + 16) := by
  apply RV32Word.load_congr
  · apply ite_eq_right
    simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using (apart 0)
  · exact ite_eq_right (apart 1)
  · exact ite_eq_right (apart 2)
  · exact ite_eq_right (apart 3)

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 25 then live 25 + 1 else if r = 10 then (0 - 50) + (live 9 + 1)
  else if r = 9 then live 9 + 1 else if r = 20 then live 8
  else if r = 24 then live 24 + 1 else if r = 18 then live 8 else live r

private theorem bounds : ∀ i : Fin 50, i.val.toUInt32 + 1 ≠ 136 ∧
    ((0 - 50 : UInt32) + (i.val.toUInt32 + 1 + 1) = 1 ↔ i.val = 49) := by decide +kernel

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : Bytes) (i : Fin 50) (index : live 24 = i.val.toUInt32)
    (count : live 9 = i.val.toUInt32 + 1) (one : live 15 = 1)
    (writable : allowed (live 25) = true) (readable : wordAllowed allowed (live 2 + 16) = true)
    (slot : RV32Word.load (saved live data) (live 2 + 16) = 0 - 50) :
    RV32Memory.run fetch allowed 11 ⟨⟨0x6006593a, live⟩, data⟩ =
      some ⟨⟨if i.val = 49 then 0x60065954 else 0x6006583e, registers live⟩, saved live data⟩ := by
  obtain ⟨base18, inc24, nr, store, base20, limit, rate, inc9, nr16, ns16, reload,
    add, inc25, branch⟩ := code
  rw [reg_next _ base18, reg_next _ inc24, store_next _ nr store (by
    simpa [Store.address, execute, State.read, State.write] using writable),
    reg_next _ base20, reg_next _ limit, reg_next _ rate]
  have early : live 24 + 1 ≠ 136 := index ▸ (bounds i).1
  simp [execute, State.read, State.write, Op.eval, write, Store.address, early]
  rw [reg_next _ inc9, stack_next _ nr16 ns16 reload (by exact readable),
    reg_next _ add, reg_next _ inc25, reg_next _ branch]
  change RV32Word.load (put data (live 25) (live 10).toUInt8) (live 2 + 16) = _ at slot
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
    slot, one, saved]
  constructor
  · rw [count]
    have test : (-50 : UInt32) + (i.val.toUInt32 + 1 + 1) = 1 ↔ i.val = 49 := (bounds i).2
    simp only [test]
    split <;> rfl
  · funext r
    by_cases zero : r = 0
    · subst r; rfl
    simp (config := { contextual := true }) [registers, zero]

end LeanKey.Machine.SqueezeTail

#print axioms LeanKey.Machine.SqueezeTail.Code
#print axioms LeanKey.Machine.SqueezeTail.run
#print axioms LeanKey.Machine.SqueezeTail.load_saved
