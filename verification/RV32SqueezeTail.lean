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

def steps (pos : Fin 136) : Nat := if pos.val = 135 then 6 else 11

def target (pos : Fin 136) (j len : UInt32) : UInt32 :=
  if pos.val = 135 then 0x6006594c else if j + 1 < len then 0x6006583e else 0x60065954

private def boundaryRegs (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 10 then 136 else if r = 20 then live 8
  else if r = 24 then live 24 + 1 else if r = 18 then live 8 else live r

def registers (pos : Fin 136) (len : UInt32) (live : Reg → UInt32) : Reg → UInt32 :=
  if pos.val = 135 then boundaryRegs live else fun r =>
  if r = 25 then live 25 + 1 else if r = 10 then (0 - len) + (live 9 + 1)
  else if r = 9 then live 9 + 1 else boundaryRegs live r

private theorem rateTest : ∀ pos : Fin 136, pos.val.toUInt32 + 1 = 136 ↔ pos.val = 135 := by
  decide +kernel

private theorem lengthTest (j len : UInt32) (inside : j < len) (bound : len ≤ 65536) :
    -len + (j + 1 + 1) = 1 ↔ ¬j + 1 < len := by
  rw [← UInt32.add_assoc]
  change -len + (j + 1) + 1 = (0 : UInt32) + 1 ↔ _
  rw [UInt32.add_left_inj]
  have equal : -len + (j + 1) = 0 ↔ j + 1 = len := by
    rw [UInt32.add_comm, ← UInt32.sub_eq_add_neg]
    constructor
    · intro h
      simpa only [UInt32.sub_add_cancel, UInt32.zero_add] using congrArg (· + len) h
    · intro h
      rw [h, UInt32.sub_self]
  rw [equal, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj, UInt32.toNat_add]
  change j.toNat < len.toNat at inside
  change len.toNat ≤ 65536 at bound
  change (j.toNat + 1) % 4294967296 = len.toNat ↔ ¬(j.toNat + 1) % 4294967296 < len.toNat
  rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro eq; rw [eq]; exact Nat.lt_irrefl _
  · intro noMore; exact Nat.le_antisymm inside (Nat.le_of_not_gt noMore)

private theorem prefixRun {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (pos : Fin 136) (index : live 24 = pos.val.toUInt32)
    (writable : allowed (live 25) = true) :
    RV32Memory.run fetch allowed 6 ⟨⟨0x6006593a, live⟩, data⟩ =
      some ⟨⟨if pos.val = 135 then 0x6006594c else 0x60065832, boundaryRegs live⟩, saved live data⟩ := by
  obtain ⟨base18, inc24, nr, store, base20, limit, rate, _⟩ := code
  rw [reg_next _ base18, reg_next _ inc24, store_next _ nr store (by
    simpa [Store.address, execute, State.read, State.write] using writable),
    reg_next _ base20, reg_next _ limit, reg_next _ rate]
  simp [RV32Memory.run, execute, State.read, State.write, Op.eval, write, Store.address, saved]
  constructor
  · rw [index]
    simp only [rateTest]
    split <;> rfl
  · funext r
    by_cases zero : r = 0
    · subst r; rfl
    simp [boundaryRegs, zero]

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : Bytes) (pos : Fin 136) (j len : UInt32) (inside : j < len) (bound : len ≤ 65536)
    (index : live 24 = pos.val.toUInt32) (count : live 9 = j + 1) (one : live 15 = 1)
    (writable : allowed (live 25) = true) (readable : wordAllowed allowed (live 2 + 16) = true)
    (slot : RV32Word.load (saved live data) (live 2 + 16) = 0 - len) :
    RV32Memory.run fetch allowed (steps pos) ⟨⟨0x6006593a, live⟩, data⟩ =
      some ⟨⟨target pos j len, registers pos len live⟩, saved live data⟩ := by
  have first := prefixRun code allowed live data pos index writable
  by_cases boundary : pos.val = 135
  · simpa only [steps, target, registers, boundary, ite_true] using first
  simp only [boundary, ite_false] at first
  obtain ⟨_, _, _, _, _, _, _, inc9, nr16, ns16, reload, add, inc25, branch⟩ := code
  rw [show steps pos = 6 + 5 by simp [steps, boundary], RV32Memory.run_append first 5,
    reg_next _ inc9, stack_next _ nr16 ns16 reload (by exact readable),
    reg_next _ add, reg_next _ inc25, reg_next _ branch]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
    boundaryRegs, slot, one, target, boundary]
  constructor
  · rw [count]
    simp only [lengthTest j len inside bound]
    by_cases more : j + 1 < len <;> simp [more]
  · funext r
    by_cases zero : r = 0
    · subst r; simp [registers, boundary, boundaryRegs]
    by_cases r10 : r = 10
    · subst r; simp [registers, boundary]
    by_cases r9 : r = 9
    · subst r; simp [registers, boundary]
    simp (config := { contextual := true }) [registers, boundaryRegs, boundary, zero, r10, r9]

end LeanKey.Machine.SqueezeTail

#print axioms LeanKey.Machine.SqueezeTail.Code
#print axioms LeanKey.Machine.SqueezeTail.run
#print axioms LeanKey.Machine.SqueezeTail.load_saved
