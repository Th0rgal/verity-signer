import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.Clear

open LeanNative LeanNative.RV32Leaf LeanKey.Machine.Wipe
open LeanNative.RV32Memory (Machine Bytes Writable put)

def Setup (fetch : Fetch) (pc : UInt32) : Prop :=
  fetchInst fetch pc = some (.immediate 10 0 base) ∧
  fetchInst fetch (pc + 4) = none ∧ RV32Memory.storeAt fetch (pc + 4) = some ⟨10, 0, 0⟩ ∧
  fetchInst fetch (pc + 8) = some (.immediate 9 10 0) ∧
  fetchInst fetch (pc + 12) = some (.immediate 8 9 1) ∧
  fetchInst fetch (pc + 16) = some (.li 10 65536) ∧
  fetchInst fetch (pc + 18) = some (.compact .add 9 9 10)

def Body (fetch : Fetch) (pc : UInt32) : Prop :=
  BoxCall.Code fetch pc 0xfffee000 (boxPC - (pc + 4 + 0xfffee000)) ∧
  fetchInst fetch (pc + 12) = none ∧ RV32Memory.storeAt fetch (pc + 12) = some ⟨8, 0, 0⟩ ∧
  fetchInst fetch (pc + 16) = some (.addi 8 1) ∧
  fetchInst fetch (pc + 18) = some (.equality false false 8 9 0xffffffee)

def Region (fetch : Fetch) (pc : UInt32) := Setup fetch pc ∧ Body fetch (pc + 20)

instance (fetch : Fetch) (pc : UInt32) : Decidable (Region fetch pc) := by
  unfold Region Setup Body; infer_instance

theorem first {fetch : Fetch} {pc : UInt32} (code : Setup fetch pc) (allowed : Writable)
    (permits : Permits allowed) (regs : Reg → UInt32) (data : Bytes) :
    ∃ next, RV32Memory.run fetch allowed 6 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 20, next⟩, put data base 0⟩ ∧ next 8 = base + 1 ∧ next 9 = limit ∧
      Preserved regs next := by
  obtain ⟨load, notReg, store, copy, inc, size, add⟩ := code
  rw [RV32Memory.reg_next (.immediate 10 0 base) (by exact load)]
  rw [RV32Memory.store_next ⟨10, 0, 0⟩]
  case notReg => exact notReg
  case decoded => exact store
  case permitted =>
    simp [RV32Memory.Store.address, execute, State.read, State.write]
    exact permits base (by decide) (by decide)
  rw [RV32Memory.reg_next (.immediate 9 10 0) (by simpa [execute, RV32Memory.write, UInt32.add_assoc] using copy)]
  rw [RV32Memory.reg_next (.immediate 8 9 1) (by simpa [execute, RV32Memory.write, UInt32.add_assoc] using inc)]
  rw [RV32Memory.reg_next (.li 10 65536) (by simpa [execute, RV32Memory.write, UInt32.add_assoc] using size)]
  rw [RV32Memory.reg_next (.compact .add 9 9 10) (by simpa [execute, RV32Memory.write, UInt32.add_assoc] using add)]
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute, State.read,
    State.write, Op.eval, limit, base, UInt32.add_assoc]
  provePreserved

theorem iteration {fetch : Fetch} {pc : UInt32} (runtime : Loaded fetch boxPC boxBytes)
    (code : Body fetch pc) : Iterates fetch pc (pc + 22) (pc + 12) := by
  intro regs data allowed ok
  obtain ⟨call, notReg, store, inc, branch⟩ := code
  rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call runtime call regs) allowed data) 3]
  rw [RV32Memory.store_next ⟨8, 0, 0⟩]
  case notReg => exact notReg
  case decoded => exact store
  case permitted => simp [RV32Memory.Store.address, State.read, called, ok]
  rw [RV32Memory.reg_next (.addi 8 1) (by simpa [RV32Memory.write, UInt32.add_assoc] using inc)]
  rw [RV32Memory.reg_next (.equality false false 8 9 0xffffffee) (by
    simpa [execute, RV32Memory.write, UInt32.add_assoc] using branch)]
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute,
    State.read, State.write, called, UInt32.add_assoc]
  constructor
  · split <;> simp [*]
  · funext reg
    by_cases same : reg = 8 <;> simp [same, bumped, called]

theorem run {fetch : Fetch} {pc : UInt32} (runtime : Loaded fetch boxPC boxBytes)
    (region : Region fetch pc) (allowed : Writable) (permits : Permits allowed)
    (regs : Reg → UInt32) (data : Bytes) :
    ∃ final, RV32Memory.run fetch allowed 720891 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 42, final⟩, cleared data⟩ ∧ Preserved regs final := by
  obtain ⟨next, began, start, stop, kept⟩ := first region.1 allowed permits regs data
  obtain ⟨final, ended, stable⟩ := clear_tail (iteration runtime region.2) allowed permits next data start stop
  rw [UInt32.add_assoc] at ended
  exact ⟨final, (RV32Memory.run_append began (11 * (65534 + 1))).trans ended, kept.trans stable⟩

end LeanKey.Machine.Clear

#print axioms LeanKey.Machine.Clear.first
#print axioms LeanKey.Machine.Clear.iteration
#print axioms LeanKey.Machine.Clear.run
