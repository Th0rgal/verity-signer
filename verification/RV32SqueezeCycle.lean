import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeCycle

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006594c = none ∧ storeAt fetch 0x6006594c = none ∧
  stackAt fetch 0x6006594c = some ⟨false, 10, 12⟩ ∧
  fetchInst fetch 0x6006594e = some (.branch true 9 10 (0 - 0x12e)) ∧
  fetchInst fetch 0x60065820 = some (.compact .add 10 0 18) ∧
  fetchInst fetch 0x60065822 = some (.li 11 0) ∧
  fetchInst fetch 0x60065824 = some (.auipc 1 0xffffd000) ∧
  fetchInst fetch 0x60065828 = some (.jalr 1 1 0xfffffc2a)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006582c else if r = 10 then live 18 else if r = 11 then 0 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (access : wordAllowed allowed (live 2 + 12) = true)
    (more : live 9 < RV32Word.load data (live 2 + 12)) :
    RV32Memory.run fetch allowed 6 ⟨⟨0x6006594c, live⟩, data⟩ =
      some ⟨⟨0x6006244e, registers live⟩, data⟩ := by
  obtain ⟨nr, ns, reload, branch, move, zero, upper, jump⟩ := code
  rw [stack_next _ nr ns reload (by exact access), reg_next _ branch]
  simp [stackExec, StackOp.address, execute, State.read, State.write, more]
  rw [reg_next _ move, reg_next _ zero, reg_next _ upper, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  refine ⟨rfl, ?_⟩
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers]
  rfl

abbrev MoveCode (fetch : Fetch) := fetchInst fetch 0x60065952 = some (.compact .add 20 0 18)

def finishRegisters (live : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 10 then RV32Word.load data (live 2 + 12) else live r

theorem finish {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (access : wordAllowed allowed (live 2 + 12) = true)
    (done_ : ¬ live 9 < RV32Word.load data (live 2 + 12)) :
    RV32Memory.run fetch allowed 2 ⟨⟨0x6006594c, live⟩, data⟩ =
      some ⟨⟨0x60065952, finishRegisters live data⟩, data⟩ := by
  obtain ⟨nr, ns, reload, branch, _⟩ := code
  rw [stack_next _ nr ns reload (by exact access), reg_next _ branch]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, done_]
  funext r
  by_cases h : r = 10
  · subst r; rfl
  · simp [finishRegisters, h]

def ResumeCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006582c = some (.li 15 1) ∧
  fetchInst fetch 0x6006582e = some (.compact .add 20 0 10) ∧
  fetchInst fetch 0x60065830 = some (.li 24 0) ∧
  fetchInst fetch 0x60065832 = some (.addi 9 1) ∧
  fetchInst fetch 0x60065834 = none ∧ storeAt fetch 0x60065834 = none ∧
  stackAt fetch 0x60065834 = some ⟨false, 10, 16⟩ ∧
  fetchInst fetch 0x60065836 = some (.compact .add 10 10 9) ∧
  fetchInst fetch 0x60065838 = some (.addi 25 1) ∧
  fetchInst fetch 0x6006583a = some (.equality false true 10 15 0x11a)

instance (fetch : Fetch) : Decidable (ResumeCode fetch) := by unfold ResumeCode; infer_instance

def testValue (live : Reg → UInt32) (data : Bytes) : UInt32 :=
  RV32Word.load data (live 2 + 16) + (live 9 + 1)

theorem testValue_ne_one {live : Reg → UInt32} {data : Bytes} {len : UInt32}
    (more : live 9 < len) (slot : RV32Word.load data (live 2 + 16) = -len) :
    testValue live data ≠ 1 := by
  intro eq
  have n := congrArg UInt32.toNat eq
  simp only [testValue, slot, UInt32.toNat_add, UInt32.toNat_neg, UInt32.reduceToNat] at n
  change (live 9).toNat < len.toNat at more
  have := len.toNat_lt
  change ((4294967296 - len.toNat) % 4294967296 + ((live 9).toNat + 1) % 4294967296) % 4294967296 = 1 at n
  omega

def resumeRegisters (live : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 9 then live 9 + 1 else if r = 10 then testValue live data else if r = 15 then 1
  else if r = 20 then live 10 else if r = 24 then 0 else if r = 25 then live 25 + 1 else live r

theorem resumeRun {fetch : Fetch} (code : ResumeCode fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (access : wordAllowed allowed (live 2 + 16) = true) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x6006582c, live⟩, data⟩ =
      some ⟨⟨if testValue live data = 1 then 0x60065954 else 0x6006583e,
        resumeRegisters live data⟩, data⟩ := by
  obtain ⟨one, move, zero, count, nr, ns, reload, add, dest, branch⟩ := code
  rw [reg_next _ one, reg_next _ move, reg_next _ zero, reg_next _ count,
    stack_next _ nr ns reload (by exact access), reg_next _ add, reg_next _ dest, reg_next _ branch]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write, testValue]
  constructor
  · split <;> simp [*]
  · funext r
    repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [resumeRegisters, testValue]

end LeanKey.Machine.SqueezeCycle

#print axioms LeanKey.Machine.SqueezeCycle.run
#print axioms LeanKey.Machine.SqueezeCycle.resumeRun

#print axioms LeanKey.Machine.SqueezeCycle.finish
#print axioms LeanKey.Machine.SqueezeCycle.testValue_ne_one
