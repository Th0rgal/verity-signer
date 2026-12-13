import verification.RV32IotaTable
import LeanKey.Fast.Permute

set_option autoImplicit false

namespace LeanKey.Machine.IotaCases

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

inductive Action where
  | clear | upper | compact | reload | jump
  | literal (value : UInt32)
  | add (value : UInt32)
  | short (value : UInt32)
  | fromHigh (value : UInt32)

def path (index : Fin 22) : List Action :=
  ([[], [.clear, .reload, .jump], [.upper, .compact, .add 0x8a, .jump],
    [.upper, .literal 0x80008000, .jump], [.clear, .compact, .add 0x8b, .jump],
    [.clear, .literal 0x80000000, .short 1, .jump], [.upper, .literal 0x80008000, .add 0x81, .jump],
    [.upper, .compact, .short 9, .jump], [.clear, .literal 0x8a, .jump],
    [.clear, .literal 0x88, .jump], [.clear, .literal 0x80008000, .short 9, .jump],
    [.clear, .literal 0x80000000, .short 10, .jump], [.clear, .literal 0x80008000, .add 0x8b, .jump],
    [.upper, .literal 0x8b, .jump], [.upper, .compact, .add 0x89, .jump],
    [.upper, .compact, .short 3], [.upper, .compact, .short 2, .jump],
    [.upper, .literal 0x80, .jump], [.clear, .compact, .short 10, .jump],
    [.upper, .fromHigh 10, .jump], [.upper, .literal 0x80008000, .add 0x81, .jump],
    [.upper, .compact, .add 0x80, .jump]] : List (List Action))[index.val]'(by simp)

structure Cursor where
  pc : UInt32
  hi : UInt32
  lo : UInt32
  deriving DecidableEq

def start (index : Fin 22) : Cursor := ⟨IotaTable.target index, 0, 1⟩

def advance (here : Cursor) : Action → Cursor
  | .clear => ⟨here.pc + 2, 0, here.lo⟩
  | .upper => ⟨here.pc + 4, 0x80000000, here.lo⟩
  | .compact => ⟨here.pc + 2, here.hi, 0x8000⟩
  | .reload => ⟨here.pc + 2, here.hi, 0x8082⟩
  | .jump => ⟨0x600624ec, here.hi, here.lo⟩
  | .literal val => ⟨here.pc + 4, here.hi, val⟩
  | .add val => ⟨here.pc + 4, here.hi, here.lo + val⟩
  | .short val => ⟨here.pc + 2, here.hi, here.lo + val⟩
  | .fromHigh val => ⟨here.pc + 4, here.hi, here.hi + val⟩

def check (fetch : Fetch) (pc : UInt32) : Action → Bool
  | .clear => fetchInst fetch pc == some (.li 10 0)
  | .upper => fetchInst fetch pc == some (.immediate 10 0 0x80000000)
  | .compact => fetchInst fetch pc == some (.li 11 0x8000)
  | .reload => decide (fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧
      stackAt fetch pc = some ⟨false, 11, 4⟩)
  | .jump => fetchInst fetch pc == some (.jal 0 (0x600624ec - pc))
  | .literal val => fetchInst fetch pc == some (.immediate 11 0 val)
  | .add val => fetchInst fetch pc == some (.immediate 11 11 val)
  | .short val => fetchInst fetch pc == some (.addi 11 val)
  | .fromHigh val => fetchInst fetch pc == some (.immediate 11 10 val)

def checks (fetch : Fetch) (here : Cursor) : List Action → Bool
  | [] => true
  | action :: rest => check fetch here.pc action && checks fetch (advance here action) rest

def Code (fetch : Fetch) := ∀ index : Fin 22, checks fetch (start index) (path index) = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def finish (index : Fin 22) : Cursor :=
  let rc := Fast.rcF index.val.toUInt32
  ⟨0x600624ec, (rc >>> 32).toUInt32, rc.toUInt32⟩

theorem values : ∀ index : Fin 22, (path index).foldl advance (start index) = finish index := by
  decide +kernel

def registers (regs : Reg → UInt32) (here : Cursor) (reg : Reg) :=
  if reg = 10 then here.hi else if reg = 11 then here.lo else regs reg

theorem one {fetch : Fetch} {here : Cursor} {action : Action} (code : check fetch here.pc action = true)
    {allowed : Writable} (regs : Reg → UInt32) (data : Bytes)
    (access : wordAllowed allowed (regs 2 + 4) = true) (saved : RV32Word.load data (regs 2 + 4) = 0x8082) :
    RV32Memory.run fetch allowed 1 ⟨⟨here.pc, registers regs here⟩, data⟩ =
      some ⟨⟨(advance here action).pc, registers regs (advance here action)⟩, data⟩ := by
  cases action <;> simp only [check, beq_iff_eq, decide_eq_true_eq] at code
  case reload =>
    rw [stack_next _ code.1 code.2.1 code.2.2 (by exact access)]
    simp [RV32Memory.run, stackExec, StackOp.address, State.read, State.write, registers, advance, saved]
    funext reg
    by_cases same : reg = 11 <;> simp [same, registers]
  all_goals
    rw [reg_next _ code]
    simp [RV32Memory.run, execute, State.read, State.write, registers, advance]
  case jump =>
    constructor
    · rw [UInt32.add_comm, UInt32.sub_add_cancel]
    · rfl
  all_goals
    funext reg
    by_cases ten : reg = 10 <;> by_cases eleven : reg = 11 <;> simp [registers, ten, eleven]

theorem trace {fetch : Fetch} {here : Cursor} {actions : List Action}
    (code : checks fetch here actions = true) {allowed : Writable} (regs : Reg → UInt32) (data : Bytes)
    (access : wordAllowed allowed (regs 2 + 4) = true) (saved : RV32Word.load data (regs 2 + 4) = 0x8082) :
    let dest := actions.foldl advance here
    RV32Memory.run fetch allowed actions.length ⟨⟨here.pc, registers regs here⟩, data⟩ =
      some ⟨⟨dest.pc, registers regs dest⟩, data⟩ := by
  induction actions generalizing here with
  | nil => rfl
  | cons action rest ih =>
    simp only [checks, Bool.and_eq_true] at code
    rw [List.length_cons, Nat.add_comm]
    exact (RV32Memory.run_append (one code.1 regs data access saved) rest.length).trans (ih code.2)

theorem run {fetch : Fetch} (code : Code fetch) {allowed : Writable} (index : Fin 22)
    (regs : Reg → UInt32) (data : Bytes) (hi : regs 10 = 0) (lo : regs 11 = 1)
    (access : wordAllowed allowed (regs 2 + 4) = true) (saved : RV32Word.load data (regs 2 + 4) = 0x8082) :
    RV32Memory.run fetch allowed (path index).length ⟨⟨IotaTable.target index, regs⟩, data⟩ =
      some ⟨⟨0x600624ec, registers regs (finish index)⟩, data⟩ := by
  have ran := trace (code index) regs data access saved
  have same : registers regs (start index) = regs := by
    funext reg
    by_cases ten : reg = 10
    · subst reg; exact hi.symm
    by_cases eleven : reg = 11
    · subst reg; exact lo.symm
    simp [registers, ten, eleven]
  dsimp only at ran
  rw [values, same] at ran
  exact ran

end LeanKey.Machine.IotaCases

#print axioms LeanKey.Machine.IotaCases.values
#print axioms LeanKey.Machine.IotaCases.one
#print axioms LeanKey.Machine.IotaCases.trace
#print axioms LeanKey.Machine.IotaCases.run
