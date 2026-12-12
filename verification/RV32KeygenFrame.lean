import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.KeygenFrame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

/-- The first ten bytes of `l_LeanKey_Fast_keygenF` at `KeygenCall.target`. -/
def header : List UInt8 :=
  [0x41, 0x11, 0x06, 0xc6, 0x22, 0xc4, 0x26, 0xc2, 0x4a, 0xc0]

abbrev Regs := Frame.Regs

def sp (regs : Regs) := regs 2 + 0xfffffff0

def pushed (regs : Regs) : Regs := fun reg => if reg = 2 then sp regs else regs reg

theorem pushed_other (regs : Regs) (reg : Reg) (other : reg ≠ 2) :
    pushed regs reg = regs reg := by simp [pushed, other]

def saved (regs : Regs) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let first := RV32Word.store data (sp regs + 12) (regs 1)
  let second := RV32Word.store first (sp regs + 8) (regs 8)
  let third := RV32Word.store second (sp regs + 4) (regs 9)
  RV32Word.store third (sp regs) (regs 18)

def Accessible (allowed : Writable) (regs : Regs) : Prop :=
  wordAllowed allowed (sp regs + 12) = true ∧ wordAllowed allowed (sp regs + 8) = true ∧
    wordAllowed allowed (sp regs + 4) = true ∧ wordAllowed allowed (sp regs) = true

local macro "stackInsn " op:term " with " bytes:ident " via " access:ident : tactic =>
  `(tactic| (rw [RV32Memory.stack_next $op]
             case notReg =>
               try simp [stackExec, execute, State.write]
               simp only [fetchInst, halfword, UInt32.reduceAdd,
                 UInt32.add_assoc, ($bytes)]; rfl
             case notByte =>
               try simp [stackExec, execute, State.write]
               simp only [RV32Memory.storeAt, halfword,
                 UInt32.reduceAdd, UInt32.add_assoc, ($bytes)]; rfl
             case decoded =>
               try simp [stackExec, execute, State.write]
               simp only [RV32Memory.stackAt, halfword,
                 UInt32.reduceAdd, UInt32.add_assoc, ($bytes)]; rfl
             case permitted =>
               simpa [stackExec, StackOp.address, execute, State.read, State.write, sp, *] using $access))

set_option maxRecDepth 4096

theorem enter {fetch : Fetch} (loaded : Loaded fetch KeygenCall.target header) (regs : Regs) (data : RV32Memory.Bytes)
    (allowed : Writable) (access : Accessible allowed regs) :
    RV32Memory.run fetch allowed 5 ⟨⟨KeygenCall.target, regs⟩, data⟩ =
      some ⟨⟨0x6007083a, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨ra, save0, save1, save2⟩ := access
  simp only [Loaded, header, KeygenCall.target, UInt32.reduceAdd] at loaded
  unfold KeygenCall.target
  rw [RV32Memory.reg_next (.addi 2 0xfffffff0) (by
    change fetchInst fetch 0x60070830 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    exact (by decide +kernel : decode16 0x1141 = some (.addi 2 0xfffffff0)))]
  stackInsn ⟨true, 1, 12⟩ with loaded via ra
  stackInsn ⟨true, 8, 8⟩ with loaded via save0
  stackInsn ⟨true, 9, 4⟩ with loaded via save1
  stackInsn ⟨true, 18, 0⟩ with loaded via save2
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, saved, sp]
  funext reg
  by_cases same : reg = 2 <;> simp [pushed, sp, same]

/-- Every saved stack byte lies above the arena, including under modular addressing. -/
def Separate (regs : Regs) : Prop :=
  ∀ offset : UInt32, offset < 16 → Wipe.limit ≤ sp regs + offset

theorem saved_below (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (below : addr < Wipe.limit) : saved regs data addr = data addr := by
  have different (offset : UInt32) (hi : offset < 16) :
      addr ≠ sp regs + offset := by
    intro same
    rw [same] at below
    exact UInt32.not_lt.mpr (apart offset hi) below
  unfold saved
  rw [RV32Word.store_other, RV32Word.store_other, RV32Word.store_other,
    RV32Word.store_other]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    first
    | guard_target =ₛ addr ≠ sp regs
      simpa only [UInt32.add_zero] using different 0 (by decide)
    | exact different _ (by decide)

theorem saved_arena (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (_inside : Wipe.base ≤ addr) (below : addr < Wipe.limit) :
    saved regs data addr = data addr :=
  saved_below regs data apart addr below

end LeanKey.Machine.KeygenFrame

#print axioms LeanKey.Machine.KeygenFrame.enter
#print axioms LeanKey.Machine.KeygenFrame.pushed_other
#print axioms LeanKey.Machine.KeygenFrame.saved_below
#print axioms LeanKey.Machine.KeygenFrame.saved_arena
