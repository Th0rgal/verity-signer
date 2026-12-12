import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.FinishFrame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

/-- The first twelve bytes of `finishDemo` at `Frame.finishPC`. -/
def header : List UInt8 :=
  [0x01, 0x11, 0x06, 0xce, 0x22, 0xcc, 0x26, 0xca, 0x4a, 0xc8, 0x4e, 0xc6]

abbrev Regs := Frame.Regs

def sp (regs : Regs) := regs 2 + 0xffffffe0

def pushed (regs : Regs) : Regs := fun reg => if reg = 2 then sp regs else regs reg

def saved (regs : Regs) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let first := RV32Word.store data (sp regs + 28) (regs 1)
  let second := RV32Word.store first (sp regs + 24) (regs 8)
  let third := RV32Word.store second (sp regs + 20) (regs 9)
  let fourth := RV32Word.store third (sp regs + 16) (regs 18)
  RV32Word.store fourth (sp regs + 12) (regs 19)

def Accessible (allowed : Writable) (regs : Regs) : Prop :=
  wordAllowed allowed (sp regs + 28) = true ∧ wordAllowed allowed (sp regs + 24) = true ∧
    wordAllowed allowed (sp regs + 20) = true ∧ wordAllowed allowed (sp regs + 16) = true ∧
    wordAllowed allowed (sp regs + 12) = true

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

theorem enter {fetch : Fetch} (loaded : Loaded fetch Frame.finishPC header) (regs : Regs) (data : RV32Memory.Bytes)
    (allowed : Writable) (access : Accessible allowed regs) :
    RV32Memory.run fetch allowed 6 ⟨⟨Frame.finishPC, regs⟩, data⟩ =
      some ⟨⟨0x60073aa8, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨ra, save0, save1, save2, save3⟩ := access
  simp only [Loaded, header, Frame.finishPC, UInt32.reduceAdd] at loaded
  unfold Frame.finishPC
  rw [RV32Memory.reg_next (.addi 2 0xffffffe0) (by
    change fetchInst fetch 0x60073a9c = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    exact (by decide +kernel : decode16 0x1101 = some (.addi 2 0xffffffe0)))]
  stackInsn ⟨true, 1, 28⟩ with loaded via ra
  stackInsn ⟨true, 8, 24⟩ with loaded via save0
  stackInsn ⟨true, 9, 20⟩ with loaded via save1
  stackInsn ⟨true, 18, 16⟩ with loaded via save2
  stackInsn ⟨true, 19, 12⟩ with loaded via save3
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, saved, sp]
  funext reg
  by_cases same : reg = 2 <;> simp [pushed, sp, same]

/-- Every saved stack byte lies above the arena, including under modular addressing. -/
def Separate (regs : Regs) : Prop :=
  ∀ offset : UInt32, 12 ≤ offset → offset < 32 → Wipe.limit ≤ sp regs + offset

theorem saved_below (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (below : addr < Wipe.limit) : saved regs data addr = data addr := by
  have different (offset : UInt32) (lo : 12 ≤ offset) (hi : offset < 32) :
      addr ≠ sp regs + offset := by
    intro same
    rw [same] at below
    exact UInt32.not_lt.mpr (apart offset lo hi) below
  unfold saved
  rw [RV32Word.store_other, RV32Word.store_other, RV32Word.store_other,
    RV32Word.store_other, RV32Word.store_other]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    exact different _ (by decide) (by decide)

theorem saved_arena (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (_inside : Wipe.base ≤ addr) (below : addr < Wipe.limit) :
    saved regs data addr = data addr :=
  saved_below regs data apart addr below

end LeanKey.Machine.FinishFrame

#print axioms LeanKey.Machine.FinishFrame.enter
#print axioms LeanKey.Machine.FinishFrame.saved_below
#print axioms LeanKey.Machine.FinishFrame.saved_arena
