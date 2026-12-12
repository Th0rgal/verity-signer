import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.SpongeFrame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

def entry : UInt32 := 0x60064dd6

def header : List UInt8 :=
  [0x5d, 0x71, 0x86, 0xc6, 0xa2, 0xc4, 0xa6, 0xc2, 0xca, 0xc0, 0x4e, 0xde, 0x52, 0xdc,
   0x56, 0xda, 0x5a, 0xd8, 0x5e, 0xd6, 0x62, 0xd4, 0x66, 0xd2, 0x6a, 0xd0, 0x6e, 0xce]

abbrev Regs := Frame.Regs

def sp (regs : Regs) := regs 2 + 0xffffffb0

def pushed (regs : Regs) : Regs := fun reg => if reg = 2 then sp regs else regs reg

def saved (regs : Regs) (data : RV32Memory.Bytes) :=
  let data := RV32Word.store data (sp regs + 76) (regs 1)
  let data := RV32Word.store data (sp regs + 72) (regs 8)
  let data := RV32Word.store data (sp regs + 68) (regs 9)
  let data := RV32Word.store data (sp regs + 64) (regs 18)
  let data := RV32Word.store data (sp regs + 60) (regs 19)
  let data := RV32Word.store data (sp regs + 56) (regs 20)
  let data := RV32Word.store data (sp regs + 52) (regs 21)
  let data := RV32Word.store data (sp regs + 48) (regs 22)
  let data := RV32Word.store data (sp regs + 44) (regs 23)
  let data := RV32Word.store data (sp regs + 40) (regs 24)
  let data := RV32Word.store data (sp regs + 36) (regs 25)
  let data := RV32Word.store data (sp regs + 32) (regs 26)
  let data := RV32Word.store data (sp regs + 28) (regs 27)
  data

def Accessible (allowed : Writable) (regs : Regs) : Prop :=
  wordAllowed allowed (sp regs + 76) = true ∧
  wordAllowed allowed (sp regs + 72) = true ∧
  wordAllowed allowed (sp regs + 68) = true ∧
  wordAllowed allowed (sp regs + 64) = true ∧
  wordAllowed allowed (sp regs + 60) = true ∧
  wordAllowed allowed (sp regs + 56) = true ∧
  wordAllowed allowed (sp regs + 52) = true ∧
  wordAllowed allowed (sp regs + 48) = true ∧
  wordAllowed allowed (sp regs + 44) = true ∧
  wordAllowed allowed (sp regs + 40) = true ∧
  wordAllowed allowed (sp regs + 36) = true ∧
  wordAllowed allowed (sp regs + 32) = true ∧
  wordAllowed allowed (sp regs + 28) = true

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
               simp [stackExec, StackOp.address, execute, State.read, State.write, *] <;> exact $access))

set_option maxRecDepth 4096

theorem enter {fetch : Fetch} (loaded : Loaded fetch entry header) (regs : Regs) (data : RV32Memory.Bytes)
    (allowed : Writable) (access : Accessible allowed regs) :
    RV32Memory.run fetch allowed 14 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60064df2, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨a1, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := access
  simp only [Loaded, header, entry, UInt32.reduceAdd] at loaded
  unfold entry
  rw [RV32Memory.reg_next (.addi 2 0xffffffb0) (by
    change fetchInst fetch 0x60064dd6 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    exact (by decide +kernel : decode16 0x715d = some (.addi 2 0xffffffb0)))]
  stackInsn ⟨true, 1, 76⟩ with loaded via a1
  stackInsn ⟨true, 8, 72⟩ with loaded via a8
  stackInsn ⟨true, 9, 68⟩ with loaded via a9
  stackInsn ⟨true, 18, 64⟩ with loaded via a18
  stackInsn ⟨true, 19, 60⟩ with loaded via a19
  stackInsn ⟨true, 20, 56⟩ with loaded via a20
  stackInsn ⟨true, 21, 52⟩ with loaded via a21
  stackInsn ⟨true, 22, 48⟩ with loaded via a22
  stackInsn ⟨true, 23, 44⟩ with loaded via a23
  stackInsn ⟨true, 24, 40⟩ with loaded via a24
  stackInsn ⟨true, 25, 36⟩ with loaded via a25
  stackInsn ⟨true, 26, 32⟩ with loaded via a26
  stackInsn ⟨true, 27, 28⟩ with loaded via a27
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, saved, sp]
  funext reg
  by_cases same : reg = 2 <;> simp [pushed, sp, same]

/-- Every saved stack byte lies above the arena, including under modular addressing. -/
def Separate (regs : Regs) : Prop :=
  ∀ offset : UInt32, 28 ≤ offset → offset < 80 → Wipe.limit ≤ sp regs + offset

theorem saved_below (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (below : addr < Wipe.limit) : saved regs data addr = data addr := by
  have different (offset : UInt32) (lo : 28 ≤ offset) (hi : offset < 80) :
      addr ≠ sp regs + offset := by
    intro same
    rw [same] at below
    exact UInt32.not_lt.mpr (apart offset lo hi) below
  unfold saved
  repeat' first | rw [RV32Word.store_other]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    exact different _ (by decide) (by decide)

def Intact (regs : Regs) (data : RV32Memory.Bytes) : Prop :=
  RV32Word.load data (sp regs + 76) = regs 1 ∧
  RV32Word.load data (sp regs + 72) = regs 8 ∧
  RV32Word.load data (sp regs + 68) = regs 9 ∧
  RV32Word.load data (sp regs + 64) = regs 18 ∧
  RV32Word.load data (sp regs + 60) = regs 19 ∧
  RV32Word.load data (sp regs + 56) = regs 20 ∧
  RV32Word.load data (sp regs + 52) = regs 21 ∧
  RV32Word.load data (sp regs + 48) = regs 22 ∧
  RV32Word.load data (sp regs + 44) = regs 23 ∧
  RV32Word.load data (sp regs + 40) = regs 24 ∧
  RV32Word.load data (sp regs + 36) = regs 25 ∧
  RV32Word.load data (sp regs + 32) = regs 26 ∧
  RV32Word.load data (sp regs + 28) = regs 27

private def byteOffset (slot : UInt32) (i : Fin 4) :=
  if i = 0 then slot else slot + UInt32.ofNat i.val

private theorem load_other (data : RV32Memory.Bytes) (base offset slot value : UInt32)
    (apart : ∀ i j : Fin 4, byteOffset slot i ≠ byteOffset offset j) :
    RV32Word.load (RV32Word.store data (base + offset) value) (base + slot) =
      RV32Word.load data (base + slot) := by
  apply RV32Word.load_congr <;> apply RV32Word.store_other
  all_goals simp only [UInt32.add_assoc, ne_eq, UInt32.add_right_inj]
  all_goals first
    | exact apart 0 0 | exact apart 0 1 | exact apart 0 2 | exact apart 0 3
    | exact apart 1 0 | exact apart 1 1 | exact apart 1 2 | exact apart 1 3
    | exact apart 2 0 | exact apart 2 1 | exact apart 2 2 | exact apart 2 3
    | exact apart 3 0 | exact apart 3 1 | exact apart 3 2 | exact apart 3 3


theorem saved_intact (regs : Regs) (data : RV32Memory.Bytes) : Intact regs (saved regs data) := by
  unfold Intact saved
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide +kernel) only [RV32Word.load_store, load_other]

end LeanKey.Machine.SpongeFrame

#print axioms LeanKey.Machine.SpongeFrame.enter
#print axioms LeanKey.Machine.SpongeFrame.saved_below
#print axioms LeanKey.Machine.SpongeFrame.saved_intact
