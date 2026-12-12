import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.XorFrame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

def entry : UInt32 := 0x600640ee

def header : List UInt8 :=
  [0x71, 0x71, 0x06, 0xd7, 0x22, 0xd5, 0x26, 0xd3, 0x4a, 0xd1, 0x4e, 0xcf, 0x52, 0xcd,
   0x56, 0xcb, 0x5a, 0xc9, 0x5e, 0xc7, 0x62, 0xc5, 0x66, 0xc3, 0x6a, 0xc1, 0xee, 0xde]

abbrev Regs := Frame.Regs

def sp (regs : Regs) := regs 2 + 0xffffff50

def pushed (regs : Regs) : Regs := fun reg => if reg = 2 then sp regs else regs reg

def saved (regs : Regs) (data : RV32Memory.Bytes) :=
  let data := RV32Word.store data (sp regs + 172) (regs 1)
  let data := RV32Word.store data (sp regs + 168) (regs 8)
  let data := RV32Word.store data (sp regs + 164) (regs 9)
  let data := RV32Word.store data (sp regs + 160) (regs 18)
  let data := RV32Word.store data (sp regs + 156) (regs 19)
  let data := RV32Word.store data (sp regs + 152) (regs 20)
  let data := RV32Word.store data (sp regs + 148) (regs 21)
  let data := RV32Word.store data (sp regs + 144) (regs 22)
  let data := RV32Word.store data (sp regs + 140) (regs 23)
  let data := RV32Word.store data (sp regs + 136) (regs 24)
  let data := RV32Word.store data (sp regs + 132) (regs 25)
  let data := RV32Word.store data (sp regs + 128) (regs 26)
  let data := RV32Word.store data (sp regs + 124) (regs 27)
  data

def Accessible (allowed : Writable) (regs : Regs) : Prop :=
  wordAllowed allowed (sp regs + 172) = true ∧
  wordAllowed allowed (sp regs + 168) = true ∧
  wordAllowed allowed (sp regs + 164) = true ∧
  wordAllowed allowed (sp regs + 160) = true ∧
  wordAllowed allowed (sp regs + 156) = true ∧
  wordAllowed allowed (sp regs + 152) = true ∧
  wordAllowed allowed (sp regs + 148) = true ∧
  wordAllowed allowed (sp regs + 144) = true ∧
  wordAllowed allowed (sp regs + 140) = true ∧
  wordAllowed allowed (sp regs + 136) = true ∧
  wordAllowed allowed (sp regs + 132) = true ∧
  wordAllowed allowed (sp regs + 128) = true ∧
  wordAllowed allowed (sp regs + 124) = true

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
      some ⟨⟨0x6006410a, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨a1, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := access
  simp only [Loaded, header, entry, UInt32.reduceAdd] at loaded
  unfold entry
  rw [RV32Memory.reg_next (.addi 2 0xffffff50) (by
    change fetchInst fetch 0x600640ee = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    exact (by decide +kernel : decode16 0x7171 = some (.addi 2 0xffffff50)))]
  stackInsn ⟨true, 1, 172⟩ with loaded via a1
  stackInsn ⟨true, 8, 168⟩ with loaded via a8
  stackInsn ⟨true, 9, 164⟩ with loaded via a9
  stackInsn ⟨true, 18, 160⟩ with loaded via a18
  stackInsn ⟨true, 19, 156⟩ with loaded via a19
  stackInsn ⟨true, 20, 152⟩ with loaded via a20
  stackInsn ⟨true, 21, 148⟩ with loaded via a21
  stackInsn ⟨true, 22, 144⟩ with loaded via a22
  stackInsn ⟨true, 23, 140⟩ with loaded via a23
  stackInsn ⟨true, 24, 136⟩ with loaded via a24
  stackInsn ⟨true, 25, 132⟩ with loaded via a25
  stackInsn ⟨true, 26, 128⟩ with loaded via a26
  stackInsn ⟨true, 27, 124⟩ with loaded via a27
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, saved, sp]
  funext reg
  by_cases same : reg = 2 <;> simp [pushed, sp, same]

/-- Every saved stack byte lies above the arena, including under modular addressing. -/
def Separate (regs : Regs) : Prop :=
  ∀ offset : UInt32, 124 ≤ offset → offset < 176 → Wipe.limit ≤ sp regs + offset

theorem saved_below (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (below : addr < Wipe.limit) : saved regs data addr = data addr := by
  have different (offset : UInt32) (lo : 124 ≤ offset) (hi : offset < 176) :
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
  RV32Word.load data (sp regs + 172) = regs 1 ∧
  RV32Word.load data (sp regs + 168) = regs 8 ∧
  RV32Word.load data (sp regs + 164) = regs 9 ∧
  RV32Word.load data (sp regs + 160) = regs 18 ∧
  RV32Word.load data (sp regs + 156) = regs 19 ∧
  RV32Word.load data (sp regs + 152) = regs 20 ∧
  RV32Word.load data (sp regs + 148) = regs 21 ∧
  RV32Word.load data (sp regs + 144) = regs 22 ∧
  RV32Word.load data (sp regs + 140) = regs 23 ∧
  RV32Word.load data (sp regs + 136) = regs 24 ∧
  RV32Word.load data (sp regs + 132) = regs 25 ∧
  RV32Word.load data (sp regs + 128) = regs 26 ∧
  RV32Word.load data (sp regs + 124) = regs 27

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

end LeanKey.Machine.XorFrame

#print axioms LeanKey.Machine.XorFrame.enter
#print axioms LeanKey.Machine.XorFrame.saved_below
#print axioms LeanKey.Machine.XorFrame.saved_intact
