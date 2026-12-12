import verification.RV32KeygenInit

set_option autoImplicit false

namespace LeanKey.Machine.AddressFrame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

def header : List UInt8 :=
  [0x79, 0x71, 0x06, 0xd6, 0x22, 0xd4, 0x26, 0xd2, 0x4a, 0xd0,
   0x4e, 0xce, 0x52, 0xcc, 0x56, 0xca, 0x5a, 0xc8, 0x5e, 0xc6]

abbrev Regs := Frame.Regs

def sp (regs : Regs) := regs 2 + 0xffffffd0

def pushed (regs : Regs) : Regs := fun reg => if reg = 2 then sp regs else regs reg

def saved (regs : Regs) (data : RV32Memory.Bytes) :=
  let data := RV32Word.store data (sp regs + 44) (regs 1)
  let data := RV32Word.store data (sp regs + 40) (regs 8)
  let data := RV32Word.store data (sp regs + 36) (regs 9)
  let data := RV32Word.store data (sp regs + 32) (regs 18)
  let data := RV32Word.store data (sp regs + 28) (regs 19)
  let data := RV32Word.store data (sp regs + 24) (regs 20)
  let data := RV32Word.store data (sp regs + 20) (regs 21)
  let data := RV32Word.store data (sp regs + 16) (regs 22)
  let data := RV32Word.store data (sp regs + 12) (regs 23)
  data

def Accessible (allowed : Writable) (regs : Regs) : Prop :=
  wordAllowed allowed (sp regs + 44) = true ∧
  wordAllowed allowed (sp regs + 40) = true ∧
  wordAllowed allowed (sp regs + 36) = true ∧
  wordAllowed allowed (sp regs + 32) = true ∧
  wordAllowed allowed (sp regs + 28) = true ∧
  wordAllowed allowed (sp regs + 24) = true ∧
  wordAllowed allowed (sp regs + 20) = true ∧
  wordAllowed allowed (sp regs + 16) = true ∧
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
               simp [stackExec, StackOp.address, execute, State.read, State.write, *] <;> exact $access))

set_option maxRecDepth 4096

theorem enter {fetch : Fetch} (loaded : Loaded fetch KeygenInit.target header) (regs : Regs) (data : RV32Memory.Bytes)
    (allowed : Writable) (access : Accessible allowed regs) :
    RV32Memory.run fetch allowed 10 ⟨⟨KeygenInit.target, regs⟩, data⟩ =
      some ⟨⟨0x60065a80, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨a1, a8, a9, a18, a19, a20, a21, a22, a23⟩ := access
  simp only [Loaded, header, KeygenInit.target, UInt32.reduceAdd] at loaded
  unfold KeygenInit.target
  rw [RV32Memory.reg_next (.addi 2 0xffffffd0) (by
    change fetchInst fetch 0x60065a6c = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    exact (by decide +kernel : decode16 0x7179 = some (.addi 2 0xffffffd0)))]
  stackInsn ⟨true, 1, 44⟩ with loaded via a1
  stackInsn ⟨true, 8, 40⟩ with loaded via a8
  stackInsn ⟨true, 9, 36⟩ with loaded via a9
  stackInsn ⟨true, 18, 32⟩ with loaded via a18
  stackInsn ⟨true, 19, 28⟩ with loaded via a19
  stackInsn ⟨true, 20, 24⟩ with loaded via a20
  stackInsn ⟨true, 21, 20⟩ with loaded via a21
  stackInsn ⟨true, 22, 16⟩ with loaded via a22
  stackInsn ⟨true, 23, 12⟩ with loaded via a23
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, saved, sp]
  funext reg
  by_cases same : reg = 2 <;> simp [pushed, sp, same]

/-- Every saved stack byte lies above the arena, including under modular addressing. -/
def Separate (regs : Regs) : Prop :=
  ∀ offset : UInt32, 12 ≤ offset → offset < 48 → Wipe.limit ≤ sp regs + offset

theorem saved_below (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (below : addr < Wipe.limit) : saved regs data addr = data addr := by
  have different (offset : UInt32) (lo : 12 ≤ offset) (hi : offset < 48) :
      addr ≠ sp regs + offset := by
    intro same
    rw [same] at below
    exact UInt32.not_lt.mpr (apart offset lo hi) below
  unfold saved
  repeat' first | rw [RV32Word.store_other]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    exact different _ (by decide) (by decide)

theorem saved_arena (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (_inside : Wipe.base ≤ addr) (below : addr < Wipe.limit) :
    saved regs data addr = data addr :=
  saved_below regs data apart addr below

def Intact (regs : Regs) (data : RV32Memory.Bytes) : Prop :=
  RV32Word.load data (sp regs + 44) = regs 1 ∧
  RV32Word.load data (sp regs + 40) = regs 8 ∧
  RV32Word.load data (sp regs + 36) = regs 9 ∧
  RV32Word.load data (sp regs + 32) = regs 18 ∧
  RV32Word.load data (sp regs + 28) = regs 19 ∧
  RV32Word.load data (sp regs + 24) = regs 20 ∧
  RV32Word.load data (sp regs + 20) = regs 21 ∧
  RV32Word.load data (sp regs + 16) = regs 22 ∧
  RV32Word.load data (sp regs + 12) = regs 23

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide +kernel) only [RV32Word.load_store, load_other]

theorem Intact.of_agree_above {regs : Regs} {before after : RV32Memory.Bytes}
    (slots : Intact regs before) (apart : Separate regs)
    (agree : ∀ addr, Wipe.limit ≤ addr → after addr = before addr) : Intact regs after := by
  obtain ⟨old1, old8, old9, old18, old19, old20, old21, old22, old23⟩ := slots
  refine ⟨Eq.trans ?_ old1, Eq.trans ?_ old8, Eq.trans ?_ old9, Eq.trans ?_ old18, Eq.trans ?_ old19, Eq.trans ?_ old20, Eq.trans ?_ old21, Eq.trans ?_ old22, Eq.trans ?_ old23⟩
  all_goals
    apply RV32Word.load_congr <;> apply agree <;>
      (try simp only [UInt32.add_assoc, UInt32.reduceAdd]) <;> exact apart _ (by decide) (by decide)

def footer : List UInt8 := [
  0xb2, 0x50, 0x22, 0x54, 0x92, 0x54, 0x02, 0x59, 0xf2, 0x49, 0x62, 0x4a,
  0xd2, 0x4a, 0x42, 0x4b, 0xb2, 0x4b, 0x45, 0x61, 0x82, 0x80]

def restored (regs last : Regs) : Regs := fun reg =>
  if reg = 2 then regs 2 else if reg = 1 then regs 1 else
  if reg = 8 then regs 8 else if reg = 9 then regs 9 else
  if reg = 18 then regs 18 else if reg = 19 then regs 19 else
  if reg = 20 then regs 20 else if reg = 21 then regs 21 else
  if reg = 22 then regs 22 else if reg = 23 then regs 23 else last reg

local macro "regInsn " pc:num inst:term " with " bytes:ident : tactic =>
  `(tactic| (rw [RV32Memory.reg_next $inst (by
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

theorem pop {fetch : Fetch} (loaded : Loaded fetch 0x60065e66 footer)
    (regs last : Regs) (data : RV32Memory.Bytes) (allowed : Writable)
    (access : Accessible allowed regs) (slots : Intact regs data) (same : last 2 = sp regs) :
    RV32Memory.run fetch allowed 11 ⟨⟨0x60065e66, last⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, restored regs last⟩, data⟩ := by
  obtain ⟨a1, a8, a9, a18, a19, a20, a21, a22, a23⟩ := access
  obtain ⟨old1, old8, old9, old18, old19, old20, old21, old22, old23⟩ := slots
  simp only [Loaded, footer, UInt32.reduceAdd] at loaded
  stackInsn ⟨false, 1, 44⟩ with loaded via a1
  stackInsn ⟨false, 8, 40⟩ with loaded via a8
  stackInsn ⟨false, 9, 36⟩ with loaded via a9
  stackInsn ⟨false, 18, 32⟩ with loaded via a18
  stackInsn ⟨false, 19, 28⟩ with loaded via a19
  stackInsn ⟨false, 20, 24⟩ with loaded via a20
  stackInsn ⟨false, 21, 20⟩ with loaded via a21
  stackInsn ⟨false, 22, 16⟩ with loaded via a22
  stackInsn ⟨false, 23, 12⟩ with loaded via a23
  regInsn 0x60065e78 (.addi 2 48) with loaded
  regInsn 0x60065e7a (.jr 1) with loaded
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write,
    same, old1, old8, old9, old18, old19, old20, old21, old22, old23]
  funext reg
  by_cases h2 : reg = 2
  · subst reg; simp [restored, sp, UInt32.add_assoc]
  by_cases h1 : reg = 1
  · simp [h1, restored]
  by_cases h8 : reg = 8
  · simp [h8, restored]
  by_cases h9 : reg = 9
  · simp [h9, restored]
  by_cases h18 : reg = 18
  · simp [h18, restored]
  by_cases h19 : reg = 19
  · simp [h19, restored]
  by_cases h20 : reg = 20
  · simp [h20, restored]
  by_cases h21 : reg = 21
  · simp [h21, restored]
  by_cases h22 : reg = 22
  · simp [h22, restored]
  by_cases h23 : reg = 23
  · simp [h23, restored]
  simp [restored, h2, h1, h8, h9, h18, h19, h20, h21, h22, h23]

theorem restored_abi (regs last : Regs)
    (kept : ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 24 ≤ reg ∧ reg ≤ 27 → last reg = regs reg) :
    restored regs last 1 = regs 1 ∧ restored regs last 8 = regs 8 ∧
    restored regs last 9 = regs 9 ∧ restored regs last 10 = last 10 ∧
    Preserved regs (restored regs last) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  apply preserved_of_cases
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil] at member
  repeat' first | apply Or.elim member <;> clear member <;> intro member
  all_goals first | subst reg; first | rfl | exact kept _ (by decide)
                  | contradiction

end LeanKey.Machine.AddressFrame
#print axioms LeanKey.Machine.AddressFrame.enter
#print axioms LeanKey.Machine.AddressFrame.saved_below
#print axioms LeanKey.Machine.AddressFrame.saved_intact
#print axioms LeanKey.Machine.AddressFrame.Intact.of_agree_above
#print axioms LeanKey.Machine.AddressFrame.pop
#print axioms LeanKey.Machine.AddressFrame.restored_abi
