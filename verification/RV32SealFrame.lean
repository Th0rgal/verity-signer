import verification.RV32SealCall

set_option autoImplicit false

namespace LeanKey.Machine.SealFrame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

def header : List UInt8 :=
  [0x01, 0x11, 0x06, 0xce, 0x22, 0xcc, 0x26, 0xca, 0x4a, 0xc8, 0x4e, 0xc6, 0x52, 0xc4]

abbrev Regs := Frame.Regs

abbrev sp := FinishFrame.sp
abbrev pushed := FinishFrame.pushed

def saved (regs : Regs) (data : RV32Memory.Bytes) :=
  RV32Word.store (FinishFrame.saved regs data) (sp regs + 8) (regs 20)

def Accessible (allowed : Writable) (regs : Regs) : Prop :=
  FinishFrame.Accessible allowed regs ∧ wordAllowed allowed (sp regs + 8) = true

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

theorem enter {fetch : Fetch} (loaded : Loaded fetch SealCall.target header) (regs : Regs) (data : RV32Memory.Bytes)
    (allowed : Writable) (access : Accessible allowed regs) :
    RV32Memory.run fetch allowed 7 ⟨⟨SealCall.target, regs⟩, data⟩ =
      some ⟨⟨0x60065fca, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨⟨ra, save0, save1, save2, save3⟩, save4⟩ := access
  simp only [Loaded, header, SealCall.target, UInt32.reduceAdd] at loaded
  unfold SealCall.target
  rw [RV32Memory.reg_next (.addi 2 0xffffffe0) (by
    change fetchInst fetch 0x60065fbc = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    exact (by decide +kernel : decode16 0x1101 = some (.addi 2 0xffffffe0)))]
  stackInsn ⟨true, 1, 28⟩ with loaded via ra
  stackInsn ⟨true, 8, 24⟩ with loaded via save0
  stackInsn ⟨true, 9, 20⟩ with loaded via save1
  stackInsn ⟨true, 18, 16⟩ with loaded via save2
  stackInsn ⟨true, 19, 12⟩ with loaded via save3
  stackInsn ⟨true, 20, 8⟩ with loaded via save4
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, saved, FinishFrame.saved, sp, FinishFrame.sp]
  funext reg
  by_cases same : reg = 2 <;> simp [pushed, FinishFrame.pushed, FinishFrame.sp, same]

/-- Every saved stack byte lies above the arena, including under modular addressing. -/
def Separate (regs : Regs) : Prop :=
  ∀ offset : UInt32, 8 ≤ offset → offset < 32 → Wipe.limit ≤ sp regs + offset

theorem saved_below (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (below : addr < Wipe.limit) : saved regs data addr = data addr := by
  have different (offset : UInt32) (lo : 8 ≤ offset) (hi : offset < 32) :
      addr ≠ sp regs + offset := by
    intro same
    rw [same] at below
    exact UInt32.not_lt.mpr (apart offset lo hi) below
  unfold saved FinishFrame.saved
  rw [RV32Word.store_other, RV32Word.store_other, RV32Word.store_other,
    RV32Word.store_other, RV32Word.store_other, RV32Word.store_other]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    exact different _ (by decide) (by decide)

theorem saved_arena (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (_inside : Wipe.base ≤ addr) (below : addr < Wipe.limit) :
    saved regs data addr = data addr :=
  saved_below regs data apart addr below

def Intact (regs : Regs) (data : RV32Memory.Bytes) : Prop :=
  FinishFrame.Intact regs data ∧ RV32Word.load data (sp regs + 8) = regs 20

theorem saved_intact (regs : Regs) (data : RV32Memory.Bytes) : Intact regs (saved regs data) := by
  obtain ⟨ra, s0, s1, s2, s3⟩ := FinishFrame.saved_intact regs data
  refine ⟨⟨Eq.trans ?_ ra, Eq.trans ?_ s0, Eq.trans ?_ s1, Eq.trans ?_ s2, Eq.trans ?_ s3⟩,
    RV32Word.load_store ..⟩
  all_goals apply RV32Word.load_congr <;> simp [saved, RV32Word.store, sp, UInt32.add_assoc]

theorem Intact.of_agree_above {regs : Regs} {before after : RV32Memory.Bytes}
    (slots : Intact regs before) (apart : Separate regs)
    (agree : ∀ addr, Wipe.limit ≤ addr → after addr = before addr) : Intact regs after := by
  obtain ⟨⟨ra, s0, s1, s2, s3⟩, s4⟩ := slots
  refine ⟨⟨Eq.trans ?_ ra, Eq.trans ?_ s0, Eq.trans ?_ s1, Eq.trans ?_ s2, Eq.trans ?_ s3⟩,
    Eq.trans ?_ s4⟩
  all_goals
    apply RV32Word.load_congr <;> apply agree <;>
      (try simp only [UInt32.add_assoc, UInt32.reduceAdd]) <;> exact apart _ (by decide) (by decide)

def footer : List UInt8 := [
  0x37, 0x05, 0x00, 0x61, 0x13, 0x05, 0x05, 0x00,
  0xf2, 0x40, 0x62, 0x44, 0xd2, 0x44, 0x42, 0x49, 0xb2, 0x49, 0x22, 0x4a, 0x05, 0x61, 0x82, 0x80]

def restored (regs last : Regs) : Regs := fun reg =>
  if reg = 10 then Wipe.base else if reg = 20 then regs 20 else FinishFrame.restored regs last reg

local macro "regInsn " pc:num inst:term " with " bytes:ident : tactic =>
  `(tactic| (rw [RV32Memory.reg_next $inst (by
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

theorem pop {fetch : Fetch} (loaded : Loaded fetch 0x60066078 footer)
    (regs last : Regs) (data : RV32Memory.Bytes) (allowed : Writable)
    (access : Accessible allowed regs) (slots : Intact regs data) (same : last 2 = sp regs) :
    RV32Memory.run fetch allowed 10 ⟨⟨0x60066078, last⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, restored regs last⟩, data⟩ := by
  obtain ⟨⟨ra, save0, save1, save2, save3⟩, save4⟩ := access
  obtain ⟨⟨link, old0, old1, old2, old3⟩, old4⟩ := slots
  simp only [Loaded, footer, UInt32.reduceAdd] at loaded
  regInsn 0x60066078 (.immediate 10 0 0x61000000) with loaded
  regInsn 0x6006607c (.immediate 10 10 0) with loaded
  stackInsn ⟨false, 1, 28⟩ with loaded via ra
  stackInsn ⟨false, 8, 24⟩ with loaded via save0
  stackInsn ⟨false, 9, 20⟩ with loaded via save1
  stackInsn ⟨false, 18, 16⟩ with loaded via save2
  stackInsn ⟨false, 19, 12⟩ with loaded via save3
  stackInsn ⟨false, 20, 8⟩ with loaded via save4
  regInsn 0x6006608c (.addi 2 32) with loaded
  regInsn 0x6006608e (.jr 1) with loaded
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write,
    same, link, old0, old1, old2, old3, old4]
  funext reg
  by_cases arg : reg = 10
  · simp [arg, restored, Wipe.base]
  by_cases stack : reg = 2
  · simp [stack, restored, FinishFrame.restored, sp, FinishFrame.sp, UInt32.add_assoc]
  by_cases ret : reg = 1
  · simp [ret, restored, FinishFrame.restored]
  by_cases s0 : reg = 8
  · simp [s0, restored, FinishFrame.restored]
  by_cases s1 : reg = 9
  · simp [s1, restored, FinishFrame.restored]
  by_cases s2 : reg = 18
  · simp [s2, restored, FinishFrame.restored]
  by_cases s4 : reg = 20
  · simp [s4, restored]
  by_cases s3 : reg = 19 <;>
    simp [restored, FinishFrame.restored, s4, arg, stack, ret, s0, s1, s2, s3]

theorem restored_abi (regs last : Regs)
    (kept : ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 21 ≤ reg ∧ reg ≤ 27 → last reg = regs reg) :
    restored regs last 1 = regs 1 ∧ restored regs last 8 = regs 8 ∧
    restored regs last 9 = regs 9 ∧ restored regs last 10 = Wipe.base ∧
    Preserved regs (restored regs last) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  apply preserved_of_cases
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil] at member
  repeat' first | apply Or.elim member <;> clear member <;> intro member
  all_goals first | subst reg; first | rfl | exact kept _ (by decide)
                  | contradiction

end LeanKey.Machine.SealFrame
#print axioms LeanKey.Machine.SealFrame.enter
#print axioms LeanKey.Machine.SealFrame.saved_below
#print axioms LeanKey.Machine.SealFrame.saved_intact
#print axioms LeanKey.Machine.SealFrame.Intact.of_agree_above
#print axioms LeanKey.Machine.SealFrame.pop
#print axioms LeanKey.Machine.SealFrame.restored_abi
