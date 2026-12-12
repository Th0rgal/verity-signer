import verification.RV32FinishFrame

set_option autoImplicit false

namespace LeanKey.Machine.FinishFrame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

def restore : List UInt8 :=
  [0xf2, 0x40, 0x62, 0x44, 0xd2, 0x44, 0x42, 0x49, 0xb2, 0x49, 0x05, 0x61, 0x82, 0x80]

def Intact (regs : Regs) (data : RV32Memory.Bytes) : Prop :=
  RV32Word.load data (sp regs + 28) = regs 1 ∧
  RV32Word.load data (sp regs + 24) = regs 8 ∧
  RV32Word.load data (sp regs + 20) = regs 9 ∧
  RV32Word.load data (sp regs + 16) = regs 18 ∧
  RV32Word.load data (sp regs + 12) = regs 19

theorem saved_intact (regs : Regs) (data : RV32Memory.Bytes) : Intact regs (saved regs data) := by
  unfold Intact saved
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, RV32Word.load_store ..⟩
  · refine Eq.trans ?_ (RV32Word.load_store data (sp regs + 28) _)
    apply RV32Word.load_congr <;> simp [RV32Word.store, UInt32.add_assoc]
  · refine Eq.trans ?_ (RV32Word.load_store (RV32Word.store data (sp regs + 28) (regs 1)) (sp regs + 24) _)
    apply RV32Word.load_congr <;> simp [RV32Word.store, UInt32.add_assoc]
  · refine Eq.trans ?_ (RV32Word.load_store (RV32Word.store (RV32Word.store data (sp regs + 28) (regs 1)) (sp regs + 24) (regs 8)) (sp regs + 20) _)
    apply RV32Word.load_congr <;> simp [RV32Word.store, UInt32.add_assoc]
  · refine Eq.trans ?_ (RV32Word.load_store (RV32Word.store (RV32Word.store (RV32Word.store data (sp regs + 28) (regs 1)) (sp regs + 24) (regs 8)) (sp regs + 20) (regs 9)) (sp regs + 16) _)
    apply RV32Word.load_congr <;> simp [RV32Word.store, UInt32.add_assoc]

theorem Intact.refused {regs : Regs} {data : RV32Memory.Bytes} (slots : Intact regs data)
    (apart : Separate regs) : Intact regs (Wipe.refused data) := by
  have safe (offset : UInt32) (lo : 12 ≤ offset) (hi : offset < 32) :
      Wipe.refused data (sp regs + offset) = data (sp regs + offset) := by
    have outside := apart offset lo hi
    have flag : sp regs + offset ≠ Wipe.base + 646 := by
      intro same
      rw [same] at outside
      exact (by decide : ¬ Wipe.limit ≤ Wipe.base + 646) outside
    rw [Wipe.refused, ite_eq_right flag,
      ite_eq_right (fun inside => UInt32.not_lt.mpr outside inside.2)]
  obtain ⟨link, old0, old1, old2, old3⟩ := slots
  refine ⟨Eq.trans ?_ link, Eq.trans ?_ old0, Eq.trans ?_ old1,
    Eq.trans ?_ old2, Eq.trans ?_ old3⟩
  all_goals
    apply RV32Word.load_congr
    all_goals
      try simp only [UInt32.add_assoc, UInt32.reduceAdd]
      exact safe _ (by decide) (by decide)

theorem intact_refused (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs) :
    Intact regs (Wipe.refused (saved regs data)) :=
  (saved_intact regs data).refused apart

def restored (regs last : Regs) : Regs := fun reg =>
  if reg = 2 ∨ reg = 1 ∨ reg = 8 ∨ reg = 9 ∨ reg = 18 ∨ reg = 19 then regs reg else last reg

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

theorem pop {fetch : Fetch} (loaded : Loaded fetch 0x60073f94 restore)
    (regs last : Regs) (data : RV32Memory.Bytes) (allowed : Writable)
    (access : Accessible allowed regs) (slots : Intact regs data) (same : last 2 = sp regs) :
    RV32Memory.run fetch allowed 7 ⟨⟨0x60073f94, last⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, restored regs last⟩, data⟩ := by
  obtain ⟨ra, save0, save1, save2, save3⟩ := access
  obtain ⟨link, old0, old1, old2, old3⟩ := slots
  simp only [Loaded, restore, UInt32.reduceAdd] at loaded
  stackInsn ⟨false, 1, 28⟩ with loaded via ra
  stackInsn ⟨false, 8, 24⟩ with loaded via save0
  stackInsn ⟨false, 9, 20⟩ with loaded via save1
  stackInsn ⟨false, 18, 16⟩ with loaded via save2
  stackInsn ⟨false, 19, 12⟩ with loaded via save3
  rw [RV32Memory.reg_next (.addi 2 32) (by
    simp [stackExec, State.write]
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [RV32Memory.reg_next (.jr 1) (by
    simp [stackExec, execute, State.write]
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write,
    same, link, old0, old1, old2, old3]
  funext reg
  by_cases stack : reg = 2
  · simp [stack, restored, sp, UInt32.add_assoc]
  by_cases retReg : reg = 1
  · simp [retReg, restored]
  by_cases firstReg : reg = 8
  · simp [firstReg, restored]
  by_cases secondReg : reg = 9
  · simp [secondReg, restored]
  by_cases thirdReg : reg = 18
  · simp [thirdReg, restored]
  by_cases fourthReg : reg = 19 <;>
    simp [restored, stack, retReg, firstReg, secondReg, thirdReg, fourthReg]

theorem restored_frame (regs last : Regs) :
    restored regs last 1 = regs 1 ∧ restored regs last 2 = regs 2 ∧
    restored regs last 8 = regs 8 ∧ restored regs last 9 = regs 9 ∧
    restored regs last 18 = regs 18 ∧ restored regs last 19 = regs 19 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pop_saved {fetch : Fetch} (loaded : Loaded fetch 0x60073f94 restore)
    (regs : Regs) (data : RV32Memory.Bytes) (allowed : Writable)
    (access : Accessible allowed regs) :
    RV32Memory.run fetch allowed 7 ⟨⟨0x60073f94, pushed regs⟩, saved regs data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, saved regs data⟩ := by
  have same : restored regs (pushed regs) = regs := by
    funext reg
    by_cases stack : reg = 2 <;> simp [restored, pushed, stack]
  simpa only [same] using pop loaded regs (pushed regs) (saved regs data) allowed
    access (saved_intact regs data) rfl

@[simp] theorem restored_a0 (regs last : Regs) : restored regs last 10 = last 10 := rfl

theorem restored_preserved (regs last : Regs)
    (kept : ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 20 ≤ reg ∧ reg ≤ 27 → last reg = regs reg) :
    Preserved regs (restored regs last) := by
  apply preserved_of_cases
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil] at member
  repeat' first | apply Or.elim member <;> clear member <;> intro member
  all_goals first
    | subst reg; first | rfl | exact kept _ (by decide)
    | contradiction

end LeanKey.Machine.FinishFrame

#print axioms LeanKey.Machine.FinishFrame.saved_intact
#print axioms LeanKey.Machine.FinishFrame.Intact.refused
#print axioms LeanKey.Machine.FinishFrame.intact_refused
#print axioms LeanKey.Machine.FinishFrame.pop
#print axioms LeanKey.Machine.FinishFrame.restored_a0
#print axioms LeanKey.Machine.FinishFrame.restored_preserved

#print axioms LeanKey.Machine.FinishFrame.restored_frame
#print axioms LeanKey.Machine.FinishFrame.pop_saved
