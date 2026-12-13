import verification.RV32XorFrame

set_option autoImplicit false

namespace LeanKey.Machine.WotsFrame

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Spill (fetch : Fetch) (pc : UInt32) (src : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = some ⟨true, src, off⟩

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600660ce = some (.addi 2 0xffffff80) ∧
  Spill fetch 0x600660d0 1 124 ∧
  Spill fetch 0x600660d2 8 120 ∧
  Spill fetch 0x600660d4 9 116 ∧
  Spill fetch 0x600660d6 18 112 ∧
  Spill fetch 0x600660d8 19 108 ∧
  Spill fetch 0x600660da 20 104 ∧
  Spill fetch 0x600660dc 21 100 ∧
  Spill fetch 0x600660de 22 96 ∧
  Spill fetch 0x600660e0 23 92 ∧
  Spill fetch 0x600660e2 24 88 ∧
  Spill fetch 0x600660e4 25 84 ∧
  Spill fetch 0x600660e6 26 80 ∧
  Spill fetch 0x600660e8 27 76 ∧
  fetchInst fetch 0x600660ea = some (.immediate 13 0 35) ∧
  fetchInst fetch 0x600660ee = some (.compact .add 18 0 10) ∧
  fetchInst fetch 0x600660f0 = some (.branch true 13 12 0x5e8)

set_option synthInstance.maxSize 4096 in
instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code Spill; infer_instance

def sp (regs : Reg → UInt32) := regs 2 - 128

def pushed (regs : Reg → UInt32) (r : Reg) := if r = 2 then sp regs else regs r

def Access (allowed : Writable) (top : UInt32) : Prop :=
  ∀ i : Fin 13, wordAllowed allowed (top + UInt32.ofNat (76 + 4 * i.val)) = true

def saved (regs : Reg → UInt32) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let data := RV32Word.store data (sp regs + 124) (regs 1)
  let data := RV32Word.store data (sp regs + 120) (regs 8)
  let data := RV32Word.store data (sp regs + 116) (regs 9)
  let data := RV32Word.store data (sp regs + 112) (regs 18)
  let data := RV32Word.store data (sp regs + 108) (regs 19)
  let data := RV32Word.store data (sp regs + 104) (regs 20)
  let data := RV32Word.store data (sp regs + 100) (regs 21)
  let data := RV32Word.store data (sp regs + 96) (regs 22)
  let data := RV32Word.store data (sp regs + 92) (regs 23)
  let data := RV32Word.store data (sp regs + 88) (regs 24)
  let data := RV32Word.store data (sp regs + 84) (regs 25)
  let data := RV32Word.store data (sp regs + 80) (regs 26)
  RV32Word.store data (sp regs + 76) (regs 27)

def Intact (regs : Reg → UInt32) (data : RV32Memory.Bytes) : Prop :=
  let word := fun off => RV32Word.load data (sp regs + off)
  word 124 = regs 1 ∧ word 120 = regs 8 ∧ word 116 = regs 9 ∧ word 112 = regs 18 ∧
  word 108 = regs 19 ∧ word 104 = regs 20 ∧ word 100 = regs 21 ∧ word 96 = regs 22 ∧
  word 92 = regs 23 ∧ word 88 = regs 24 ∧ word 84 = regs 25 ∧ word 80 = regs 26 ∧
  word 76 = regs 27

theorem saved_intact (regs : Reg → UInt32) (data : RV32Memory.Bytes) : Intact regs (saved regs data) := by
  unfold Intact saved
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide +kernel) only [RV32Word.load_store, XorFrame.load_other]

def registers (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 18 then regs 10 else if r = 13 then 35 else pushed regs r

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (sp regs)) :
    RV32Memory.run fetch allowed 17 ⟨⟨0x600660ce, regs⟩, data⟩ =
      some ⟨⟨if 35 < regs 12 then 0x600666d8 else 0x600660f4, registers regs⟩, saved regs data⟩ := by
  obtain ⟨push, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, limit, move, branch⟩ := code
  rw [reg_next _ push]
  have frame : regs 2 + 0xffffff80 = sp regs := by rw [sp, UInt32.sub_eq_add_neg]; rfl
  simp [execute, State.read, State.write, frame]
  have eqRegs : (fun r : Reg => if r ≠ 0 ∧ r = 2 then sp regs else regs r) = pushed regs := by
    funext r
    by_cases h : r = 2 <;> simp [pushed, h]
  rw [eqRegs]
  rw [stack_next _ s1.1 s1.2.1 s1.2.2 (by exact access 12)]
  rw [stack_next _ s8.1 s8.2.1 s8.2.2 (by exact access 11)]
  rw [stack_next _ s9.1 s9.2.1 s9.2.2 (by exact access 10)]
  rw [stack_next _ s18.1 s18.2.1 s18.2.2 (by exact access 9)]
  rw [stack_next _ s19.1 s19.2.1 s19.2.2 (by exact access 8)]
  rw [stack_next _ s20.1 s20.2.1 s20.2.2 (by exact access 7)]
  rw [stack_next _ s21.1 s21.2.1 s21.2.2 (by exact access 6)]
  rw [stack_next _ s22.1 s22.2.1 s22.2.2 (by exact access 5)]
  rw [stack_next _ s23.1 s23.2.1 s23.2.2 (by exact access 4)]
  rw [stack_next _ s24.1 s24.2.1 s24.2.2 (by exact access 3)]
  rw [stack_next _ s25.1 s25.2.1 s25.2.2 (by exact access 2)]
  rw [stack_next _ s26.1 s26.2.1 s26.2.2 (by exact access 1)]
  rw [stack_next _ s27.1 s27.2.1 s27.2.2 (by exact access 0)]
  change RV32Memory.run fetch allowed 3 ⟨⟨0x600660ea, pushed regs⟩, saved regs data⟩ = _
  rw [reg_next _ limit, reg_next _ move, reg_next _ branch]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, pushed]
  constructor
  · split <;> simp [*]
  · funext r
    by_cases h : r = 18
    · subst r; rfl
    by_cases h' : r = 13
    · subst r; rfl
    simp [registers, pushed, h, h']

theorem active {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (sp regs)) (index : regs 12 ≤ 35) :
    RV32Memory.run fetch allowed 17 ⟨⟨0x600660ce, regs⟩, data⟩ =
      some ⟨⟨0x600660f4, registers regs⟩, saved regs data⟩ := by
  simpa only [ite_eq_right (UInt32.not_lt.mpr index)] using run code allowed regs data access

theorem inactive {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (sp regs)) (index : 35 < regs 12) :
    RV32Memory.run fetch allowed 17 ⟨⟨0x600660ce, regs⟩, data⟩ =
      some ⟨⟨0x600666d8, registers regs⟩, saved regs data⟩ := by
  simpa only [ite_eq_left index] using run code allowed regs data access

end LeanKey.Machine.WotsFrame

#print axioms LeanKey.Machine.WotsFrame.Code
#print axioms LeanKey.Machine.WotsFrame.run
#print axioms LeanKey.Machine.WotsFrame.active
#print axioms LeanKey.Machine.WotsFrame.inactive
#print axioms LeanKey.Machine.WotsFrame.saved_intact
