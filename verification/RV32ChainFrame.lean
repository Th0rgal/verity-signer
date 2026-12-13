import verification.RV32XorFrame
import verification.RV32LeavesFrame
import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.ChainFrame

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60065976 = some (.addi 2 0xffffffd0) ∧
  LeavesFrame.Spill fetch 0x60065978 1 44 ∧
  LeavesFrame.Spill fetch 0x6006597a 8 40 ∧
  LeavesFrame.Spill fetch 0x6006597c 9 36 ∧
  LeavesFrame.Spill fetch 0x6006597e 18 32 ∧
  LeavesFrame.Spill fetch 0x60065980 19 28 ∧
  LeavesFrame.Spill fetch 0x60065982 20 24 ∧
  LeavesFrame.Spill fetch 0x60065984 21 20 ∧
  LeavesFrame.Spill fetch 0x60065986 22 16 ∧
  LeavesFrame.Spill fetch 0x60065988 23 12 ∧
  LeavesFrame.Spill fetch 0x6006598a 24 8 ∧
  LeavesFrame.Spill fetch 0x6006598c 25 4 ∧
  LeavesFrame.Spill fetch 0x6006598e 26 0

set_option synthInstance.maxSize 4096 in
instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code LeavesFrame.Spill; infer_instance

def sp (caller : Reg → UInt32) := caller 2 - 48

def pushed (caller : Reg → UInt32) (r : Reg) := if r = 2 then sp caller else caller r

def Access (allowed : Writable) (top : UInt32) : Prop :=
  ∀ i : Fin 12, wordAllowed allowed (top + UInt32.ofNat (4 * i.val)) = true

def saved (caller : Reg → UInt32) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let data := RV32Word.store data (sp caller + 44) (caller 1)
  let data := RV32Word.store data (sp caller + 40) (caller 8)
  let data := RV32Word.store data (sp caller + 36) (caller 9)
  let data := RV32Word.store data (sp caller + 32) (caller 18)
  let data := RV32Word.store data (sp caller + 28) (caller 19)
  let data := RV32Word.store data (sp caller + 24) (caller 20)
  let data := RV32Word.store data (sp caller + 20) (caller 21)
  let data := RV32Word.store data (sp caller + 16) (caller 22)
  let data := RV32Word.store data (sp caller + 12) (caller 23)
  let data := RV32Word.store data (sp caller + 8) (caller 24)
  let data := RV32Word.store data (sp caller + 4) (caller 25)
  RV32Word.store data (sp caller + 0) (caller 26)

def Intact (top : UInt32) (caller : Reg → UInt32) (data : RV32Memory.Bytes) : Prop :=
  let word := fun off => RV32Word.load data (top + off)
  word 44 = caller 1 ∧ word 40 = caller 8 ∧ word 36 = caller 9 ∧
  word 32 = caller 18 ∧ word 28 = caller 19 ∧ word 24 = caller 20 ∧
  word 20 = caller 21 ∧ word 16 = caller 22 ∧ word 12 = caller 23 ∧
  word 8 = caller 24 ∧ word 4 = caller 25 ∧ word 0 = caller 26

theorem saved_intact (caller : Reg → UInt32) (data : RV32Memory.Bytes) :
    Intact (sp caller) caller (saved caller data) := by
  unfold Intact saved
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide +kernel) only [RV32Word.load_store, XorFrame.load_other]

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (caller : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (sp caller)) :
    RV32Memory.run fetch allowed 13 ⟨⟨0x60065976, caller⟩, data⟩ =
      some ⟨⟨0x60065990, pushed caller⟩, saved caller data⟩ := by
  obtain ⟨push, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26⟩ := code
  rw [reg_next _ push]
  have frame : caller 2 + 0xffffffd0 = sp caller := by rw [sp, UInt32.sub_eq_add_neg]; rfl
  simp [execute, State.read, State.write, frame]
  have eqRegs : (fun r : Reg => if r ≠ 0 ∧ r = 2 then sp caller else caller r) = pushed caller := by
    funext r
    by_cases h : r = 2 <;> simp [pushed, h]
  rw [eqRegs]
  rw [stack_next _ s1.1 s1.2.1 s1.2.2 (by exact access 11)]
  rw [stack_next _ s8.1 s8.2.1 s8.2.2 (by exact access 10)]
  rw [stack_next _ s9.1 s9.2.1 s9.2.2 (by exact access 9)]
  rw [stack_next _ s18.1 s18.2.1 s18.2.2 (by exact access 8)]
  rw [stack_next _ s19.1 s19.2.1 s19.2.2 (by exact access 7)]
  rw [stack_next _ s20.1 s20.2.1 s20.2.2 (by exact access 6)]
  rw [stack_next _ s21.1 s21.2.1 s21.2.2 (by exact access 5)]
  rw [stack_next _ s22.1 s22.2.1 s22.2.2 (by exact access 4)]
  rw [stack_next _ s23.1 s23.2.1 s23.2.2 (by exact access 3)]
  rw [stack_next _ s24.1 s24.2.1 s24.2.2 (by exact access 2)]
  rw [stack_next _ s25.1 s25.2.1 s25.2.2 (by exact access 1)]
  rw [stack_next _ s26.1 s26.2.1 s26.2.2 (by exact access 0)]
  rfl

def reloads : List Assignment := [
  ⟨10, .binary true .add 0 8⟩,
  ⟨1, .reload 44⟩, ⟨8, .reload 40⟩, ⟨9, .reload 36⟩, ⟨18, .reload 32⟩,
  ⟨19, .reload 28⟩, ⟨20, .reload 24⟩, ⟨21, .reload 20⟩, ⟨22, .reload 16⟩,
  ⟨23, .reload 12⟩, ⟨24, .reload 8⟩, ⟨25, .reload 4⟩, ⟨26, .reload 0⟩]

def ReturnCode (fetch : Fetch) : Prop :=
  check fetch 0x60065a40 reloads = true ∧
  fetchInst fetch 0x60065a5a = some (.addi 2 48) ∧ fetchInst fetch 0x60065a5c = some (.jr 1)

instance (fetch : Fetch) : Decidable (ReturnCode fetch) := by unfold ReturnCode; infer_instance

def reloaded (live : Reg → UInt32) (data : RV32Memory.Bytes) :=
  reloads.foldl (update (fun off => RV32Word.load data (live 2 + off))) live

def returned (live : Reg → UInt32) (data : RV32Memory.Bytes) (r : Reg) :=
  if r = 2 then live 2 + 48 else reloaded live data r

theorem returnRun {fetch : Fetch} (code : ReturnCode fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : RV32Memory.Bytes) (access : Access allowed (live 2)) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x60065a40, live⟩, data⟩ =
      some ⟨⟨RV32Word.load data (live 2 + 44) &&& 0xfffffffe, returned live data⟩, data⟩ := by
  obtain ⟨block, pop, ret⟩ := code
  have perms : Permits allowed (live 2) reloads := by
    simp only [reloads, Permits, true_and, and_true]
    exact ⟨access 11, access 10, access 9, access 8, access 7, access 6, access 5, access 4, access 3, access 2, access 1, access 0⟩
  have ran := validate (regs := live) block perms data
  change RV32Memory.run fetch allowed 13 ⟨⟨0x60065a40, live⟩, data⟩ =
    some ⟨⟨0x60065a5a, reloaded live data⟩, data⟩ at ran
  rw [show 15 = 13 + 2 by decide, run_append ran 2, reg_next _ pop, reg_next _ ret]
  have top : reloaded live data 2 = live 2 := rfl
  have link : reloaded live data 1 = RV32Word.load data (live 2 + 44) := rfl
  simp [RV32Memory.run, execute, State.read, State.write, top, link]
  funext r
  by_cases h : r = 2 <;> simp [returned, h]

def Restored (final caller : Reg → UInt32) : Prop :=
  final 1 = caller 1 ∧ final 8 = caller 8 ∧ final 9 = caller 9 ∧
  final 18 = caller 18 ∧ final 19 = caller 19 ∧ final 20 = caller 20 ∧
  final 21 = caller 21 ∧ final 22 = caller 22 ∧ final 23 = caller 23 ∧
  final 24 = caller 24 ∧ final 25 = caller 25 ∧ final 26 = caller 26 ∧ final 27 = caller 27

theorem restore {fetch : Fetch} (code : ReturnCode fetch) (allowed : Writable)
    (live caller : Reg → UInt32) (data : RV32Memory.Bytes) (access : Access allowed (live 2))
    (top : live 2 = sp caller) (intact : Intact (live 2) caller data) (s11 : live 27 = caller 27) :
    let final := returned live data
    RV32Memory.run fetch allowed 15 ⟨⟨0x60065a40, live⟩, data⟩ =
      some ⟨⟨caller 1 &&& 0xfffffffe, final⟩, data⟩ ∧
      final 10 = live 8 ∧ final 2 = caller 2 ∧ Restored final caller := by
  have ran := returnRun code allowed live data access
  rw [show RV32Word.load data (live 2 + 44) = caller 1 from intact.1] at ran
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26⟩ := intact
  refine ⟨ran, UInt32.zero_add _, ?_, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s11⟩
  change live 2 + 48 = caller 2
  rw [top, sp, UInt32.sub_add_cancel]

end LeanKey.Machine.ChainFrame

#print axioms LeanKey.Machine.ChainFrame.Code
#print axioms LeanKey.Machine.ChainFrame.ReturnCode
#print axioms LeanKey.Machine.ChainFrame.saved_intact
#print axioms LeanKey.Machine.ChainFrame.run
#print axioms LeanKey.Machine.ChainFrame.returnRun
#print axioms LeanKey.Machine.ChainFrame.restore
