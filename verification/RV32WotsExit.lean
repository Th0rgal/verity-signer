import verification.RV32WotsFrame
import verification.RV32SpongeReturn

set_option autoImplicit false

namespace LeanKey.Machine.WotsExit

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60066718 = some (.addi 19 1) ∧
  fetchInst fetch 0x6006671a = some (.addi 25 18) ∧
  fetchInst fetch 0x6006671c = some (.addi 24 18) ∧
  fetchInst fetch 0x6006671e = some (.immediate 10 0 36) ∧
  fetchInst fetch 0x60066722 = some (.equality false true 19 10 (0 - 74))

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Frame.Regs) (r : Reg) : UInt32 :=
  if r = 19 then live 19 + 1 else if r = 25 then live 25 + 18
  else if r = 24 then live 24 + 18 else if r = 10 then 36 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (live : Frame.Regs)
    (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x60066718, live⟩, data⟩ =
      some ⟨⟨if live 19 + 1 = 36 then 0x600666d8 else 0x60066726, registers live⟩, data⟩ := by
  obtain ⟨inc, offset, pointer, size, branch⟩ := code
  rw [reg_next _ inc, reg_next _ offset, reg_next _ pointer, reg_next _ size, reg_next _ branch]
  simp [RV32Memory.run, execute, State.read, State.write]
  constructor
  · by_cases eq : live 19 + 1 = 36 <;> simp [eq] <;> rfl
  · funext r
    by_cases h : r = 19
    · subst r; rfl
    by_cases h' : r = 25
    · subst r; rfl
    by_cases h'' : r = 24
    · subst r; rfl
    by_cases a : r = 10 <;> simp [registers, *]

def reloads : List Assignment := [
  ⟨10, .binary true .add 0 18⟩,
  ⟨1, .reload 124⟩, ⟨8, .reload 120⟩, ⟨9, .reload 116⟩, ⟨18, .reload 112⟩,
  ⟨19, .reload 108⟩, ⟨20, .reload 104⟩, ⟨21, .reload 100⟩, ⟨22, .reload 96⟩,
  ⟨23, .reload 92⟩, ⟨24, .reload 88⟩, ⟨25, .reload 84⟩, ⟨26, .reload 80⟩, ⟨27, .reload 76⟩]

def ReturnCode (fetch : Fetch) : Prop :=
  check fetch 0x600666d8 reloads = true ∧
  fetchInst fetch 0x600666f4 = some (.addi 2 128) ∧ fetchInst fetch 0x600666f6 = some (.jr 1)

instance (fetch : Fetch) : Decidable (ReturnCode fetch) := by unfold ReturnCode; infer_instance

def reloaded (live : Frame.Regs) (data : RV32Memory.Bytes) :=
  reloads.foldl (update (fun off => RV32Word.load data (live 2 + off))) live

def returned (live : Frame.Regs) (data : RV32Memory.Bytes) (r : Reg) :=
  if r = 2 then live 2 + 128 else reloaded live data r

theorem returnRun {fetch : Fetch} (code : ReturnCode fetch) (allowed : Writable)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (access : WotsFrame.Access allowed (live 2)) :
    RV32Memory.run fetch allowed 16 ⟨⟨0x600666d8, live⟩, data⟩ =
      some ⟨⟨RV32Word.load data (live 2 + 124) &&& 0xfffffffe, returned live data⟩, data⟩ := by
  have perms : Permits allowed (live 2) reloads := by
    simp only [reloads, Permits, true_and, and_true]
    exact ⟨access 12, access 11, access 10, access 9, access 8, access 7, access 6, access 5,
      access 4, access 3, access 2, access 1, access 0⟩
  have ran := validate (regs := live) code.1 perms data
  change RV32Memory.run fetch allowed 14 ⟨⟨0x600666d8, live⟩, data⟩ =
    some ⟨⟨0x600666f4, reloaded live data⟩, data⟩ at ran
  rw [show 16 = 14 + 2 by decide, run_append ran 2, reg_next _ code.2.1, reg_next _ code.2.2]
  have sp : reloaded live data 2 = live 2 := rfl
  have link : reloaded live data 1 = RV32Word.load data (live 2 + 124) := rfl
  simp [RV32Memory.run, execute, State.read, State.write, sp, link]
  funext r
  by_cases h : r = 2 <;> simp [returned, h]

theorem finish {fetch : Fetch} (code : Code fetch) (pop : ReturnCode fetch) (allowed : Writable)
    (live caller : Frame.Regs) (data : RV32Memory.Bytes) (last : live 19 + 1 = 36)
    (top : live 2 = WotsFrame.sp caller) (access : WotsFrame.Access allowed (live 2))
    (intact : WotsFrame.Intact caller data) :
    let final := returned (registers live) data
    RV32Memory.run fetch allowed 21 ⟨⟨0x60066718, live⟩, data⟩ =
      some ⟨⟨caller 1 &&& 0xfffffffe, final⟩, data⟩ ∧ final 10 = live 18 ∧
      final 2 = caller 2 ∧ SpongeReturn.Restored final caller := by
  have branch := run code allowed live data
  rw [ite_eq_left last] at branch
  have popRun := returnRun pop allowed (registers live) data access
  have link : RV32Word.load data (live 2 + 124) = caller 1 := top ▸ intact.1
  change RV32Memory.run fetch allowed 16 _ =
    some ⟨⟨RV32Word.load data (live 2 + 124) &&& 0xfffffffe, _⟩, data⟩ at popRun
  rw [link] at popRun
  refine ⟨(run_append branch 16).trans popRun, UInt32.zero_add _, ?_, ?_⟩
  · change live 2 + 128 = caller 2
    rw [top, WotsFrame.sp, UInt32.sub_add_cancel]
  · unfold WotsFrame.Intact at intact
    rw [← top] at intact
    exact intact

theorem leaf {fetch : Fetch} (code : Code fetch) (pop : ReturnCode fetch) (allowed : Writable)
    (live caller : Frame.Regs) (data : RV32Memory.Bytes) (last : live 19 = 35)
    (top : live 2 = WotsFrame.sp caller) (access : WotsFrame.Access allowed (live 2))
    (intact : WotsFrame.Intact caller data) (link : caller 1 = 0x6006a2e2) (base : live 18 = Wipe.base) :
    ∃ final, RV32Memory.run fetch allowed 21 ⟨⟨0x60066718, live⟩, data⟩ =
      some ⟨⟨0x6006a2e2, final⟩, data⟩ ∧ final 10 = Wipe.base ∧ final 2 = caller 2 ∧
      SpongeReturn.Restored final caller := by
  obtain ⟨ran, value, stack, abi⟩ := finish code pop allowed live caller data (last ▸ rfl) top access intact
  rw [link] at ran
  exact ⟨_, ran, value.trans base, stack, abi⟩

end LeanKey.Machine.WotsExit

#print axioms LeanKey.Machine.WotsExit.run
#print axioms LeanKey.Machine.WotsExit.returnRun
#print axioms LeanKey.Machine.WotsExit.finish
#print axioms LeanKey.Machine.WotsExit.leaf
