import verification.RV32RhoSweep
import verification.RV32RhoRead
import verification.RV32RhoTable

set_option autoImplicit false

namespace LeanKey.Machine.RhoSelected

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart RhoPointers

theorem initial {regs : Frame.Regs} {input : Buf} {mid : RV32Memory.Machine}
    (ready : RhoRead.Ready regs input mid) : Live 0 (sp regs) 1 mid.cpu.regs := by
  obtain ⟨_, top, ptr, _, _, _, _, prior, entered, _, eq⟩ := ready
  obtain ⟨_, _, base, lane, step, twenty, nine, twentyTwo, eight, _⟩ := entered
  refine ⟨top, ?_, ?_, ?_, ptr, ?_, ?_, ?_, ?_⟩
  all_goals rw [eq]
  · exact lane
  · exact step
  · exact base
  · exact fun _ => twenty
  · exact fun _ => twentyTwo
  · exact fun _ => eight
  · exact fun _ => nine

def selected (live : Frame.Regs) := RhoCases.registers (RhoSwitch.jumped live (RhoCases.target 0)) 0

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60063660 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 18 = 1 ∧
  final.cpu.regs 27 = (rhoF 1).toUInt32 ∧
  Frame.Represents final.data (ThetaWrite.written (absorbed input)) ∧
  ThetaWrite.resume (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ prior, RhoRead.Ready regs input prior ∧
    let loaded := RhoSweep.result 0 (sp regs) prior 87
    RhoMemory.Good (sp regs) prior.data final.data ∧ final.data = loaded.data ∧
    final.cpu.regs = selected loaded.cpu.regs

theorem choose {fetch rom : Fetch} {allowed : RV32Memory.Writable}
    (switch : RhoSwitch.Code fetch) (cases : RhoCases.Code fetch)
    (table : RhoTable.Table rom) (safe : RhoTable.Protected allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : RhoRead.Ready regs input mid) (loaded : RV32Memory.Machine)
    (inv : RhoSweep.Invariant 0 (sp regs) mid.data 87 loaded)
    (exactState : loaded = RhoSweep.result 0 (sp regs) mid 87) :
    ∃ final, RV32Memory.mappedRun fetch rom allowed 9 loaded = some final ∧ Ready regs input final := by
  obtain ⟨here, live, good⟩ := inv
  have top := live.1
  have lane := live.2.1
  have ran := RhoTable.indexed switch cases table safe loaded.cpu.regs loaded.data 0 lane
    (by rw [top]; exact stack.words 5) (by rw [top, good.2.1]; exact ready.2.2.2.2.1)
  rw [RhoSweep.endPoint.2] at here
  rw [← here] at ran
  have rep := ready.2.2.2.2.2.1
  have resume := ready.2.2.2.2.2.2.1
  have intact : Frame.Represents loaded.data (ThetaWrite.written (absorbed input)) := by
    intro pos fits
    rw [good.1 _ (Frame.arena_bound pos fits), rep pos fits]
  refine ⟨_, ran, rfl, top, lane, rfl, intact, ?_, mid, ready, good, congrArg (·.data) exactState, ?_⟩
  · rw [LaneResume.recover rep] at resume
    exact (congrArg ThetaWrite.resume (LaneResume.recover intact)).trans resume
  · exact congrArg (fun state : RV32Memory.Machine => selected state.cpu.regs) exactState

theorem advance {fetch rom : Fetch} (code : RhoLayout.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (switch : RhoSwitch.Code fetch)
    (cases : RhoCases.Code fetch) (table : RhoTable.Table rom) {allowed : RV32Memory.Writable}
    (safe : RhoTable.Protected allowed) (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : RhoRead.Ready regs input mid) :
    ∃ final, RV32Memory.mappedRun fetch rom allowed 881 mid = some final ∧ Ready regs input final := by
  obtain ⟨ran, inv⟩ := RhoSweep.sweep code runtime permits stack 0 mid ready.1 (initial ready) 87 (by decide)
  obtain ⟨final, selectedRun, result⟩ := choose switch cases table safe stack ready _ inv rfl
  rw [RhoSweep.endPoint.1] at ran
  exact ⟨final, (RV32Memory.mapped_append (RV32Memory.lift_mapped ran rom) 9).trans selectedRun, result⟩

end LeanKey.Machine.RhoSelected

#print axioms LeanKey.Machine.RhoSelected.initial
#print axioms LeanKey.Machine.RhoSelected.choose
#print axioms LeanKey.Machine.RhoSelected.advance
