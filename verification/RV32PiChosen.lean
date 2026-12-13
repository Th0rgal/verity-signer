import verification.RV32PiFirst
import verification.RV32PiWindow

set_option autoImplicit false

namespace LeanKey.Machine.PiChosen

open LeanNative LeanNative.RV32Leaf RoundsStack RhoPointers LeanKey.Fast

def Ready (top : UInt32) (index : Lane) (buf : Buf) (final : RV32Memory.Machine) :=
  let live := final.cpu.regs
  final.cpu.pc = 0x60063660 ∧ live 2 = top ∧ live 18 = lane index ∧ live 19 = 0xcccccccd ∧
  live 21 = stride index ∧ live 23 = lane index + 1 ∧ live 25 = lane index + 4 ∧
  live 26 = 2 * lane index ∧ live 27 = (rhoF (lane index)).toUInt32 ∧
  RoundState.Pointers top final.data ∧ Frame.Represents final.data buf ∧
  ∃ original, Frame.Represents original buf ∧ PiWindow.Ready index top original
    (PiGate.registers (PiIndex.registers live)) (PiGate.saved live final.data)

theorem selected {index : Lane} {top : UInt32} {buf : Buf} {initial loaded : RV32Memory.Machine}
    (ready : PiFirst.Ready top index buf initial) (inv : RhoSweep.Invariant index top initial.data 87 loaded)
    (exactState : loaded = RhoSweep.result index top initial 87) {chosen : Frame.Regs}
    (selected : PiDispatch.Selected index loaded.cpu.regs chosen) :
    Ready top index buf ⟨⟨0x60063660, chosen⟩, loaded.data⟩ := by
  obtain ⟨_, _, slots, rep, first, magic, rightEq, leftEq, twice⟩ := ready
  obtain ⟨_, live, good⟩ := inv
  have preserved (reg : Reg) (stable : reg = 19 ∨ reg = 23 ∨ reg = 25 ∨ reg = 26) :
      chosen reg = initial.cpu.regs reg := by
    have keep : reg ≠ 10 ∧ reg ≠ 11 ∧ reg ≠ 27 := by
      rcases stable with rfl | rfl | rfl | rfl <;> decide
    rw [selected.2 reg keep.1 keep.2.1 keep.2.2, exactState]
    exact RhoValues.untouched index top initial 87 reg stable
  have spEq := (selected.2 2 (by decide) (by decide) (by decide)).trans live.1
  refine ⟨rfl, spEq, (selected.2 18 (by decide) (by decide) (by decide)).trans live.2.1,
    (preserved 19 (by decide)).trans magic,
    (selected.2 21 (by decide) (by decide) (by decide)).trans live.2.2.1,
    (preserved 23 (by decide)).trans rightEq, (preserved 25 (by decide)).trans leftEq,
    (preserved 26 (by decide)).trans twice, selected.1, ?_, ?_, initial.data, rep,
    PiWindow.swept index top initial loaded chosen selected spEq first good exactState⟩
  · refine ⟨good.2.1.trans slots.1, ?_, good.2.2.2.trans slots.2.2.1, ?_⟩
    · change RV32Word.load loaded.data (top + 24) = _
      rw [exactState, PiBound.sweepResult _ _ _ _ (by decide)]
      exact slots.2.1
    · change RV32Word.load loaded.data (top + 376) = _
      rw [exactState, PiPointer.sweep _ _ _ _ (by decide)]
      exact slots.2.2.2
  · intro pos fits
    exact (good.1 _ (Frame.arena_bound pos fits)).trans (rep pos fits)

theorem advanceKept {fetch rom : Fetch} (code : RhoLayout.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (switch : RhoSwitch.Code fetch)
    (cases : RhoCases.Code fetch) (alt : RhoDefault.Code fetch) (table : RhoTable.Table rom)
    {allowed : RV32Memory.Writable} (safe : RhoTable.Protected allowed) (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {index : Lane} {buf : Buf} {mid : RV32Memory.Machine}
    (ready : PiFirst.Ready (sp regs) index buf mid) :
    ∃ steps final, RV32Memory.mappedRun fetch rom allowed steps mid = some final ∧ RoundKeep.Kept (sp regs) mid.data final.data ∧
      Ready (sp regs) index buf final := by
  obtain ⟨ran, inv⟩ := RhoSweep.sweep code runtime permits stack index mid ready.1 ready.2.1 87 (by decide)
  generalize eq : RhoSweep.result index (sp regs) mid 87 = loaded at ran inv
  have top := inv.2.1.1
  obtain ⟨steps, chosen, jumped, live⟩ := PiDispatch.run switch cases alt table safe index
    loaded.cpu.regs loaded.data inv.2.1.2.1 inv.2.1.2.2.1 (by rw [top]; exact stack.words 5)
    (by rw [top, inv.2.2.2.1]; exact ready.2.2.1.1)
  have pc := inv.1.trans RhoSweep.endPoint.2
  rw [← pc] at jumped
  have kept : RoundKeep.Kept (sp regs) mid.data loaded.data := by
    rw [← eq]
    exact PiKeep.sweep index (sp regs) mid 87 (by decide)
  exact ⟨_, _, (RV32Memory.mapped_append (RV32Memory.lift_mapped ran rom) steps).trans jumped,
    kept, selected ready inv eq.symm live⟩

theorem advance {fetch rom : Fetch} (code : RhoLayout.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (switch : RhoSwitch.Code fetch)
    (cases : RhoCases.Code fetch) (alt : RhoDefault.Code fetch) (table : RhoTable.Table rom)
    {allowed : RV32Memory.Writable} (safe : RhoTable.Protected allowed) (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {index : Lane} {buf : Buf} {mid : RV32Memory.Machine}
    (ready : PiFirst.Ready (sp regs) index buf mid) :
    ∃ steps final, RV32Memory.mappedRun fetch rom allowed steps mid = some final ∧
      Ready (sp regs) index buf final := by
  obtain ⟨steps, final, ran, _, result⟩ := advanceKept code runtime switch cases alt table safe permits stack ready
  exact ⟨steps, final, ran, result⟩

end LeanKey.Machine.PiChosen

#print axioms LeanKey.Machine.PiChosen.selected
#print axioms LeanKey.Machine.PiChosen.advance

#print axioms LeanKey.Machine.PiChosen.advanceKept
