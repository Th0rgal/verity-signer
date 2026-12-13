import verification.RV32RhoEntry

set_option autoImplicit false

namespace LeanKey.Machine.RhoBase

open LeanNative LeanKey.Fast RoundsStack

theorem lane {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : RoundsLane.Ready regs input final) :
    RV32Word.load final.data (sp regs + 20) = 0x60074354 := by
  obtain ⟨_, _, _, _, _, _, start, started, packed, _⟩ := ready
  have packTop : RoundsRead.registers start.cpu.regs start.data 2 = sp regs := started.2.1
  obtain ⟨_, _, _, _, _, _, entry, entered, gate, _⟩ := started
  have gateTop : RoundsSetup.registers entry.cpu.regs 2 = sp regs := entered.2.2.1
  rw [packed, RoundsPack.saved, RoundsPack.savedLow, packTop,
    XorFrame.load_other _ _ 364 20 _ (by decide), XorFrame.load_other _ _ 368 20 _ (by decide),
    gate, RoundsGate.saved, gateTop, XorFrame.load_other _ _ 16 20 _ (by decide),
    RoundsSetup.saved]
  simp (disch := decide) only [XorFrame.load_other, RV32Word.load_store]

private theorem columnResult (top : UInt32) (initial : RV32Memory.Machine) (count : Nat) :
    RV32Word.load (RoundsColumn.result top initial count).data (top + 20) =
      RV32Word.load initial.data (top + 20) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsColumn.result
    split
    · rename_i fits
      let index : Fin 10 := ⟨count, fits⟩
      have apart : ∀ (k : Fin 10) (i j : Fin 4),
          XorFrame.byteOffset 20 i ≠ XorFrame.byteOffset (ColumnLayout.slot k) j := by decide
      unfold RoundsColumn.next ColumnLayout.spill
      rw [XorFrame.load_other _ _ _ _ _ (apart index)]
      exact ih
    · exact ih

private theorem byteResult (top : UInt32) (initial : RV32Memory.Machine) (count : Nat) :
    RV32Word.load (RoundsBytes.result top initial count).data (top + 20) =
      RV32Word.load initial.data (top + 20) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsBytes.result
    split
    · rename_i fits
      let index : Fin 27 := ⟨count, fits⟩
      have apart : ∀ (k : Fin 27) (i j : Fin 4),
          XorFrame.byteOffset 20 i ≠ XorFrame.byteOffset (ByteLayout.slot k) j := by decide
      unfold RoundsBytes.next ByteLayout.spill
      rw [XorFrame.load_other _ _ _ _ _ (apart index)]
      exact ih
    · exact ih

theorem column {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : RoundsColumn.Ready regs input final) :
    RV32Word.load final.data (sp regs + 20) = 0x60074354 := by
  obtain ⟨_, _, _, _, _, _, prior, initial, rfl⟩ := ready
  exact (columnResult (sp regs) prior 10).trans (lane initial)

theorem parity {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : ThetaParity.Ready regs input final) :
    RV32Word.load final.data (sp regs + 20) = 0x60074354 := by
  obtain ⟨_, _, _, _, _, _, entry, entered, parityData, _⟩ := ready
  obtain ⟨_, _, _, _, _, bytes, loaded, entryData, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, prior, initial, sweep, _⟩ := loaded
  rw [parityData, entryData, sweep]
  exact (byteResult (sp regs) prior 27).trans (column initial)

theorem entry {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {final : RV32Memory.Machine} (ready : RhoEntry.Ready regs input final) :
    RV32Word.load final.data (sp regs + 20) = 0x60074354 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, written, stored, same, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, prior, computed, writes, _⟩ := stored
  rw [same, writes, ← parity computed]
  apply RV32Word.load_congr <;> apply RhoEntry.outside
  all_goals try rw [UInt32.add_assoc]
  all_goals exact stack.apart _ (by decide)

end LeanKey.Machine.RhoBase

#print axioms LeanKey.Machine.RhoBase.lane
#print axioms LeanKey.Machine.RhoBase.column
#print axioms LeanKey.Machine.RhoBase.parity
#print axioms LeanKey.Machine.RhoBase.entry
