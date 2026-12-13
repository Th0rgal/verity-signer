import verification.RV32ThetaParity

set_option autoImplicit false

namespace LeanKey.Machine.RhoSaved

open LeanNative LeanKey.Fast RoundsStack

theorem lane {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : RoundsLane.Ready regs input final) :
    RV32Word.load final.data (sp regs + 372) = 0xcccccccd := by
  obtain ⟨_, _, _, _, _, _, start, started, packed, _⟩ := ready
  have packTop : RoundsRead.registers start.cpu.regs start.data 2 = sp regs := started.2.1
  obtain ⟨_, _, _, _, _, _, entry, entered, gate, _⟩ := started
  have gateTop : RoundsSetup.registers entry.cpu.regs 2 = sp regs := entered.2.2.1
  rw [packed, RoundsPack.saved, RoundsPack.savedLow, packTop,
    XorFrame.load_other _ _ 364 372 _ (by decide), XorFrame.load_other _ _ 368 372 _ (by decide),
    gate, RoundsGate.saved, gateTop, XorFrame.load_other _ _ 16 372 _ (by decide),
    RoundsSetup.saved]
  simp (disch := decide) only [XorFrame.load_other, RV32Word.load_store]

theorem result (top : UInt32) (initial : RV32Memory.Machine) (count : Nat) :
    RV32Word.load (RoundsColumn.result top initial count).data (top + 372) =
      RV32Word.load initial.data (top + 372) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsColumn.result
    split
    · rename_i fits
      let index : Fin 10 := ⟨count, fits⟩
      have apart : ∀ (k : Fin 10) (i j : Fin 4),
          XorFrame.byteOffset 372 i ≠ XorFrame.byteOffset (ColumnLayout.slot k) j := by decide
      unfold RoundsColumn.next ColumnLayout.spill
      rw [XorFrame.load_other _ _ _ _ _ (apart index)]
      exact ih
    · exact ih

theorem column {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : RoundsColumn.Ready regs input final) :
    RV32Word.load final.data (sp regs + 372) = 0xcccccccd := by
  obtain ⟨_, _, _, _, _, _, prior, initial, rfl⟩ := ready
  exact (result (sp regs) prior 10).trans (lane initial)

theorem parity {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : ThetaParity.Ready regs input final) :
    RV32Word.load final.data (sp regs + 372) = 0xcccccccd := by
  obtain ⟨_, _, _, _, _, _, entry, entered, parityData, _⟩ := ready
  obtain ⟨_, _, _, _, _, bytes, loaded, entryData, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, prior, initial, _, preserved⟩ := loaded
  rw [parityData, entryData]
  exact (preserved 372 (by decide) (by decide)).trans (column initial)

end LeanKey.Machine.RhoSaved

#print axioms LeanKey.Machine.RhoSaved.lane
#print axioms LeanKey.Machine.RhoSaved.result
#print axioms LeanKey.Machine.RhoSaved.column
#print axioms LeanKey.Machine.RhoSaved.parity
