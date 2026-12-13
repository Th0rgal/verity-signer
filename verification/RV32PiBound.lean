import verification.RV32RhoSelected

set_option autoImplicit false

namespace LeanKey.Machine.PiBound

open LeanNative LeanKey.Fast RoundsStack

theorem lane {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : RoundsLane.Ready regs input final) :
    RV32Word.load final.data (sp regs + 24) = 8167 := by
  obtain ⟨_, _, _, _, _, _, start, started, packed, _⟩ := ready
  have packTop : RoundsRead.registers start.cpu.regs start.data 2 = sp regs := started.2.1
  obtain ⟨_, _, _, _, _, _, entry, entered, gate, _⟩ := started
  have gateTop : RoundsSetup.registers entry.cpu.regs 2 = sp regs := entered.2.2.1
  rw [packed, RoundsPack.saved, RoundsPack.savedLow, packTop,
    XorFrame.load_other _ _ 364 24 _ (by decide), XorFrame.load_other _ _ 368 24 _ (by decide),
    gate, RoundsGate.saved, gateTop, XorFrame.load_other _ _ 16 24 _ (by decide),
    RoundsSetup.saved]
  simp (disch := decide) only [XorFrame.load_other, RV32Word.load_store]

private theorem columnResult (top : UInt32) (initial : RV32Memory.Machine) (count : Nat) :
    RV32Word.load (RoundsColumn.result top initial count).data (top + 24) =
      RV32Word.load initial.data (top + 24) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsColumn.result
    split
    · rename_i fits
      let index : Fin 10 := ⟨count, fits⟩
      have apart : ∀ (k : Fin 10) (i j : Fin 4),
          XorFrame.byteOffset 24 i ≠ XorFrame.byteOffset (ColumnLayout.slot k) j := by decide
      unfold RoundsColumn.next ColumnLayout.spill
      rw [XorFrame.load_other _ _ _ _ _ (apart index)]
      exact ih
    · exact ih

private theorem byteResult (top : UInt32) (initial : RV32Memory.Machine) (count : Nat) :
    RV32Word.load (RoundsBytes.result top initial count).data (top + 24) =
      RV32Word.load initial.data (top + 24) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsBytes.result
    split
    · rename_i fits
      let index : Fin 27 := ⟨count, fits⟩
      have apart : ∀ (k : Fin 27) (i j : Fin 4),
          XorFrame.byteOffset 24 i ≠ XorFrame.byteOffset (ByteLayout.slot k) j := by decide
      unfold RoundsBytes.next ByteLayout.spill
      rw [XorFrame.load_other _ _ _ _ _ (apart index)]
      exact ih
    · exact ih

theorem column {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : RoundsColumn.Ready regs input final) :
    RV32Word.load final.data (sp regs + 24) = 8167 := by
  obtain ⟨_, _, _, _, _, _, prior, initial, rfl⟩ := ready
  exact (columnResult (sp regs) prior 10).trans (lane initial)

theorem parity {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : ThetaParity.Ready regs input final) :
    RV32Word.load final.data (sp regs + 24) = 8167 := by
  obtain ⟨_, _, _, _, _, _, entry, entered, parityData, _⟩ := ready
  obtain ⟨_, _, _, _, _, bytes, loaded, entryData, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, prior, initial, sweep, _⟩ := loaded
  rw [parityData, entryData, sweep]
  exact (byteResult (sp regs) prior 27).trans (column initial)

theorem entry {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {final : RV32Memory.Machine} (ready : RhoEntry.Ready regs input final) :
    RV32Word.load final.data (sp regs + 24) = 8167 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, written, stored, same, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, prior, computed, writes, _⟩ := stored
  rw [same, writes, ← parity computed]
  apply RV32Word.load_congr <;> apply RhoEntry.outside
  all_goals try rw [UInt32.add_assoc]
  all_goals exact stack.apart _ (by decide)

theorem read {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {final : RV32Memory.Machine} (ready : RhoRead.Ready regs input final) :
    RV32Word.load final.data (sp regs + 24) = 8167 := by
  obtain ⟨_, _, _, _, _, _, _, prior, entered, stored, _⟩ := ready
  rw [stored, XorFrame.load_other _ _ 368 24 _ (by decide)]
  exact entry stack entered

theorem sweepResult (index : RhoPointers.Lane) (top : UInt32)
    (initial : RV32Memory.Machine) (count : Nat) (fits : count ≤ 87) :
    RV32Word.load (RhoSweep.result index top initial count).data (top + 24) =
      RV32Word.load initial.data (top + 24) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    let i : Fin 87 := ⟨count, fits⟩
    unfold RhoSweep.result RhoSweep.update RhoLayout.slot
    split
    · rename_i spill
      obtain ⟨lo, hi, _⟩ := (RhoLayout.layout i).2 spill
      let offset := (RhoLayout.pos (count + 1)).toUInt32
      have exactPos : offset.toNat = RhoLayout.pos (i.val + 1) := by
        change RhoLayout.pos (i.val + 1) % 4294967296 = _
        exact Nat.mod_eq_of_lt (by omega)
      have small : offset ≤ 428 := by
        rw [UInt32.le_iff_toNat_le, exactPos]
        change RhoLayout.pos (i.val + 1) ≤ 428
        omega
      refine (XorFrame.load_other _ top offset 24 _ ?_).trans (ih (Nat.le_of_succ_le fits))
      intro left right
      exact Ne.symm (ByteLayout.apart (other := 24) small (show 24 + 4 ≤ offset.toNat by omega) right left)
    · exact ih (Nat.le_of_succ_le fits)

theorem selected {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {final : RV32Memory.Machine} (ready : RhoSelected.Ready regs input final) :
    RV32Word.load final.data (sp regs + 24) = 8167 := by
  obtain ⟨_, _, _, _, _, _, prior, loaded, _, stored, _⟩ := ready
  rw [stored, sweepResult 0 (sp regs) prior 87 (by decide)]
  exact read stack loaded

end LeanKey.Machine.PiBound

#print axioms LeanKey.Machine.PiBound.sweepResult
#print axioms LeanKey.Machine.PiBound.selected
