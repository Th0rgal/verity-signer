import verification.RV32PiReady

set_option autoImplicit false

namespace LeanKey.Machine.PiPointer

open LeanNative LeanKey.Fast RoundsStack

theorem sweep (index : RhoPointers.Lane) (top : UInt32) (initial : RV32Memory.Machine)
    (count : Nat) (fits : count ≤ 87) :
    RV32Word.load (RhoSweep.result index top initial count).data (top + 376) =
      RV32Word.load initial.data (top + 376) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have apart : ∀ (i : Fin 87), RhoLayout.dst (i.val + 1) = 10 → ∀ left right : Fin 4,
        XorFrame.byteOffset 376 left ≠
          XorFrame.byteOffset (RhoLayout.pos (i.val + 1)).toUInt32 right := by decide +kernel
    unfold RhoSweep.result RhoSweep.update RhoLayout.slot
    split
    · rename_i spill
      exact (XorFrame.load_other _ _ _ _ _ (apart ⟨count, fits⟩ spill)).trans
        (ih (Nat.le_of_succ_le fits))
    exact ih (Nat.le_of_succ_le fits)

theorem read {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {final : RV32Memory.Machine} (ready : RhoRead.Ready regs input final) :
    RV32Word.load final.data (sp regs + 376) = Wipe.base := by
  obtain ⟨_, _, _, _, _, _, _, prior, entered, stored, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, written, storedLane, same, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, calculated, computed, writes, _⟩ := storedLane
  obtain ⟨_, _, _, _, _, _, entry, initial, unchangedData, _⟩ := computed
  rw [stored, XorFrame.load_other _ _ 368 376 _ (by decide), same, writes, unchangedData,
    ← initial.2.2.1]
  apply RV32Word.load_congr <;> apply RhoEntry.outside
  all_goals try rw [UInt32.add_assoc]
  all_goals exact stack.apart _ (by decide)

theorem saved {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {final : RV32Memory.Machine} (ready : PiReady.Ready regs input final) :
    RV32Word.load final.data (sp regs + 376) = Wipe.base := by
  obtain ⟨_, _, _, _, _, _, _, _, _, prior, guarded, same, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, checked, selected, stored, _⟩ := guarded
  have top := selected.2.1
  obtain ⟨_, _, _, _, _, _, initial, loaded, _, swept, _⟩ := selected
  rw [same, stored, PiGate.saved, top, XorFrame.load_other _ _ 32 376 _ (by decide),
    XorFrame.load_other _ _ 28 376 _ (by decide), swept, sweep 0 (sp regs) initial 87 (by decide)]
  exact read stack loaded

end LeanKey.Machine.PiPointer

#print axioms LeanKey.Machine.PiPointer.sweep
#print axioms LeanKey.Machine.PiPointer.read
#print axioms LeanKey.Machine.PiPointer.saved
