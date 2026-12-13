import verification.RV32ThetaParity
import verification.RV32ThetaXor

set_option autoImplicit false

namespace LeanKey.Machine.ThetaLane

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart LaneXor

theorem keep (top : UInt32) (initial : RV32Memory.Machine) (count : Nat) (pos : UInt32)
    (lo : 364 ≤ pos) (hi : pos ≤ 368) :
    RV32Word.load (RoundsColumn.result top initial count).data (top + pos) =
      RV32Word.load initial.data (top + pos) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsColumn.result
    split
    · rename_i fits
      have small : ∀ index : Fin 10, (ColumnLayout.slot index).toNat ≤ 360 := by decide
      have gap : (ColumnLayout.slot ⟨count, fits⟩).toNat + 4 ≤ pos.toNat :=
        Nat.le_trans (Nat.add_le_add_right (small _) 4) lo
      unfold RoundsColumn.next ColumnLayout.spill
      rw [XorFrame.load_other _ _ _ _ _ (ByteLayout.apart (UInt32.le_trans hi (by decide)) gap)]
      exact ih
    · exact ih

theorem recovered {regs : Frame.Regs} {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaParity.Ready regs input mid) :
    RoundsLane.joined mid.data (sp regs) = ld (absorbed input) 0 (by decide) ∧
    ∀ index : Fin 5, RoundsColumn.pair (sp regs) mid.data index =
      ld (absorbed input) (RoundsColumn.lane index) (UInt32.lt_trans (RoundsColumn.active index) (by decide)) := by
  obtain ⟨_, _, _, _, _, _, entry, entered, same, _⟩ := ready
  obtain ⟨_, _, _, _, _, bytes, read, unchanged, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, column, swept, _, saved⟩ := read
  rw [same, unchanged]
  constructor
  · obtain ⟨_, _, _, _, _, _, prior, initial, eq⟩ := swept
    unfold RoundsLane.joined
    rw [saved 368 (by decide) (by decide), saved 364 (by decide) (by decide), eq,
      keep _ _ _ _ (by decide) (by decide), keep _ _ _ 364 (by decide) (by decide)]
    exact initial.2.2.2.1
  · intro index
    have bounds : ∀ pos : Fin 10, 324 ≤ ColumnLayout.slot pos ∧ ColumnLayout.slot pos ≤ 428 := by decide
    unfold RoundsColumn.pair
    rw [saved _ (bounds (RoundsColumn.lower index)).1 (bounds _).2,
      saved _ (bounds (RoundsColumn.upper index)).1 (bounds _).2]
    exact swept.2.2.2.1 index

theorem computed {regs : Frame.Regs} {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaParity.Ready regs input mid) :
    let final := ThetaXor.result mid.cpu.regs mid.data
    pair (final 9) (final 8) = theta (absorbed input) 0 (by decide) := by
  obtain ⟨zero, lanes⟩ := recovered ready
  have eq := ThetaXor.value mid.cpu.regs mid.data
  dsimp only at eq ⊢
  rw [ready.2.1, ready.2.2.2.1] at eq
  apply eq.trans
  let lane := RoundsColumn.pair (sp regs) mid.data
  change RoundsLane.joined mid.data (sp regs) ^^^
    (lane 0 ^^^ lane 1 ^^^ lane 2 ^^^ lane 3 ^^^ lane 4) ^^^ _ = _
  unfold lane
  rw [zero, lanes 0, lanes 1, lanes 2, lanes 3, lanes 4]
  rfl

end LeanKey.Machine.ThetaLane

#print axioms LeanKey.Machine.ThetaLane.keep
#print axioms LeanKey.Machine.ThetaLane.recovered
#print axioms LeanKey.Machine.ThetaLane.computed
