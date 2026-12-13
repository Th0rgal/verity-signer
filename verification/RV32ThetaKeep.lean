import verification.RV32RhoEntry

set_option autoImplicit false

namespace LeanKey.Machine.ThetaKeep

open LeanNative LeanKey.Fast RoundsStack

def Slots (top : UInt32) (data : RV32Memory.Bytes) : Prop :=
  let word := fun off => RV32Word.load data (top + off)
  word 0 = 0x80008008 ∧ word 4 = 0x8082 ∧ word 8 = 0x80000001 ∧
  word 12 = 0x600743ac ∧ word 16 = 0

private theorem lane {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (ready : RoundsLane.Ready regs input final) : Slots (sp regs) final.data := by
  obtain ⟨_, _, _, _, _, _, start, started, packed, _⟩ := ready
  have packTop : RoundsRead.registers start.cpu.regs start.data 2 = sp regs := started.2.1
  obtain ⟨_, _, _, _, _, _, entry, entered, gate, _⟩ := started
  have gateTop : RoundsSetup.registers entry.cpu.regs 2 = sp regs := entered.2.2.1
  rw [packed, RoundsPack.saved, RoundsPack.savedLow, packTop, gate, RoundsGate.saved, gateTop,
    RoundsSetup.saved]
  unfold Slots
  dsimp only
  repeat' apply And.intro
  all_goals simp (disch := decide) only [XorFrame.load_other, RV32Word.load_store]
  rfl

private theorem column (top : UInt32) (initial : RV32Memory.Machine) (count : Nat)
    (off : UInt32) (small : off ≤ 16) :
    RV32Word.load (RoundsColumn.result top initial count).data (top + off) =
      RV32Word.load initial.data (top + off) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsColumn.result
    split
    · rename_i fits
      let i : Fin 10 := ⟨count, fits⟩
      have bounds : ∀ j : Fin 10, 20 ≤ (ColumnLayout.slot j).toNat ∧ ColumnLayout.slot j ≤ 428 := by decide
      have gap := (bounds i).1
      change off.toNat ≤ 16 at small
      refine (XorFrame.load_other _ top (ColumnLayout.slot i) off _ ?_).trans ih
      intro a b
      exact Ne.symm (ByteLayout.apart (bounds i).2 (by omega : off.toNat + 4 ≤ _) b a)
    · exact ih

private theorem bytes (top : UInt32) (initial : RV32Memory.Machine) (count : Nat)
    (off : UInt32) (small : off ≤ 16) :
    RV32Word.load (RoundsBytes.result top initial count).data (top + off) =
      RV32Word.load initial.data (top + off) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold RoundsBytes.result
    split
    · rename_i fits
      let i : Fin 27 := ⟨count, fits⟩
      have bounds : ∀ j : Fin 27, 20 ≤ (ByteLayout.slot j).toNat ∧ ByteLayout.slot j ≤ 428 := by decide
      have gap := (bounds i).1
      change off.toNat ≤ 16 at small
      refine (XorFrame.load_other _ top (ByteLayout.slot i) off _ ?_).trans ih
      intro a b
      exact Ne.symm (ByteLayout.apart (bounds i).2 (by omega : off.toNat + 4 ≤ _) b a)
    · exact ih

private theorem transfer {top : UInt32} {before after : RV32Memory.Bytes}
    (same : ∀ off : UInt32, off ≤ 16 → RV32Word.load after (top + off) = RV32Word.load before (top + off))
    (slots : Slots top before) : Slots top after := by
  unfold Slots at slots ⊢
  dsimp only
  rw [same 0 (by decide), same 4 (by decide), same 8 (by decide), same 12 (by decide), same 16 (by decide)]
  exact slots

theorem parity {regs : Frame.Regs} {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaParity.Ready regs input mid) : Slots (sp regs) mid.data := by
  obtain ⟨_, _, _, _, _, _, entry, entered, parityData, _⟩ := ready
  obtain ⟨_, _, _, _, _, bytesState, loaded, entryData, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, columnState, computed, swept, _⟩ := loaded
  obtain ⟨_, _, _, _, _, _, initial, start, rfl⟩ := computed
  rw [parityData, entryData, swept]
  exact transfer (bytes _ _ 27) (transfer (column _ initial 10) (lane start))

theorem slots {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : ThetaWrite.Ready regs input mid) :
    Slots (sp regs) mid.data := by
  obtain ⟨_, _, _, _, _, _, prior, computed, saved, _⟩ := ready
  rw [saved]
  apply transfer _ (parity computed)
  intro off bound
  apply RV32Word.load_congr <;> apply RhoEntry.outside
  all_goals try rw [UInt32.add_assoc]
  all_goals apply stack.apart
  all_goals change off.toNat ≤ 16 at bound
  all_goals simp (config := { ground := true }) only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
  all_goals omega

end LeanKey.Machine.ThetaKeep

#print axioms LeanKey.Machine.ThetaKeep.parity
#print axioms LeanKey.Machine.ThetaKeep.slots
