import verification.RV32ByteLayout
import verification.RV32RoundsByte

set_option autoImplicit false

namespace LeanKey.Machine.RoundsBytes

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack ByteLayout

def Code (fetch : Fetch) := ∀ index : Fin 27,
  RoundsByte.Code fetch (pc index.val) (offset index) (slot index) (short index)

def next (top : UInt32) (current : RV32Memory.Machine) (index : Fin 27) : RV32Memory.Machine :=
  ⟨⟨pc (index.val + 1), RoundsRead.readRegs current.cpu.regs current.data (pc index.val) 10 (offset index)⟩,
    spill top current.data index⟩

def result (top : UInt32) (initial : RV32Memory.Machine) : Nat → RV32Memory.Machine
  | 0 => initial
  | count + 1 =>
    let prior := result top initial count
    if fits : count < 27 then next top prior ⟨count, fits⟩ else prior

def Invariant (top : UInt32) (original : RV32Memory.Bytes) (count : Nat) (current : RV32Memory.Machine) :=
  current.cpu.pc = pc count ∧ current.cpu.regs 2 = top ∧ current.cpu.regs 24 = Wipe.base ∧
    ColumnLayout.Same original current.data ∧ Words top original current.data count ∧
    ByteLayout.Preserved top original current.data

theorem sweep {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {mid : RV32Memory.Machine} (start : mid.cpu.pc = pc 0)
    (top : mid.cpu.regs 2 = sp regs) (base : mid.cpu.regs 24 = Wipe.base) (count : Nat) (fits : count ≤ 27) :
    RV32Memory.run fetch allowed (10 * count) mid = some (result (sp regs) mid count) ∧
    Invariant (sp regs) mid.data count (result (sp regs) mid count) := by
  induction count with
  | zero => exact ⟨rfl, start, top, base, fun _ _ => rfl, fun _ small => (Nat.not_lt_zero _ small).elim,
      fun _ _ _ => rfl⟩
  | succ count ih =>
    let index : Fin 27 := ⟨count, fits⟩
    let prior := result (sp regs) mid count
    obtain ⟨ran, here, current, pointer, same, words, saved⟩ := ih (Nat.le_of_succ_le fits)
    obtain ⟨_, field, width, lo, hi⟩ := slots index
    have access : RV32Memory.wordAllowed allowed (prior.cpu.regs 2 + slot index) = true := by
      rw [show prior.cpu.regs 2 = sp regs from current, field]
      exact stack.words ⟨80 - index.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide)⟩
    have step := RoundsByte.run (code index) runtime allowed prior.cpu.regs prior.data pointer access
      (permits _ lo hi)
    have doneStep : RV32Memory.run fetch allowed 10 prior = some (next (sp regs) prior index) := by
      rw [width, show prior.cpu.regs 2 = sp regs from current,
        show pc index.val = prior.cpu.pc from here.symm] at step
      unfold next spill
      rw [show pc index.val = prior.cpu.pc from here.symm]
      exact step
    rw [Nat.mul_succ, RV32Memory.run_append ran, result, dite_eq_left (show count < 27 from fits)]
    exact ⟨doneStep, rfl, current, pointer, extend stack index same words saved⟩

private theorem frameWords (top : UInt32) (input : RoundState.Input) (initial : RV32Memory.Machine)
    (frame : RoundState.Words top input initial.data) (count : Nat) :
    RoundState.Words top input (result top initial count).data := by
  induction count with
  | zero => exact frame
  | succ count ih =>
    unfold result
    split
    · rename_i fits
      let i : Fin 27 := ⟨count, fits⟩
      have bounds : ∀ j : Fin 27, 28 ≤ (slot j).toNat ∧ (slot j).toNat ≤ 368 := by decide
      exact RoundState.store ih (slot i) _ (bounds i).1 (bounds i).2
    · exact ih

def Ready (regs : Frame.Regs) (input : RoundState.Input) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062b7e ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    (∀ index : Fin 27, RV32Word.load final.data (sp regs + slot index) =
      (_root_.Spec.Fast.at_ input.buf (offset index).toNat).toUInt32) ∧
    Frame.Represents final.data input.buf ∧
    RoundState.Words (sp regs) input final.data ∧
    ∃ prior, RoundsColumn.Ready regs input prior ∧ final = result (sp regs) prior 27 ∧
      ByteLayout.Preserved (sp regs) prior.data final.data

theorem advance {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : RoundState.Input} {mid : RV32Memory.Machine}
    (ready : RoundsColumn.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 270 mid = some final ∧ Ready regs input final := by
  have witness := ready
  obtain ⟨start, top, base, _, rep, frame, _⟩ := ready
  obtain ⟨ran, stop, current, pointer, same, words, saved⟩ :=
    sweep code runtime permits stack (mid := mid) start top base 27 (by decide)
  have intact : Frame.Represents (result (sp regs) mid 27).data input.buf := by
    intro pos fits
    rw [same _ (Frame.arena_bound pos fits), rep pos fits]
  refine ⟨_, ran, stop, current, pointer, ?_, intact, ?_, mid, witness, rfl, saved⟩
  · intro index
    have small : ∀ pos : Fin 27, (offset pos).toNat < arena := by decide +kernel
    have byte := rep _ (small index)
    rw [UInt32.ofNat_toNat] at byte
    rw [words _ index.isLt, byte]
  · exact frameWords _ _ _ frame 27

end LeanKey.Machine.RoundsBytes

#print axioms LeanKey.Machine.RoundsBytes.sweep
#print axioms LeanKey.Machine.RoundsBytes.advance
