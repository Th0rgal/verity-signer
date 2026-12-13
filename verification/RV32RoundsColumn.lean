import verification.RV32ColumnLayout
import verification.RV32RoundsWord
import verification.RV32RoundsColumnValue

set_option autoImplicit false

namespace LeanKey.Machine.RoundsColumn

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack ColumnLayout

def Code (fetch : Fetch) := ∀ index : Fin 10,
  RoundsWord.Code fetch (pc index.val) (offset index) (slot index)

def next (top : UInt32) (current : RV32Memory.Machine) (index : Fin 10) : RV32Memory.Machine :=
  ⟨⟨pc (index.val + 1), RoundsWord.registers current.cpu.regs current.data (pc index.val) (offset index)⟩,
    spill top current.data index⟩

def result (top : UInt32) (initial : RV32Memory.Machine) : Nat → RV32Memory.Machine
  | 0 => initial
  | count + 1 =>
    let prior := result top initial count
    if fits : count < 10 then next top prior ⟨count, fits⟩ else prior

def Invariant (top : UInt32) (original : RV32Memory.Bytes) (count : Nat) (current : RV32Memory.Machine) :=
  current.cpu.pc = pc count ∧ current.cpu.regs 2 = top ∧ current.cpu.regs 24 = Wipe.base ∧
    Same original current.data ∧ Words top original current.data count

theorem sweep {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {mid : RV32Memory.Machine} (start : mid.cpu.pc = pc 0)
    (top : mid.cpu.regs 2 = sp regs) (base : mid.cpu.regs 24 = Wipe.base) (count : Nat) (fits : count ≤ 10) :
    RV32Memory.run fetch allowed (43 * count) mid = some (result (sp regs) mid count) ∧
    Invariant (sp regs) mid.data count (result (sp regs) mid count) := by
  induction count with
  | zero => exact ⟨rfl, start, top, base, fun _ _ => rfl, fun _ small => (Nat.not_lt_zero _ small).elim⟩
  | succ count ih =>
    let index : Fin 10 := ⟨count, fits⟩
    let prior := result (sp regs) mid count
    obtain ⟨ran, here, current, pointer, same, words⟩ := ih (Nat.le_of_succ_le fits)
    have access : RV32Memory.wordAllowed allowed (prior.cpu.regs 2 + slot index) = true := by
      rw [show prior.cpu.regs 2 = sp regs from current, (slots index).2.1]
      exact stack.words ⟨90 - index.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide)⟩
    have step := RoundsWord.run (code index) runtime allowed prior.cpu.regs prior.data pointer access
      (fun pos => permits _ (addresses index pos).1 (addresses index pos).2)
    have doneStep : RV32Memory.run fetch allowed 43 prior = some (next (sp regs) prior index) := by
      rw [(slots index).2.2, show prior.cpu.regs 2 = sp regs from current,
        show pc index.val = prior.cpu.pc from here.symm] at step
      unfold next spill
      rw [show pc index.val = prior.cpu.pc from here.symm]
      exact step
    have keep := extend stack index same words
    rw [Nat.mul_succ, RV32Memory.run_append ran, result, dite_eq_left (show count < 10 from fits)]
    exact ⟨doneStep, rfl, current, pointer, keep⟩

def lane (index : Fin 5) : UInt32 := UInt32.ofNat (4 + 5 * index.val)

theorem active : ∀ index : Fin 5, lane index < 25 := by decide

def lower (index : Fin 5) : Fin 10 := ⟨2 * index.val, by omega⟩
def upper (index : Fin 5) : Fin 10 := ⟨2 * index.val + 1, by omega⟩

def pair (top : UInt32) (data : RV32Memory.Bytes) (index : Fin 5) : UInt64 :=
  let low := RV32Word.load data (top + slot (lower index))
  let high := RV32Word.load data (top + slot (upper index))
  low.toUInt64 ||| (high.toUInt64 <<< 32)

theorem values {top : UInt32} {original current : RV32Memory.Bytes} {buf : Buf}
    (rep : Frame.Represents original buf) (words : Words top original current 10) :
    ∀ index : Fin 5, pair top current index = ld buf (lane index) (UInt32.lt_trans (active index) (by decide)) := by
  have fields : ∀ index : Fin 5, offset (lower index) = 8 * lane index ∧
      offset (upper index) = 8 * lane index + 4 := by decide +kernel
  intro index
  unfold pair
  rw [words _ (lower index).isLt, words _ (upper index).isLt, (fields index).1, (fields index).2]
  exact RoundsColumnValue.load rep _ (active index)

private theorem frameWords (top : UInt32) (input : RoundState.Input) (initial : RV32Memory.Machine)
    (frame : RoundState.Words top input initial.data) (count : Nat) :
    RoundState.Words top input (result top initial count).data := by
  induction count with
  | zero => exact frame
  | succ count ih =>
    unfold result
    split
    · rename_i fits
      let i : Fin 10 := ⟨count, fits⟩
      have bounds : ∀ j : Fin 10, 28 ≤ (slot j).toNat ∧ (slot j).toNat ≤ 368 := by decide
      exact RoundState.store ih (slot i) _ (bounds i).1 (bounds i).2
    · exact ih

def Ready (regs : Frame.Regs) (input : RoundState.Input) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062976 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    (∀ index : Fin 5, pair (sp regs) final.data index =
      ld input.buf (lane index) (UInt32.lt_trans (active index) (by decide))) ∧
    Frame.Represents final.data input.buf ∧
    RoundState.Words (sp regs) input final.data ∧
    ∃ prior, RoundsLane.Ready regs input prior ∧ final = result (sp regs) prior 10

theorem advance {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : RoundState.Input} {mid : RV32Memory.Machine}
    (ready : RoundsLane.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 430 mid = some final ∧ Ready regs input final := by
  have witness := ready
  obtain ⟨start, top, base, _, rep, frame, _⟩ := ready
  obtain ⟨ran, stop, current, pointer, same, words⟩ :=
    sweep code runtime permits stack (mid := mid) start top base 10 (by decide)
  have intact : Frame.Represents (result (sp regs) mid 10).data input.buf := by
    intro pos fits
    rw [same _ (Frame.arena_bound pos fits), rep pos fits]
  refine ⟨_, ran, stop, current, pointer, values rep words, intact, ?_, mid, witness, rfl⟩
  exact frameWords _ _ _ frame 10

end LeanKey.Machine.RoundsColumn

#print axioms LeanKey.Machine.RoundsColumn.sweep
#print axioms LeanKey.Machine.RoundsColumn.values
#print axioms LeanKey.Machine.RoundsColumn.advance
