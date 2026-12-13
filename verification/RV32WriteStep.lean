import verification.RV32LanePointers
import verification.RV32LaneWrite

set_option autoImplicit false

namespace LeanKey.Machine.WriteStep

open LeanNative LeanNative.RV32Leaf LaneDispatch LaneSweep LanePointers

theorem preserved {top addr : UInt32} (apart : Apart top) (below : addr < Wipe.limit)
    {data : RV32Memory.Bytes} (saved : Saved data top) (byte : UInt8) :
    Saved (RV32Memory.put data addr byte) top := by
  have word (slot : UInt32) (small : slot ≤ 172) :
      RV32Word.load (RV32Memory.put data addr byte) (top + slot) = RV32Word.load data (top + slot) := by
    have same := apart_byte apart small below
    apply RV32Word.load_congr
    · have diff : top + slot ≠ addr := Ne.symm (by simpa using same 0 (by decide))
      simp [RV32Memory.put, diff]
    all_goals exact ite_eq_right (Ne.symm (same _ (by decide)))
  simpa (disch := decide) only [Saved, word] using saved

def after (regs : Frame.Regs) (pc offset : UInt32) : Frame.Regs := fun reg =>
  if reg = 10 then Wipe.base + offset else Wipe.called regs (pc + 12) reg

theorem one {fetch : Fetch} {pc slot : UInt32} {src : Reg} (code : LaneWrite.Code fetch pc slot src)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {top : UInt32} (apart : Apart top)
    {data : RV32Memory.Bytes} (saved : Saved data top) (regs : Frame.Regs) (stack : regs 2 = top)
    (access : RV32Memory.wordAllowed allowed (top + slot) = true)
    {offset : UInt32} (addr : RV32Word.load data (top + slot) = Wipe.base + offset)
    (range : Wipe.base ≤ Wipe.base + offset ∧ Wipe.base + offset < Wipe.limit)
    (source : src ≠ 0 ∧ src ≠ 1 ∧ src ≠ 10 ∧ src ≠ 11) :
    let output := RV32Memory.put data (Wipe.base + offset) (regs src).toUInt8
    RV32Memory.run fetch allowed 10 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 18, after regs pc offset⟩, output⟩ ∧ Saved output top := by
  have run := LaneWrite.run code runtime regs data allowed source (by rw [stack]; exact access)
    (by rw [stack, addr]; exact permits _ range.1 range.2)
  have result : LaneWrite.registers regs data pc slot = after regs pc offset := by
    funext reg; simp only [LaneWrite.registers, after, stack, addr]
  rw [result, stack, addr] at run
  exact ⟨run, preserved apart range.2 saved _⟩

def Access (allowed : RV32Memory.Writable) (top : UInt32) : Prop :=
  let slot := fun pos => RV32Memory.wordAllowed allowed (top + pos) = true
  slot 96 ∧ slot 92 ∧ slot 88 ∧ slot 84 ∧ slot 80 ∧ slot 72 ∧ slot 68 ∧ slot 64

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : Access allowed (sp regs) := by
  have prior := stack.prior.prior.prior.prior.prior
  have slots := prior.safe
  simp only [parts, List.forall_mem_cons] at slots
  obtain ⟨one, two, three, four, five, six, seven, _⟩ := slots
  have slot {part : Part} (safe : Safe allowed (sp regs) part) :
      RV32Memory.wordAllowed allowed (sp regs + part.pointer) = true := safe.2.2.2.2.2.2.2.2.2.1.1
  have s1 := slot one
  have s2 := slot two
  have s3 := slot three
  have s4 := slot four
  have s5 := slot five
  have s6 := slot six
  have s7 := slot seven
  exact ⟨prior.first.inner.2.2.2.1, s1, s2, s3, s4, s5, s6, s7⟩

end LeanKey.Machine.WriteStep

#print axioms LeanKey.Machine.WriteStep.preserved
#print axioms LeanKey.Machine.WriteStep.one
#print axioms LeanKey.Machine.WriteStep.access
