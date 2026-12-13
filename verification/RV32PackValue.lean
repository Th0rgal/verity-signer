import verification.RV32PackBlock
import verification.RV32PackWords
import verification.RV32PadOffsets

set_option autoImplicit false

namespace LeanKey.Machine.PackValue

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast LaneDispatch PackBlock

def joined (regs : Frame.Regs) : UInt64 :=
  (regs 26).toUInt64 ||| (((regs 8) ||| (regs 10 <<< 24)).toUInt64 <<< 32)

theorem pack {profile : ShortAbsorb.Profile} (word : UInt32 → UInt32) (regs : Frame.Regs) (byte : UInt32 → UInt8)
    (len : regs 15 = profile.src.len) (off1 : word 16 = 1) (off2 : regs 26 = 2) (off3 : regs 18 = 3)
    (off4 : regs 23 = 4) (off5 : regs 19 = 5) (off6 : regs 24 = 6) (off7 : regs 20 = 7)
    (end7 : word 112 = 7) (b0 : regs 11 = (byte 0).toUInt32) (b1 : word 8 = (byte 1).toUInt32)
    (b2 : word 12 = (byte 2).toUInt32) (b3 : regs 8 = (byte 3).toUInt32)
    (b4 : word 4 = (byte 4).toUInt32) (b5 : regs 9 = (byte 5).toUInt32)
    (b6 : regs 16 = (byte 6).toUInt32) (b7 : regs 10 = (byte 7).toUInt32) :
    joined (block.foldl (update word) regs) = LanePack.pack (byte 0).toUInt32 (byte 1).toUInt32
      (byte 2).toUInt32 (byte 3).toUInt32 (byte 4).toUInt32 (byte 5).toUInt32
      (byte 6).toUInt32 (byte 7).toUInt32 := by
  rw [← PackWords.join]
  have sizes : regs 15 = 72 ∨ regs 15 = 58 ∨ regs 15 = 76 := by
    cases profile
    · exact .inl len
    · exact .inr (.inl len)
    · exact .inr (.inr len)
  rcases sizes with size | size | size <;> simp [joined, block, lower, upper, last, update, value, Op.eval,
    size, off1, off2, off3, off4,
    off5, off6, off7, end7, b0, b1, b2, b3, b4, b5, b6, b7, PadValue.low]

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : Permits allowed (sp regs) block := by
  simp only [block, lower, upper, last, List.cons_append, List.nil_append, Permits, true_and, and_true]
  exact ⟨stack.prior.prior.prior.access.1, stack.prior.prior.slot, stack.prior.prior.prior.access.2,
    stack.seventh.2.2, stack.eighth.2.1, stack.eighth.1, stack.prior.access.2.2⟩

def Packed (profile : ShortAbsorb.Profile) (regs : Frame.Regs) (outputRegion : LeanKey.Fast.Region) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x60064554 ∧ joined final.cpu.regs = lw (state input) profile.src profile.tag true 0 0 ∧
  Frame.Represents final.data (state input) ∧ LanePack.Values final.data (sp regs) (state input) 0 ∧
  ∃ mid, PadValue.Ready profile regs outputRegion input mid ∧ final.data = mid.data ∧
    final.cpu.regs = PackBlock.result mid.cpu.regs mid.data

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs) {outputRegion : LeanKey.Fast.Region}
    {input : Buf} {mid : RV32Memory.Machine} (ready : PadValue.Ready profile regs outputRegion input mid) :
    ∃ final, RV32Memory.run fetch allowed 61 mid = some final ∧ Packed profile regs outputRegion input final := by
  obtain ⟨off1, off2, off3, off4, off5, off6, off7, end7⟩ := PadOffsets.live ready
  have witness := ready
  obtain ⟨pc, b0, prev, read, mem, head⟩ := ready
  have size := (PaddingIndex.live read).2
  obtain ⟨_, arena, values, _, b1, b2, b3, b4, b5, b6, b7, top, _⟩ := read
  have current : mid.cpu.regs 2 = sp regs := by rw [head]; exact top
  have len : mid.cpu.regs 15 = profile.src.len := by
    rw [head]; change RV32Word.load prev.data (prev.cpu.regs 2 + 120) = profile.src.len
    rw [top, size]
  have step := PackBlock.run code mid.cpu.regs mid.data (by rw [current]; exact access stack)
  rw [← pc] at step
  refine ⟨_, step, rfl, ?_, mem.symm ▸ arena, mem.symm ▸ values, mid, witness, rfl, rfl⟩
  change joined (PackBlock.result mid.cpu.regs mid.data) = _
  unfold PackBlock.result
  rw [current, ← Padding.first]
  refine pack (fun off => RV32Word.load mid.data (sp regs + off)) mid.cpu.regs
    (inB (state input) profile.src profile.tag true 0) len off1 off2 off3 off4
    off5 off6 off7 end7 b0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mem]; exact b1
  · rw [mem]; exact b2
  · rw [head]; exact b3
  · rw [mem]; exact b4
  · rw [head]; exact b5
  · rw [head]; exact b6
  · rw [head]; exact b7

end LeanKey.Machine.PackValue

#print axioms LeanKey.Machine.PackValue.pack
#print axioms LeanKey.Machine.PackValue.access
#print axioms LeanKey.Machine.PackValue.advance
