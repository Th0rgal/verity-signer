import verification.RV32LaneXor
import verification.RV32PackValue

set_option autoImplicit false

namespace LeanKey.Machine.XorValue

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast LaneDispatch LaneXor

theorem computed (regs : Frame.Regs) (word : UInt32 → UInt32)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (v0 : word 60 = b0.toUInt32) (v1 : word 56 = b1.toUInt32)
    (v2 : word 44 = b2.toUInt32) (v3 : word 40 = b3.toUInt32) (v4 : word 36 = b4.toUInt32)
    (v5 : word 32 = b5.toUInt32) (v6 : word 28 = b6.toUInt32) (v7 : word 24 = b7.toUInt32) :
    let out := block.foldl (update word) regs
    pair (out 8) (out 22) = LanePack.pack (word 60) (word 56) (word 44) (word 40)
      (word 36) (word 32) (word 28) (word 24) ^^^ PackValue.joined regs := by
  rw [v0, v1, v2, v3, v4, v5, v6, v7, ← PackWords.join]
  dsimp only [PackValue.joined]
  rw [UInt64.xor_comm, ← pair, ← pair, ← pair_xor]
  simp [block, update, value, Op.eval, v0, v1, v2, v3, v4, v5, v6, v7,
    UInt32.or_assoc, UInt32.or_comm]

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : Permits allowed (sp regs) block := by
  have prior := stack.prior.prior.prior.prior.prior
  have slots := prior.safe
  simp only [LaneSweep.parts, List.forall_mem_cons] at slots
  obtain ⟨one, two, three, four, five, six, seven, _⟩ := slots
  simp only [block, Permits, true_and, and_true]
  have slot {part : LaneSweep.Part} (safe : LaneSweep.Safe allowed (sp regs) part) :
      RV32Memory.wordAllowed allowed (sp regs + part.value) = true := safe.2.2.2.2.2.2.2.2.2.2.1
  have s1 := slot one
  have s2 := slot two
  have s3 := slot three
  have s4 := slot four
  have s5 := slot five
  have s6 := slot six
  have s7 := slot seven
  exact ⟨s1, prior.first.inner.2.2.2.2.1, s2, s3, s5, s4, s6, s7⟩

theorem stack_pointer {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {mid : RV32Memory.Machine} (packed : PackValue.Packed profile regs outputRegion input mid) :
    mid.cpu.regs 2 = sp regs := by
  obtain ⟨_, _, _, _, prev, ready, _, result⟩ := packed
  obtain ⟨_, _, earlier, read, _, head⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, top, _⟩ := read
  rw [result]
  simpa [PackBlock.result, PackBlock.block, PackBlock.lower, PackBlock.upper, PackBlock.last, update]
    using (show prev.cpu.regs 2 = sp regs by rw [head]; exact top)

def Computed (profile : ShortAbsorb.Profile) (regs : Frame.Regs) (outputRegion : LeanKey.Fast.Region) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x600646ba ∧ Frame.Represents final.data (state input) ∧
  pair (final.cpu.regs 8) (final.cpu.regs 22) = ld (state input) 0 (by decide) ^^^
    lw (state input) profile.src profile.tag true 0 0 ∧
  ∃ mid, PackValue.Packed profile regs outputRegion input mid ∧ final.data = mid.data ∧
    final.cpu.regs = LaneXor.result mid.cpu.regs mid.data

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : LaneXor.Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs) {outputRegion : LeanKey.Fast.Region}
    {input : Buf} {mid : RV32Memory.Machine} (packed : PackValue.Packed profile regs outputRegion input mid) :
    ∃ final, RV32Memory.run fetch allowed 25 mid = some final ∧ Computed profile regs outputRegion input final := by
  have top := stack_pointer packed
  have witness := packed
  obtain ⟨pc, joined, arena, values, _⟩ := packed
  have step := LaneXor.run code mid.cpu.regs mid.data (by rw [top]; exact access stack)
  rw [← pc] at step
  refine ⟨_, step, rfl, arena, ?_, mid, witness, rfl, rfl⟩
  have stateWord := LanePack.roundtrip (by decide) values
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := values
  change pair (LaneXor.result mid.cpu.regs mid.data 8) (LaneXor.result mid.cpu.regs mid.data 22) = _
  unfold LaneXor.result
  rw [top, ← joined, ← stateWord]
  exact computed mid.cpu.regs (fun off => RV32Word.load mid.data (sp regs + off))
    _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4 v5 v6 v7

end LeanKey.Machine.XorValue

#print axioms LeanKey.Machine.XorValue.computed
#print axioms LeanKey.Machine.XorValue.access
#print axioms LeanKey.Machine.XorValue.stack_pointer
#print axioms LeanKey.Machine.XorValue.advance
