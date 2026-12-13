import verification.RV32SixthRead
import verification.RV32Padding
import verification.RV32SeventhGate
import verification.RV32SeventhLoad
import verification.RV32EighthGate
import verification.RV32EighthLoad

set_option autoImplicit false

namespace LeanKey.Machine.EightBytes

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast LaneDispatch

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  prior : SixthRead.Stack allowed regs
  seventh : SeventhGate.Access allowed (sp regs)
  eighth : EighthGate.Access allowed (sp regs)

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  refine ⟨SixthRead.stack_witness regs top, ?_, ?_⟩ <;>
    simp [sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp, Address.caller,
      KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top,
      SeventhGate.Access, EighthGate.Access] <;> decide +kernel

def result (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  let output := SeventhGate.saved regs data
  let mid := SeventhLoad.registers (SeventhGate.registers regs data) output
  EighthLoad.registers (EighthGate.registers mid output) output

def Read (profile : ShortAbsorb.Profile) (regs : Frame.Regs) (outputRegion : LeanKey.Fast.Region) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  let byte := fun pos => (inB (state input) profile.src profile.tag true 0 pos).toUInt32
  let slot := fun pos => RV32Word.load final.data (sp regs + pos)
  final.cpu.pc = 0x60064494 ∧ Frame.Represents final.data (state input) ∧
  LanePack.Values final.data (sp regs) (state input) 0 ∧
  final.cpu.regs 21 = byte 0 ∧ slot 8 = byte 1 ∧ slot 12 = byte 2 ∧
  final.cpu.regs 8 = byte 3 ∧ slot 4 = byte 4 ∧ final.cpu.regs 9 = byte 5 ∧
  final.cpu.regs 16 = byte 6 ∧ final.cpu.regs 10 = byte 7 ∧ final.cpu.regs 2 = sp regs ∧
  ∃ mid, SixthRead.Read profile regs outputRegion input mid ∧ final.cpu.regs = result mid.cpu.regs mid.data ∧
    final.data = SeventhGate.saved mid.cpu.regs mid.data

theorem operands {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (read : Read profile regs outputRegion input final) :
    let word := fun pos => RV32Word.load final.data (final.cpu.regs 2 + pos)
    let reg := final.cpu.regs
    LanePack.pack (word 60) (word 56) (word 44) (word 40) (word 36) (word 32) (word 28) (word 24) =
      ld (state input) 0 (by decide) ∧
    LanePack.pack (reg 21) (word 8) (word 12) (reg 8) (word 4) (reg 9) (reg 16) (reg 10) =
      lw (state input) profile.src profile.tag true 0 0 := by
  obtain ⟨_, _, values, b0, b1, b2, b3, b4, b5, b6, b7, top, _⟩ := read
  dsimp only at b1 b2 b4 ⊢
  rw [top, b0, b1, b2, b3, b4, b5, b6, b7]
  exact ⟨LanePack.roundtrip (i := 0) (by decide) values,
    Padding.first (state input) profile.src profile.tag⟩

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {mid : RV32Memory.Machine} (read : SixthRead.Read profile regs outputRegion input mid)
    (gate7 : SeventhGate.Code fetch) (load7 : SeventhLoad.Code fetch)
    (gate8 : EighthGate.Code fetch) (load8 : EighthLoad.Code fetch) :
    ∃ final, RV32Memory.run fetch allowed 58 mid = some final ∧ Read profile regs outputRegion input final := by
  have witness := read
  obtain ⟨pc, arena, values, b0, b1, b2, b3, b4, b5, top, base, src, saved, _⟩ := read
  let output := SeventhGate.saved mid.cpu.regs mid.data
  have apart : LaneSweep.Apart (sp regs) := stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2
  have same : Frame.Represents output (state input) := by
    intro addr fits
    unfold output
    rw [SeventhGate.saved, top,
      LaneSweep.unchanged apart (by decide) (Frame.arena_bound addr fits), arena addr fits]
  have slots : InputOffsets.Saved profile output (sp regs) := by
    simpa (disch := decide +kernel) only [InputOffsets.Saved, InputOffsets.Positions,
      output, SeventhGate.saved, top, XorFrame.load_other] using saved
  have source : RV32Word.load output (sp regs + 20) = profile.src.off := by
    simpa (disch := decide +kernel) only [output, SeventhGate.saved, top, XorFrame.load_other] using src
  have start := SeventhGate.run gate7 allowed mid.cpu.regs mid.data (by rw [top]; exact stack.seventh)
  let first := SeventhGate.registers mid.cpu.regs mid.data
  have index : first 24 = 6 := by
    change RV32Word.load mid.data (mid.cpu.regs 2 + 104) + mid.cpu.regs 25 = 6
    rw [top, saved.1.2.1, base]; rfl
  have inside : first 24 < RV32Word.load mid.data (mid.cpu.regs 2 + 120) := by
    rw [index, top, saved.2.2]; exact UInt32.lt_of_lt_of_le (by decide) profile.fullHead
  change RV32Word.load mid.data (mid.cpu.regs 2 + 104) + mid.cpu.regs 25 < _ at inside
  rw [ite_eq_left inside, ← pc] at start
  have slot : RV32Memory.wordAllowed allowed (sp regs + 20) = true := stack.prior.access.2.2
  have add7 : RV32Word.load output (first 2 + 20) + first 24 = 6 + profile.src.off := by
    rw [index, show first 2 = sp regs from top, source, UInt32.add_comm]
  obtain ⟨_, bound7, can7, val7⟩ := RegionValue.read permits same profile.src rfl
    (index := 6) (UInt32.lt_of_lt_of_le (by decide) profile.fullHead)
  have step7 := SeventhLoad.run load7 runtime first output allowed
    (by rw [show first 2 = sp regs from top]; exact slot) (by rw [add7]; exact bound7)
    (by rw [add7]; exact can7)
  let second := SeventhLoad.registers first output
  have gate := EighthGate.run gate8 allowed second output
    (by rw [show second 2 = sp regs from top]; exact stack.eighth)
  let last := EighthGate.registers second output
  have pos : last 20 = 7 := by
    change RV32Word.load output (second 2 + 116) + RV32Word.load output (second 2 + 112) = 7
    rw [show second 2 = sp regs from top, slots.2.1, slots.1.2.2]; rfl
  have valid : last 20 < RV32Word.load output (second 2 + 120) := by
    rw [pos, show second 2 = sp regs from top, slots.2.2]; exact UInt32.lt_of_lt_of_le (by decide) profile.fullHead
  change RV32Word.load output (second 2 + 116) + RV32Word.load output (second 2 + 112) < _ at valid
  rw [ite_eq_left valid] at gate
  have add8 : RV32Word.load output (last 2 + 20) + last 20 = 7 + profile.src.off := by
    rw [pos, show last 2 = sp regs from top, source, UInt32.add_comm]
  obtain ⟨_, bound8, can8, val8⟩ := RegionValue.read permits same profile.src rfl
    (index := 7) (UInt32.lt_of_lt_of_le (by decide) profile.fullHead)
  have step8 := EighthLoad.run load8 runtime last output allowed
    (by rw [show last 2 = sp regs from top]; exact slot) (by rw [add8]; exact bound8)
    (by rw [add8]; exact can8)
  have after7 := (RV32Memory.run_append start 21).trans step7
  have afterGate := (RV32Memory.run_append after7 5).trans gate
  refine ⟨_, (RV32Memory.run_append afterGate 27).trans step8, rfl, same, ?_, b0, ?_, ?_, b3,
    ?_, b5, ?_, ?_, top, mid, witness, rfl, rfl⟩
  · simpa (disch := decide +kernel) only [LanePack.Values, output, SeventhGate.saved, top,
      XorFrame.load_other] using values
  · simpa (disch := decide +kernel) only [output, SeventhGate.saved, top, XorFrame.load_other] using b1
  · simpa (disch := decide +kernel) only [output, SeventhGate.saved, top, XorFrame.load_other] using b2
  · simp only [output, SeventhGate.saved, top, RV32Word.load_store, b4]
  · change (output (Wipe.base + (RV32Word.load output (first 2 + 20) + first 24))).toUInt32 = _
    rw [add7, val7]; simp [inB, show (6 : UInt32) ≠ profile.src.len from UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) profile.fullHead)]
  · change (output (Wipe.base + (RV32Word.load output (last 2 + 20) + last 20))).toUInt32 = _
    rw [add8, val8]; simp [inB, show (7 : UInt32) ≠ profile.src.len from UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) profile.fullHead)]

theorem dispatch {profile : ShortAbsorb.Profile} {fetch : Fetch} (first : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (stack : Stack allowed regs) (outputRegion : LeanKey.Fast.Region)
    (input : Buf) {origin : RV32Memory.Machine}
    (entry : FirstLane.Entry profile regs outputRegion input origin)
    (gate : InputGate.Code fetch) (second : SecondRead.Code fetch) (third : ThirdRead.Code fetch)
    (more : MoreReads.Code fetch) (code : SixthRead.Code fetch)
    (gate7 : SeventhGate.Code fetch) (load7 : SeventhLoad.Code fetch)
    (gate8 : EighthGate.Code fetch) (load8 : EighthLoad.Code fetch) :
    ∃ steps final, RV32Memory.run fetch allowed steps origin = some final ∧
      Read profile regs outputRegion input final := by
  obtain ⟨steps, mid, ran, read⟩ := SixthRead.dispatch first layout allowed permits regs stack.prior
    outputRegion input entry gate second third more code
  obtain ⟨final, next, done⟩ := advance first.block.clear.runtime permits stack read gate7 load7 gate8 load8
  exact ⟨_, final, (RV32Memory.run_append ran 58).trans next, done⟩

end LeanKey.Machine.EightBytes

#print axioms LeanKey.Machine.EightBytes.stack_witness
#print axioms LeanKey.Machine.EightBytes.operands
#print axioms LeanKey.Machine.EightBytes.advance
#print axioms LeanKey.Machine.EightBytes.dispatch
