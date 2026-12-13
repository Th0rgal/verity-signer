import verification.RV32LoopRegion
import verification.RV32LoopZero

set_option autoImplicit false

namespace LeanKey.Machine.LoopOutside

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : LoopZero.Access allowed (sp regs) := by
  obtain ⟨_, _, _, _, _, p72, p68, p64⟩ := WriteStep.access stack
  have slots := XorValue.access stack
  simp only [LaneXor.block, RV32Block.Permits, true_and, and_true] at slots
  exact ⟨p72, p68, p64, slots.2.1, slots.1, stack.eighth.2.2, stack.eighth.2.1, stack.prior.access.2.1⟩

theorem outside {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile top lane input mid) (active : lane < 17) (late : profile.src.len ≤ 8 * lane) :
    LoopZero.OutOfRange mid.cpu.regs mid.data := by
  obtain ⟨_, live, size⟩ := LoopRead.live ready
  have beyond (offset : UInt32) (small : offset < 8) :
      ¬ 8 * (lane - 1) + (8 + offset) < profile.src.len := by
    rw [LoopRegion.index]; exact LoopRegion.beyond profile active late small
  simp (disch := decide +kernel) only [LoopZero.OutOfRange, LoopZero.saved, live.x2,
    XorFrame.load_other, size, live.x10, live.x22, live.x23]
  exact ⟨beyond 0 (by decide), beyond 1 (by decide), beyond 2 (by decide), beyond 3 (by decide),
    beyond 4 (by decide), beyond 5 (by decide), beyond 6 (by decide), beyond 7 (by decide)⟩

def RawFor (region : Region) (top lane : UInt32) (input : Buf) (final : RV32Memory.Machine) :=
  let slot := fun off => RV32Word.load final.data (top + off)
  let raw := fun offset => (rdz input region (8 * lane + offset)).toUInt32
  final.cpu.pc = 0x6006479c ∧ Frame.Represents final.data input ∧ final.cpu.regs 2 = top ∧
    slot 56 = raw 0 ∧ slot 72 = raw 1 ∧ slot 68 = raw 2 ∧ slot 64 = raw 3 ∧ slot 60 = raw 4 ∧
    final.cpu.regs 16 = raw 5 ∧ final.cpu.regs 26 = raw 6 ∧ final.cpu.regs 10 = raw 7

abbrev Raw := RawFor KeygenSponge.src

theorem run {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : LoopZero.Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs) {lane : UInt32} {input : Buf}
    {mid : RV32Memory.Machine} (ready : LoopRead.Ready profile (sp regs) lane input mid)
    (active : lane < 17) (late : profile.src.len ≤ 8 * lane) :
    let final : RV32Memory.Machine := ⟨⟨0x6006479c, LoopZero.registers mid.cpu.regs mid.data⟩,
      LoopZero.saved mid.cpu.regs mid.data⟩
    RV32Memory.run fetch allowed 32 mid = some final ∧ RawFor profile.src (sp regs) lane input final := by
  obtain ⟨pc, live, _⟩ := LoopRead.live ready
  have ran := LoopZero.run code allowed mid.cpu.regs mid.data (by rw [live.x2]; exact access stack)
    (outside ready active late)
  rw [← pc] at ran
  obtain ⟨_, _, _, rep⟩ := ready
  have apart : LaneSweep.Apart (sp regs) := stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2
  refine ⟨ran, rfl, ?_, live.x2, ?_⟩
  · intro pos fits
    simp (disch := decide) only [LoopZero.saved, live.x2,
      LaneSweep.unchanged apart _ (Frame.arena_bound pos fits), rep pos fits]
  · simp (disch := decide +kernel) only [LoopZero.saved, live.x2, XorFrame.load_other,
      RV32Word.load_store, LoopRegion.zero input active late]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanKey.Machine.LoopOutside

#print axioms LeanKey.Machine.LoopOutside.access
#print axioms LeanKey.Machine.LoopOutside.outside
#print axioms LeanKey.Machine.LoopOutside.run
