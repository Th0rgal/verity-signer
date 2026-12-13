import verification.RV32ShortAbsorb
import verification.RV32LoopGate
import verification.RV32LoopSetup
import verification.RV32LoopSlots
import verification.RV32LoopRegs
import verification.RV32LaneResume

set_option autoImplicit false

namespace LeanKey.Machine.LoopEntry

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

def Ready (profile : ShortAbsorb.Profile) (top count : UInt32) (current : Buf) (machine : RV32Memory.Machine) : Prop :=
  let regs := machine.cpu.regs
  let slot := fun off => RV32Word.load machine.data (top + off)
  let prior := 8 * (count - 1)
  machine.cpu.pc = 0x60064942 ∧ Frame.Represents machine.data current ∧
  regs 2 = top ∧ regs 9 = Wipe.base + (prior + 15) ∧ regs 11 = count - 17 ∧
  regs 18 = Wipe.base + (700 + prior) ∧ regs 20 = 120 - prior ∧ regs 21 = 700 + prior ∧
  regs 22 = profile.src.len ∧ regs 25 = prior ∧ regs 27 = prior - profile.src.len ∧
  slot 44 = Wipe.base ∧ slot 48 = profile.tag.toUInt32 ∧ slot 52 = 1 ∧ slot 76 = 0 ∧ slot 120 = profile.src.len

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : LoopSetup.Access allowed (sp regs) := by
  have slots := XorValue.access stack
  simp only [LaneXor.block, RV32Block.Permits, true_and, and_true] at slots
  exact ⟨stack.eighth.2.2, slots.2.2.1⟩

def first (profile : ShortAbsorb.Profile) (input : Buf) := st (state input) 0
  (ld (state input) 0 (by decide) ^^^ lw (state input) profile.src profile.tag true 0 0) (by decide)

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (gate : LoopGate.Code fetch) (setup : LoopSetup.Code fetch)
    {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {outputRegion : LeanKey.Fast.Region} {input : Buf} {mid : RV32Memory.Machine}
    (stored : WriteLane.Stored profile regs outputRegion input mid) :
    ∃ final, RV32Memory.run fetch allowed 14 mid = some final ∧
      Ready profile (sp regs) 1 (first profile input) final ∧
      final.data = LoopSetup.saved (LoopGate.registers mid.cpu.regs mid.data) mid.data ∧
      final.cpu.regs = LoopSetup.registers (LoopGate.registers mid.cpu.regs mid.data) mid.data := by
  have frame := stack.prior.prior.prior.prior.prior.first.inner
  have apart : LaneSweep.Apart (sp regs) := frame.2.2.2.2.2
  obtain ⟨top, base, src⟩ := LoopRegs.live stored
  obtain ⟨index, size, tag, flag, start⟩ := LoopSlots.live stored apart
  have test := LoopGate.run gate allowed mid.cpu.regs mid.data (by rw [top]; exact frame.2.2.1)
  rw [top, index, ite_eq_left (by decide), ← stored.1] at test
  let entering := LoopGate.registers mid.cpu.regs mid.data
  have next := LoopSetup.run setup allowed entering mid.data (by
    rw [show entering 2 = sp regs from top]; exact access stack)
  have same : Frame.Represents (LoopSetup.saved entering mid.data) (first profile input) := by
    intro pos fits
    rw [LoopSetup.saved, show entering 2 = sp regs from top,
      LaneSweep.unchanged apart (by decide) (Frame.arena_bound pos fits)]
    exact stored.2.1 pos fits
  refine ⟨_, (RV32Memory.run_append test 10).trans next, ?_, rfl, rfl⟩
  · refine ⟨rfl, same, ?_⟩
    simp (disch := decide +kernel) [LoopSetup.registers, entering, LoopGate.registers, top,
      base, src, index, size, LoopSetup.saved, XorFrame.load_other, RV32Word.load_store,
      tag, flag, start, Wipe.base, profile.offset]

end LeanKey.Machine.LoopEntry

#print axioms LeanKey.Machine.LoopEntry.access
#print axioms LeanKey.Machine.LoopEntry.advance
