import verification.RV32LoopReadRegs
import verification.RV32LoopReadSlots

set_option autoImplicit false

namespace LeanKey.Machine.LoopRead

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

def result (top lane : UInt32) (input : Buf) (mid : RV32Memory.Machine) : RV32Memory.Machine :=
  let regs := LoopReadRegs.before lane input mid
  let data := LoopReadSlots.before top lane input mid
  ⟨⟨0x600649e8, LoopReadGate.registers regs data⟩, LoopReadSlots.after top lane input mid⟩

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : LoopReadGate.Access allowed (sp regs) :=
  ⟨stack.prior.prior.prior.prior.access.2.2.2, stack.eighth.1⟩

theorem run {profile : ShortAbsorb.Profile} {fetch : Fetch} (header : LoopReadStart.Code fetch) (loads : LoopByte.Layout fetch)
    (gate : LoopReadGate.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {lane : UInt32} (active : lane < 17) {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready profile (sp regs) lane input mid) :
    let final := result (sp regs) lane input mid
    RV32Memory.run fetch allowed 88 mid = some final ∧ Frame.Represents final.data input ∧
      LaneResume.snapshot final.data = LaneResume.snapshot mid.data := by
  have apart : LaneSweep.Apart (sp regs) := stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2
  obtain ⟨start, rep, top, _, addr⟩ := LoopWindow.start header runtime (LoopWindow.access stack) apart ready
  obtain ⟨sweep, stackEq, _, represented⟩ := LoopSweep.sweep loads runtime permits
    (LoopSweep.access stack) apart active ⟨top, addr, rep⟩
  let before := LoopReadRegs.before lane input mid
  let data := LoopReadSlots.before (sp regs) lane input mid
  change before 2 = sp regs at stackEq
  have flag : RV32Word.load data (sp regs + 52) = 1 := LoopReadSlots.flag ready
  have prior : before 25 = 8 * (lane - 1) := LoopReadRegs.prior ready
  have branch := LoopReadGate.run gate allowed before data (by rw [stackEq]; exact access stack)
  rw [stackEq, flag, ite_eq_right (by decide : (1 : UInt32) ≠ 0), LoopReadGate.saved, stackEq, prior] at branch
  have through := (RV32Memory.run_append start 69).trans sweep
  have same : Frame.Represents (result (sp regs) lane input mid).data input := by
    intro pos fits
    change RV32Word.store data (sp regs + 116) (8 * (lane - 1)) (Wipe.base + UInt32.ofNat pos) = _
    rw [LaneSweep.unchanged apart (by decide) (Frame.arena_bound pos fits)]
    exact represented pos fits
  exact ⟨(RV32Memory.run_append through 5).trans branch, same,
    (LaneResume.recover same).trans (LaneResume.recover ready.2.1).symm⟩

def Ready (profile : ShortAbsorb.Profile) (top lane : UInt32) (input : Buf) (final : RV32Memory.Machine) : Prop :=
  ∃ mid, LoopEntry.Ready profile top lane input mid ∧ final = result top lane input mid ∧
    Frame.Represents final.data input

theorem live {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {final : RV32Memory.Machine}
    (ready : Ready profile top lane input final) :
    final.cpu.pc = 0x600649e8 ∧ LoopReadRegs.Live profile top lane input final.cpu.regs ∧
      RV32Word.load final.data (top + 120) = profile.src.len := by
  obtain ⟨mid, entry, rfl, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, size, _⟩ := LoopReadSlots.slots entry
  exact ⟨rfl, LoopReadRegs.live entry _ (LoopReadSlots.flag entry), size⟩

end LeanKey.Machine.LoopRead

#print axioms LeanKey.Machine.LoopRead.access
#print axioms LeanKey.Machine.LoopRead.run
#print axioms LeanKey.Machine.LoopRead.live
