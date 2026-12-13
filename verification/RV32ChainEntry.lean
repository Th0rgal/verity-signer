import verification.RV32WotsWindow
import verification.RV32ChainFrame
import verification.RV32ChainSetup

set_option autoImplicit false

namespace LeanKey.Machine.ChainEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def saves (addr : UInt32) := decide (0x611ffed0 ≤ addr ∧ addr < 0x611fff00)

def Live (caller live : Frame.Regs) (index : UInt32) :=
  live 2 = 0x611ffed0 ∧ live 8 = Wipe.base ∧ live 9 = index ∧ live 18 = 15 ∧
  live 19 = 740 ∧ live 20 = Wipe.base ∧ live 21 = 700 ∧ live 22 = Wipe.base + 736 ∧
  live 23 = Wipe.base + 700 ∧ live 24 = 65499 ∧ live 25 = 65498 ∧ live 26 = 65497 ∧ live 27 = caller 27

def remaining (buf : Buf) (index : UInt32) :=
  let value := chainF wotsRegion (by decide) buf index 15
  LeavesEntry.afterChains (wotsChains (copy value 740 3240 18) false 1)

def Ready (regs : Frame.Regs) (input : Buf) (index : UInt32) (final : Machine) :=
  final.cpu.pc = 0x600659c6 ∧ Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  remaining (LaneResume.snapshot final.data) index = keygenF input ∧
  ∃ caller, WotsWindow.Ready regs input caller ∧ Live caller.cpu.regs final.cpu.regs index ∧
    ChainFrame.Intact 0x611ffed0 caller.cpu.regs final.data ∧
    ∀ addr, 0x611fff00 ≤ addr → final.data addr = caller.data addr

theorem enter {fetch : Fetch} (frame : ChainFrame.Code fetch) (setup : ChainSetup.Code fetch)
    {regs : Frame.Regs} {mid : Machine} {input : Buf} (ready : WotsWindow.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 30 mid = some final ∧ Ready regs input 0 final := by
  have witness := ready
  obtain ⟨pc, _, top, src, _, ptr, start, stop, _, _, _, _, rep, source, _⟩ := ready
  have stack : ChainFrame.sp mid.cpu.regs = 0x611ffed0 := by rw [ChainFrame.sp, top]; rfl
  have push := ChainFrame.run frame saves mid.cpu.regs mid.data
    (by rw [stack]; unfold ChainFrame.Access; decide +kernel)
  rw [← pc] at push
  have active : mid.cpu.regs 13 < mid.cpu.regs 14 := by rw [start, stop]; decide
  have init := ChainSetup.run setup saves (ChainFrame.pushed mid.cpu.regs)
    (ChainFrame.saved mid.cpu.regs mid.data) src active
  have narrow := (RV32Memory.run_append push 17).trans init
  have same := run_frame narrow
  have wide := run_widen (b := Frame.sampleRam) (by
    intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨UInt32.le_trans (by decide) lo, UInt32.lt_trans hi (by decide)⟩) narrow
  have saved : Frame.Represents (ChainFrame.saved mid.cpu.regs mid.data) (LaneResume.snapshot mid.data) := by
    intro pos fits
    exact (same _ (decide_eq_false (fun h => UInt32.not_lt.mpr h.1
      (UInt32.lt_trans (Frame.arena_bound pos fits) (by decide))))).trans (rep pos fits)
  refine ⟨_, wide, rfl, ?_, ?_, mid, witness, ⟨stack, ptr, start, stop, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [LaneResume.recover saved]; exact saved
  · rw [LaneResume.recover saved]; exact source
  · rw [← stack]; exact ChainFrame.saved_intact _ _
  · intro addr high; exact same addr (decide_eq_false (fun h => UInt32.not_lt.mpr high h.2))

end LeanKey.Machine.ChainEntry

#print axioms LeanKey.Machine.ChainEntry.enter
