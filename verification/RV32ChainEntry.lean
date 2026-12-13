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

def remaining (buf : Buf) (index : UInt32) := chainF wotsRegion (by decide) buf index 15

def Args (caller : Machine) :=
  caller.cpu.pc = 0x60065976 ∧ caller.cpu.regs 2 = 0x611fff00 ∧ caller.cpu.regs 10 = 700 ∧
  caller.cpu.regs 11 = 58 ∧ caller.cpu.regs 12 = Wipe.base ∧ caller.cpu.regs 13 = 0 ∧
  caller.cpu.regs 14 = 15 ∧ Frame.Represents caller.data (LaneResume.snapshot caller.data)

theorem first {regs input origin caller} (ready : WotsWindow.Ready regs input origin caller) : Args caller := by
  obtain ⟨pc, _, top, src, len, ptr, start, stop, _, _, _, _, rep, _⟩ := ready
  exact ⟨pc, top, src, len, ptr, start, stop, rep⟩

def Ready (caller : Machine) (index : UInt32) (final : Machine) :=
  final.cpu.pc = 0x600659c6 ∧ Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  remaining (LaneResume.snapshot final.data) index = remaining (LaneResume.snapshot caller.data) 0 ∧
  Args caller ∧ Live caller.cpu.regs final.cpu.regs index ∧
    ChainFrame.Intact 0x611ffed0 caller.cpu.regs final.data ∧
    ∀ addr, 0x611fff00 ≤ addr → final.data addr = caller.data addr

theorem enter {fetch : Fetch} (frame : ChainFrame.Code fetch) (setup : ChainSetup.Code fetch)
    {mid : Machine} (ready : Args mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 30 mid = some final ∧ Ready mid 0 final := by
  have witness := ready
  obtain ⟨pc, top, src, _, ptr, start, stop, rep⟩ := ready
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
  refine ⟨_, wide, rfl, ?_, ?_, witness, ⟨stack, ptr, start, stop, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [LaneResume.recover saved]; exact saved
  · rw [LaneResume.recover saved]
  · rw [← stack]; exact ChainFrame.saved_intact _ _
  · intro addr high; exact same addr (decide_eq_false (fun h => UInt32.not_lt.mpr high h.2))

end LeanKey.Machine.ChainEntry

#print axioms LeanKey.Machine.ChainEntry.first
#print axioms LeanKey.Machine.ChainEntry.enter
