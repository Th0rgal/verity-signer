import verification.RV32LeavesEntry
import verification.RV32SpongeReturn
import verification.RV32WotsFrame
import verification.RV32WotsMode

set_option autoImplicit false

namespace LeanKey.Machine.WotsEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Linked (regs : Frame.Regs) (input : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x600660ce
  link : mid.cpu.regs 1 = 0x6006a2e2
  base : mid.cpu.regs 10 = Wipe.base
  mode : mid.cpu.regs 11 = 0
  index : mid.cpu.regs 12 = 0
  stack : mid.cpu.regs 2 = LeavesEntry.sp regs
  rep : Frame.Represents mid.data input

structure Returned (regs : Frame.Regs) (input : Buf) (origin final : Machine) : Prop where
  pc : final.cpu.pc = 0x6006a2e2
  base : final.cpu.regs 10 = Wipe.base
  rep : Frame.Represents final.data (LaneResume.snapshot final.data)
  value : LaneResume.snapshot final.data = wotsChains input false 0
  linked : Linked regs input origin
  stack : final.cpu.regs 2 = origin.cpu.regs 2
  restored : SpongeReturn.Restored final.cpu.regs origin.cpu.regs
  high : ∀ addr, 0x611fff80 ≤ addr → final.data addr = origin.data addr

def saves (addr : UInt32) := decide (0x611fff00 ≤ addr ∧ addr < 0x611fff80)

def Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (final : Machine) :=
  final.cpu.pc = 0x6006614a ∧ final.cpu.regs 2 = 0x611fff00 ∧ final.cpu.regs 18 = Wipe.base ∧
  final.cpu.regs 20 = 0 ∧ RV32Word.load final.data (0x611fff00 + 16) = 0 ∧
  RV32Word.load final.data (0x611fff00 + 72) = 15 ∧ Frame.Represents final.data input ∧
  Linked regs input origin ∧ WotsFrame.Intact origin.cpu.regs final.data ∧
  ∀ addr, 0x611fff80 ≤ addr → final.data addr = origin.data addr

theorem enter {fetch : Fetch} (frame : WotsFrame.Code fetch) (mode : WotsMode.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {regs : Frame.Regs} (top : regs 2 = 0x611ffff0)
    {input : Buf} {mid : Machine} (linked : Linked regs input mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 34 mid = some final ∧ Ready regs input mid final := by
  have witness := linked
  obtain ⟨pc, _, ptr, flag, index, position, rep⟩ := linked
  have stack : WotsFrame.sp mid.cpu.regs = 0x611fff00 := by
    simp [WotsFrame.sp, position, LeavesEntry.sp, Address.caller, KeygenFrame.pushed,
      KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  have push := WotsFrame.active frame saves mid.cpu.regs mid.data
    (by rw [stack]; unfold WotsFrame.Access; decide +kernel) (by rw [index]; decide)
  rw [← pc] at push
  have savedTop : WotsFrame.registers mid.cpu.regs 2 = 0x611fff00 := stack
  have selectMode := WotsMode.run mode runtime saves (WotsFrame.registers mid.cpu.regs)
    (WotsFrame.saved mid.cpu.regs mid.data) flag ptr (by rw [savedTop]; decide) (by rw [savedTop]; decide)
  have narrow := (RV32Memory.run_append push 17).trans selectMode
  have frameEq := run_frame narrow
  have ran := run_widen (b := Frame.sampleRam) (by
    intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨UInt32.le_trans (by decide) lo, UInt32.lt_trans hi (by decide)⟩) narrow
  have intact : Frame.Represents (WotsMode.saved (WotsFrame.saved mid.cpu.regs mid.data)
      (WotsFrame.registers mid.cpu.regs 2)) input := by
    intro pos fits
    exact (frameEq _ (decide_eq_false (fun h => UInt32.not_lt.mpr h.1
      (UInt32.lt_trans (Frame.arena_bound pos fits) (by decide))))).trans (rep pos fits)
  refine ⟨_, ran, rfl, stack, ptr, index, ?_, ?_, intact, witness, ?_, ?_⟩
  · change RV32Word.load (WotsMode.saved _ _) _ = _
    rw [savedTop, WotsMode.saved, XorFrame.load_other _ _ _ _ _ (by decide +kernel), RV32Word.load_store]
  · change RV32Word.load (WotsMode.saved _ _) _ = _
    rw [savedTop, WotsMode.saved, RV32Word.load_store]
  · change WotsFrame.Intact _ (WotsMode.saved _ (WotsFrame.sp mid.cpu.regs))
    simpa (disch := decide +kernel) only [WotsMode.saved, WotsFrame.Intact, XorFrame.load_other] using
      WotsFrame.saved_intact mid.cpu.regs mid.data
  · intro addr high
    exact frameEq _ (decide_eq_false (fun h => UInt32.not_lt.mpr high h.2))

end LeanKey.Machine.WotsEntry

#print axioms LeanKey.Machine.WotsEntry.enter
