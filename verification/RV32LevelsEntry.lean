import verification.RV32LeavesAll
import verification.RV32LevelsCall
import verification.RV32LevelsFrame

set_option autoImplicit false

namespace LeanKey.Machine.LevelsEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def top : UInt32 := 0x611fff70

def leaves (input : Buf) := leavesF (LeavesEntry.hashed input) 2 0 28648 1024 0

structure Ready (regs prior : Frame.Regs) (input : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x600695f4
  stack : final.cpu.regs 2 = top
  arena : final.cpu.regs 8 = Wipe.base
  base : final.cpu.regs 23 = 28648
  width : final.cpu.regs 14 = 1024
  level : final.cpu.regs 16 = 0
  tree : RV32Word.load final.data (top + 16) = 0
  layer : RV32Word.load final.data (top + 12) = 2
  height : RV32Word.load final.data (top + 8) = 10
  rep : Frame.Represents final.data (leaves input)
  source : LeavesAll.after (LaneResume.snapshot final.data) = keygenF input
  frame : ∃ caller, caller 1 = (0x60070e06 : UInt32) ∧ caller 2 = Address.caller regs 2 ∧
    LevelsFrame.Intact caller final.data ∧ caller 8 = Wipe.base ∧ KeygenKeep.Stable prior caller

theorem advance {fetch : Fetch} (call : LevelsCall.Code fetch) (code : LevelsFrame.Code fetch)
    {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {input : Buf} {mid : Machine}
    (returned : LeavesAll.Returned regs input mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 28 mid = some final ∧ Ready regs mid.cpu.regs input final ∧
      KeygenKeep.Above mid.data final.data := by
  obtain ⟨pc, ptr, stack, rep, source, basePtr, prior, args, abi⟩ := returned
  have base := abi.2.2.1.trans args.2.1
  have start := LevelsCall.run call Frame.sampleRam mid.cpu.regs mid.data
  rw [← pc] at start
  let caller := LevelsCall.registers mid.cpu.regs
  have position : LevelsFrame.sp caller = top := by
    change mid.cpu.regs 2 + 0xffffffb0 = top
    rw [stack]; simp [Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed,
      FinishFrame.sp, layout, top]
  have access : LevelsFrame.Access (LeavesEntry.saves Frame.sampleRam) caller := by
    unfold LevelsFrame.Access SpongeFrame.Accessible
    change SpongeFrame.sp caller = top at position
    unfold LevelsFrame.sp
    rw [position]; decide +kernel
  have push := LevelsFrame.run code _ caller mid.data access
  rw [ite_eq_left (show caller 16 < caller 15 from by change (0 : UInt32) < 10; decide)] at push
  have above := run_frame push
  have frame := run_widen (b := Frame.sampleRam) (fun _ ok => (Bool.and_eq_true _ _ |>.mp ok).1) push
  have arena : Frame.Represents (LevelsFrame.frame caller mid.data) (leaves input) := by
    intro pos fits
    exact (above _ (by simp only [LeavesEntry.saves,
      decide_eq_false (UInt32.not_le.mpr (Frame.arena_bound pos fits)), Bool.and_false])).trans (rep pos fits)
  obtain ⟨tree, layer, height⟩ := LevelsFrame.arguments caller mid.data
  rw [position] at tree layer height
  refine ⟨_, (RV32Memory.run_append start 20).trans frame, ⟨rfl, position, ptr, base, rfl, rfl,
    tree, layer, height, arena, ?_, caller, rfl, stack, LevelsFrame.intact .., basePtr, ?_⟩,
    KeygenKeep.levels position mid.data⟩
  · change LeavesAll.after (LaneResume.snapshot (LevelsFrame.frame caller mid.data)) = _
    rw [LaneResume.recover arena]; rw [LaneResume.recover rep] at source; exact source
  · intro reg lo hi
    have neq (other : Reg) (small : other < 19) : reg ≠ other := Fin.ne_of_gt (Fin.lt_of_lt_of_le small lo)
    simp (disch := exact neq _ (by decide)) only [caller, LevelsCall.registers, ite_eq_right]

end LeanKey.Machine.LevelsEntry

#print axioms LeanKey.Machine.LevelsEntry.advance
