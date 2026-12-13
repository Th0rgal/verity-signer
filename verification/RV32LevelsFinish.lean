import verification.RV32RootCopy
import verification.RV32LevelsPop

set_option autoImplicit false
namespace LeanKey.Machine.LevelsFinish
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

theorem run {fetch : Fetch} (root : RootCopy.Code fetch) (pop : LevelsPop.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (live caller : Frame.Regs)
    (data : RV32Memory.Bytes) (stack : live 2 = 0x611fff70)
    (frame : live 2 = LevelsFrame.sp caller) (intact : LevelsFrame.Intact caller data)
    (base : live 8 = Wipe.base) (src : live 23 = 65476)
    (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ final : Machine, RV32Memory.run fetch Frame.sampleRam 348 ⟨⟨0x60069b90,live⟩,data⟩ = some final ∧
      final.cpu.pc = caller 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
      final.cpu.regs 2 = caller 2 ∧ SpongeReturn.Restored final.cpu.regs caller ∧
      Frame.Represents final.data (copy buf 65476 610 18) ∧
      ∀ addr, caller 2 ≤ addr → final.data addr = data addr := by
  have permits : Wipe.Permits Frame.sampleRam := fun _ lo hi =>
    decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  obtain ⟨last, result, copied, ptr, sp, represented, high⟩ :=
    RootCopy.run root runtime permits live data base src buf rep
  have position : SpongeFrame.sp caller = 0x611fff70 := frame.symm.trans stack
  have callerTop : caller 2 = 0x611fffc0 := by
    have eq := congrArg (· + (80 : UInt32)) position
    simpa only [SpongeFrame.sp, UInt32.add_assoc, UInt32.reduceAdd, UInt32.add_zero] using eq
  have access : RV32Block.Permits Frame.sampleRam (last 2) LevelsPop.reloads := by
    rw [sp,stack]; simp only [LevelsPop.reloads, RV32Block.Permits]; decide +kernel
  have word (addr : UInt32) (bounds : Wipe.limit ≤ addr ∧ Wipe.limit ≤ addr+1 ∧
      Wipe.limit ≤ addr+2 ∧ Wipe.limit ≤ addr+3) :
      RV32Word.load result addr = RV32Word.load data addr :=
    RV32Word.load_congr (high _ bounds.1) (high _ bounds.2.1) (high _ bounds.2.2.1) (high _ bounds.2.2.2)
  have kept : LevelsFrame.Intact caller result := by
    unfold LevelsFrame.Intact SpongeFrame.Intact at intact ⊢
    rw [position] at intact ⊢
    simpa (disch := decide +kernel) only [word] using intact
  obtain ⟨returned, value, restoredSp, abi⟩ :=
    LevelsPop.restore pop Frame.sampleRam last caller result access (sp.trans frame) kept
  refine ⟨_, (RV32Memory.run_append copied 15).trans returned, rfl, value.trans ptr,
    restoredSp, abi, represented, ?_⟩
  intro addr above
  rw [callerTop] at above
  exact high addr (UInt32.le_trans (by decide) above)

end LeanKey.Machine.LevelsFinish
#print axioms LeanKey.Machine.LevelsFinish.run
