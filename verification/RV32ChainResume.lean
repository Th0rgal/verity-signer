import verification.RV32ChainHash
import verification.RV32SpongeReturn

set_option autoImplicit false

namespace LeanKey.Machine.ChainResume

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Post (start mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x60065a38
  base : mid.cpu.regs 10 = Wipe.base
  stack : mid.cpu.regs 2 = start.cpu.regs 2
  abi : SpongeReturn.Restored mid.cpu.regs start.cpu.regs
  rep : Frame.Represents mid.data (sponge 1 ChainHash.src ChainHash.dst (LaneResume.snapshot start.data))
  high : ∀ addr, 0x611ffed0 ≤ addr → mid.data addr = start.data addr

def Result (caller final : Machine) : Prop :=
  final.cpu.pc = caller.cpu.regs 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
  final.cpu.regs 2 = 0x611fff00 ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  LaneResume.snapshot final.data = ChainEntry.remaining (LaneResume.snapshot caller.data) 0 ∧
  ChainFrame.Restored final.cpu.regs caller.cpu.regs ∧
  ∀ addr, 0x611fff00 ≤ addr → final.data addr = caller.data addr

def Returned (regs : Frame.Regs) (input : Buf) (origin : Machine) (final : Machine) : Prop :=
  final.cpu.pc = 0x6006646e ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 2 = 0x611fff00 ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  wotsChains (copy (LaneResume.snapshot final.data) 740 3240 18) false 1 =
    wotsChains input false 0 ∧
  ∃ caller, WotsWindow.Ready regs input origin caller ∧ ChainFrame.Restored final.cpu.regs caller.cpu.regs ∧
    ∀ addr, 0x611fff00 ≤ addr → final.data addr = caller.data addr

theorem first {regs input origin caller final} (ready : WotsWindow.Ready regs input origin caller)
    (result : Result caller final) : Returned regs input origin final := by
  obtain ⟨pc, base, top, rep, exactBuf, abi, high⟩ := result
  refine ⟨?_, base, top, rep, ?_, caller, ready, abi, high⟩
  · rw [pc, ready.2.1]; rfl
  · rw [exactBuf]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, source, _⟩ := ready
    exact source

private theorem keepIntact {before after : RV32Memory.Bytes} {caller : Frame.Regs}
    (same : ∀ addr, 0x611ffed0 ≤ addr → after addr = before addr)
    (intact : ChainFrame.Intact 0x611ffed0 caller before) : ChainFrame.Intact 0x611ffed0 caller after := by
  have load (addr : UInt32) (a : 0x611ffed0 ≤ addr) (b : 0x611ffed0 ≤ addr + 1)
      (c : 0x611ffed0 ≤ addr + 2) (d : 0x611ffed0 ≤ addr + 3) :
      RV32Word.load after addr = RV32Word.load before addr :=
    RV32Word.load_congr (same _ a) (same _ b) (same _ c) (same _ d)
  simpa (disch := decide) only [ChainFrame.Intact, load] using intact

theorem resume {fetch : Fetch} (back : ChainCall.BackCode fetch) (pop : ChainFrame.ReturnCode fetch)
    {index : UInt32} {caller start mid : Machine}
    (entry : ChainHash.AtSponge caller index start) (active : index < 15) (post : Post start mid) :
    if index + 1 < 15 then
      ∃ next, RV32Memory.run fetch Frame.sampleRam 3 mid = some next ∧ ChainEntry.Ready caller (index + 1) next
    else
      ∃ final, RV32Memory.run fetch Frame.sampleRam 18 mid = some final ∧ Result caller final := by
  obtain ⟨_, _, _, _, _, _, _, _, _, continuation, prior, ready, live, intact, high, same, _⟩ := entry
  have parent := ready.2.2.2.1
  obtain ⟨stack, _, count, stop, dest, base, src, field, region, cmp1, cmp2, cmp3, kept⟩ := live
  obtain ⟨_, _, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := post.abi
  let next := ChainCall.backRegisters mid.cpu.regs
  have liveNext : ChainEntry.Live caller.cpu.regs next (index + 1) :=
    ⟨post.stack.trans stack, post.base, congrArg (· + 1) (r9.trans count), r18.trans stop,
      r19.trans dest, r20.trans base, r21.trans src, r22.trans field, r23.trans region,
      r24.trans cmp1, r25.trans cmp2, r26.trans cmp3, r27.trans kept⟩
  have frame (addr : UInt32) (large : 0x611ffed0 ≤ addr) : mid.data addr = prior.data addr :=
    (post.high _ large).trans (same _ (UInt32.le_trans (by decide) large))
  have words := keepIntact frame intact
  have above (addr : UInt32) (large : 0x611fff00 ≤ addr) : mid.data addr = caller.data addr :=
    (frame _ (UInt32.le_trans (by decide) large)).trans (high _ large)
  have step := ChainCall.backRun back Frame.sampleRam mid.cpu.regs mid.data
  rw [← post.pc, r9.trans count, r18.trans stop] at step
  rw [← LaneResume.recover post.rep] at continuation
  have rep := post.rep
  rw [← LaneResume.recover post.rep] at rep
  split
  · rename_i more
    rw [ite_eq_right (UInt32.ne_of_lt more)] at step
    exact ⟨_, step, rfl, rep, continuation, parent, liveNext, words, above⟩
  · rename_i done
    have last : index + 1 = 15 := by
      apply UInt32.toNat_inj.mp
      change index.toNat < 15 at active
      change ¬ (index + 1).toNat < 15 at done
      simp only [UInt32.toNat_add, UInt32.reduceToNat] at done ⊢
      omega
    rw [ite_eq_left last] at step
    have top : next 2 = 0x611ffed0 := liveNext.1
    have callerTop : caller.cpu.regs 2 = 0x611fff00 := parent.2.1
    have ret := ChainFrame.restore pop Frame.sampleRam next caller.cpu.regs mid.data
      (by rw [top]; unfold ChainFrame.Access; decide +kernel)
      (by rw [top, ChainFrame.sp, callerTop]; rfl) (top ▸ words) (r27.trans kept)
    obtain ⟨exit, value, restored, abi⟩ := ret
    have ran := (RV32Memory.run_append step 15).trans exit
    rw [ChainEntry.remaining, last, chainF, dite_eq_right (by decide)] at continuation
    exact ⟨_, ran, rfl, value.trans post.base, restored.trans callerTop, rep, continuation,
      abi, above⟩

end LeanKey.Machine.ChainResume

#print axioms LeanKey.Machine.ChainResume.first
#print axioms LeanKey.Machine.ChainResume.resume
