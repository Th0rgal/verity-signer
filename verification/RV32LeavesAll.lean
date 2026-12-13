import verification.RV32KeygenKeep

set_option autoImplicit false

namespace LeanKey.Machine.LeavesAll

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LeafIndex LeavesEntry

theorem position {regs : Frame.Regs} (top : regs 2 = 0x611ffff0) : sp regs = 0x611fff80 := by
  simp [sp, Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]

theorem enter {fetch : Fetch} (code : LeavesEntry.Code fetch) {regs : Frame.Regs}
    (layout : regs 2 = 0x611ffff0) {input : Buf} {mid : Machine} (returned : SpongeScope.Returned regs input mid) :
    ∃ final caller, RV32Memory.run fetch Frame.sampleRam 43 mid = some final ∧ Ready 0 (hashed input) final ∧
      LeavesCall.Args caller ∧ caller 2 = Address.caller regs 2 ∧ LeavesFrame.Intact caller final.data ∧
      caller 8 = Wipe.base ∧ KeygenKeep.Above mid.data final.data ∧ KeygenKeep.Stable mid.cpu.regs caller := by
  let allowed := Frame.sampleRam
  have stack := LeavesEntry.witness regs layout
  have place := position layout
  obtain ⟨pc, ptr, top, rep, _, _, spongeArgs, restored⟩ := returned
  obtain ⟨caller, ran, args, stable, kept⟩ := LeavesCall.run code.call mid.cpu.regs ptr
  have arena := stable.trans (restored.2.1.trans spongeArgs.2.2.2.2.2.2.2)
  have callerTop := (kept 2 (by decide)).trans top
  have position : LeavesFrame.sp caller = sp regs := congrArg (· - 64) callerTop
  have active : caller 15 < caller 14 := by
    obtain ⟨_, _, _, _, _, _, count, idx⟩ := args
    rw [count, idx]; decide
  have push := LeavesFrame.run code.frame (saves allowed) caller mid.data active (by rw [position]; exact stack.frame)
  have store := LeavesSetup.run code.setup (saves allowed) (LeavesFrame.pushed caller)
    (LeavesFrame.saved caller mid.data) (by
      change wordAllowed _ (LeavesFrame.sp caller + 8) = true
      rw [position]; exact stack.scratch)
  have spills := (RV32Memory.run_append push 19).trans store
  have above := run_frame spills
  have frame := run_widen (b := allowed) (fun _ ok => (Bool.and_eq_true _ _ |>.mp ok).1) spills
  rw [← pc] at ran
  have init := (RV32Memory.run_append (lift_run ran allowed mid.data) 34).trans frame
  refine ⟨_, caller, init, ⟨rfl, args.2.2.1, ?_, ?_, ?_⟩, args, callerTop, ?_, arena,
    KeygenKeep.leaves (position.trans place) mid.data, KeygenKeep.stable kept⟩
  · obtain ⟨_, _, _, layer, tree, base, count, index⟩ := args
    change Live 0 (LeavesSetup.registers (LeavesFrame.pushed caller))
    constructor <;> simp [LeavesSetup.registers, LeavesFrame.pushed, position, place, layer, tree,
      base, count, index, offset, Wipe.base]
  · intro pos fits
    have same := above (Wipe.base + UInt32.ofNat pos) (by
      simp only [saves, decide_eq_false (UInt32.not_le.mpr (Frame.arena_bound pos fits)), Bool.and_false])
    exact same.trans (rep pos fits)
  · rw [← place, ← position]; exact RV32Word.load_store ..
  · change LeavesFrame.Intact caller (RV32Word.store (LeavesFrame.saved caller mid.data)
      (LeavesFrame.sp caller + 8) 0xffff0011)
    simpa (disch := decide +kernel) only [LeavesFrame.Intact, XorFrame.load_other] using
      LeavesFrame.saved_intact caller mid.data

def after (leaves : Buf) :=
  let root := levelsF leaves 2 0 28648 1024 10 0
  extendRoot (shakeAt (copy (address root 2 0 8 0 0 0) 400 740 32) 700 72 3900 144) 0

def Returned (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x60070df0 ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 2 = Address.caller regs 2 ∧
  Frame.Represents final.data (leavesF (hashed input) 2 0 28648 1024 0) ∧
  after (LaneResume.snapshot final.data) = keygenF input ∧
  final.cpu.regs 8 = Wipe.base ∧ ∃ caller, LeavesCall.Args caller ∧ SpongeReturn.Restored final.cpu.regs caller

theorem run {fetch rom : Fetch} (code : LeavesEntry.Code fetch) (back : LeavesBack.Code fetch)
    (pop : LeavesPop.Code fetch) (body : LeavesLoop.Body fetch rom) {regs : Frame.Regs}
    (layout : regs 2 = 0x611ffff0) {input : Buf} {mid : Machine} (returned : SpongeScope.Returned regs input mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧ Returned regs input final ∧
      KeygenKeep.Above mid.data final.data ∧ KeygenKeep.Stable mid.cpu.regs final.cpu.regs := by
  obtain ⟨start, caller, ran, ready, args, stack, saved, arena, high, live⟩ := enter code layout returned
  obtain ⟨steps, last, loopRun, exit⟩ := LeavesLoop.run back body (by decide) ready
  have place : LeavesFrame.sp caller = 0x611fff80 := by rw [LeavesFrame.sp, stack]; exact position layout
  have intact := LeavesLoop.intact place saved exit.same
  obtain ⟨epilogue, ptr, top, abi⟩ := LeavesPop.restore pop Frame.sampleRam last.cpu.regs caller last.data
    (by rw [exit.stack]; unfold LeavesFrame.Access; decide +kernel) (exit.stack.trans place.symm) intact
  rw [← exit.pc, args.1] at epilogue
  have through := (mapped_append (lift_mapped ran rom) steps).trans loopRun
  refine ⟨_, _, (mapped_append through 15).trans (lift_mapped epilogue rom), ⟨rfl, ptr.trans exit.ptr,
    top.trans stack, exit.rep, ?_, abi.2.1.trans arena, caller, args, abi⟩,
    high.trans (fun addr above => exit.same addr (UInt32.le_trans (by decide) above)),
    live.trans (KeygenKeep.restored abi)⟩
  change after (LaneResume.snapshot last.data) = _
  rw [LaneResume.recover exit.rep]; rfl

end LeanKey.Machine.LeavesAll

#print axioms LeanKey.Machine.LeavesAll.position
#print axioms LeanKey.Machine.LeavesAll.enter
#print axioms LeanKey.Machine.LeavesAll.run
