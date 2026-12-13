import verification.RV32LevelStep

set_option autoImplicit false

namespace LeanKey.Machine.LevelsAll

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LevelRange LevelsEntry

def tree (level : Fin 11) (buf : Buf) := levelsF buf 2 0 (base level) (width level) 10 level.val.toUInt32

structure Exit (caller : Frame.Regs) (buf : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = caller 1 &&& 0xfffffffe
  arena : final.cpu.regs 10 = Wipe.base
  stack : final.cpu.regs 2 = caller 2
  abi : SpongeReturn.Restored final.cpu.regs caller
  rep : Frame.Represents final.data buf

theorem unfoldStep {level : Fin 11} (active : level.val < 10) (buf : Buf) :
    tree level buf = tree (level + 1) (LevelStep.result level buf) := by
  have lt : ∀ lev : Fin 11, lev.val < 10 → lev.val.toUInt32 < 10 := by decide +kernel
  obtain ⟨_, size, root, _, inc, _⟩ := step level active
  unfold tree LevelStep.result LevelStep.input
  rw [levelsF, dite_eq_left (lt level active), root, ← size, ← inc]
  rfl

theorem loop {fetch rom : Fetch} (code : LevelStep.Code fetch) (short : ParentHash.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    (root : RootCopy.Code fetch) (pop : LevelsPop.Code fetch) {caller : Frame.Regs}
    {level : Fin 11} {buf : Buf} {mid : Machine} (ready : LevelStep.Ready caller level buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧ Exit caller (tree level buf) final ∧
      KeygenKeep.Above mid.data final.data := by
  by_cases active : level.val < 10
  · obtain ⟨cost, out, body, next, high⟩ := LevelStep.run code short protectedBytes active ready
    obtain ⟨steps, final, rest, exit, same⟩ := loop code short protectedBytes root pop next
    rw [unfoldStep active]
    exact ⟨_, final, (mapped_append body steps).trans rest, exit, high.trans same⟩
  · have last : level = 10 := by apply Fin.ext; change level.val = 10; omega
    subst level
    obtain ⟨entry, live, saved, rep⟩ := ready
    change mid.cpu.pc = 0x60069b90 at entry
    obtain ⟨final, ran, pc, ptr, stack, abi, output, high⟩ := LevelsFinish.run root pop
      code.parents.block.clear.runtime mid.cpu.regs caller mid.data live.stack
      (live.stack.trans saved.position.symm) saved.intact live.arena (live.root.trans LevelRange.root.1) buf rep
    rw [← entry] at ran
    rw [tree, levelsF, dite_eq_right (by decide), LevelRange.root.1]
    have pos := congrArg (· + (80 : UInt32)) saved.position
    simp only [SpongeFrame.sp, UInt32.add_assoc, UInt32.reduceAdd, UInt32.add_zero] at pos
    rw [pos] at high
    exact ⟨_, final, lift_mapped ran rom, ⟨pc, ptr, stack, abi, output⟩, high⟩
termination_by 10 - level.val
decreasing_by rw [(step level active).2.2.2.2.2]; omega

def after (root : Buf) := extendRoot (shakeAt (copy (address root 2 0 8 0 0 0) 400 740 32) 700 72 3900 144) 0

def Returned (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x60070e06 ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 2 = Address.caller regs 2 ∧
  Frame.Represents final.data (tree 0 (leaves input)) ∧ after (LaneResume.snapshot final.data) = keygenF input ∧
  final.cpu.regs 8 = Wipe.base ∧ ∃ caller, caller 1 = (0x60070e06 : UInt32) ∧ SpongeReturn.Restored final.cpu.regs caller

theorem run {fetch rom : Fetch} (setup : LevelsSetup.Code fetch) (code : LevelStep.Code fetch)
    (short : ParentHash.Short fetch rom) (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    (root : RootCopy.Code fetch) (pop : LevelsPop.Code fetch) {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0)
    {input : Buf} {mid : Machine} {prior : Frame.Regs} (ready : Ready regs prior input mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧ Returned regs input final ∧
      KeygenKeep.Above mid.data final.data ∧ KeygenKeep.Stable prior final.cpu.regs := by
  obtain ⟨pc, stack, arena, start, size, index, treeArg, layer, height, rep, source, caller, link, sp, intact, ptr8, live⟩ := ready
  have position : SpongeFrame.sp caller = top := by
    simp [SpongeFrame.sp, sp, Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed,
      FinishFrame.sp, layout, top]
  have init := LevelsSetup.run setup Frame.sampleRam mid.cpu.regs mid.data
  rw [← pc] at init
  let first : Machine := ⟨⟨0x60069624, LevelsSetup.registers mid.cpu.regs⟩, mid.data⟩
  have entry : LevelStep.Ready caller 0 (leaves input) first :=
    ⟨rfl, ⟨stack, arena, rfl, index, rfl, size, start, rfl, rfl, rfl⟩,
      ⟨position, intact, treeArg, layer, height⟩, rep⟩
  obtain ⟨steps, final, ran, exit, high⟩ := loop code short protectedBytes root pop entry
  obtain ⟨returned, ptr, restored, abi, output⟩ := exit
  rw [link] at returned
  refine ⟨_, final, (mapped_append (lift_mapped init rom) steps).trans ran, ⟨returned, ptr,
    restored.trans sp, output, ?_, abi.2.1.trans ptr8, caller, link, abi⟩, high,
    live.trans (KeygenKeep.restored abi)⟩
  rw [LaneResume.recover output]
  rw [LaneResume.recover rep] at source
  exact source

end LeanKey.Machine.LevelsAll

#print axioms LeanKey.Machine.LevelsAll.unfoldStep
#print axioms LeanKey.Machine.LevelsAll.loop
#print axioms LeanKey.Machine.LevelsAll.run
