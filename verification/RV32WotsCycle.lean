import verification.RV32WotsGuardCall
import verification.RV32WotsExit

set_option autoImplicit false

namespace LeanKey.Machine.WotsCycle

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast WotsNext

structure Copied (regs : Frame.Regs) (input : Buf) (origin : Machine) (index : UInt32) (s : Machine) : Prop where
  pc : s.cpu.pc = 0x60066718
  first : 1 ≤ index
  active : index < 36
  stack : s.cpu.regs 2 = top
  base : s.cpu.regs 9 = Wipe.base
  arena : s.cpu.regs 18 = Wipe.base
  current : s.cpu.regs 19 = index
  pointer : s.cpu.regs 24 = Wipe.base + delta index
  stride : s.cpu.regs 25 = delta index
  anchor : RV32Word.load s.data (top + 12) = 3266
  mode : RV32Word.load s.data (top + 16) = 0
  rep : Frame.Represents s.data (LaneResume.snapshot s.data)
  source : wotsChains (LaneResume.snapshot s.data) false (index + 1) = wotsChains input false 0
  origin : Origin regs input origin s.data

theorem next {fetch : Fetch} (code : WotsExit.Code fetch) {regs input origin index mid}
    (done : Copied regs input origin index mid) (more : index + 1 < 36) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 5 mid = some final ∧ Head regs input origin (index + 1) final := by
  have ran := WotsExit.run code Frame.sampleRam mid.cpu.regs mid.data
  rw [← done.pc, done.current, ite_eq_right (UInt32.ne_of_lt more)] at ran
  have step : delta index + 18 = delta (index + 1) ∧ 1 ≤ index + 1 := by
    let pos : Fin 36 := ⟨index.toNat, done.active⟩
    rw [show index = pos.val.toUInt32 from UInt32.ofNat_toNat.symm]
    exact (by decide +kernel : ∀ pos : Fin 36, delta pos.val.toUInt32 + 18 = delta (pos.val.toUInt32 + 1) ∧
      1 ≤ pos.val.toUInt32 + 1) pos
  refine ⟨_, ran, rfl, step.2, more, done.stack, done.base, congrArg (· + 1) done.current,
    ?_, (congrArg (· + 18) done.stride).trans step.1, done.anchor, done.mode, done.rep, done.source, done.origin⟩
  change mid.cpu.regs 24 + 18 = _
  rw [done.pointer, UInt32.add_assoc, step.1]

theorem restore {caller : Frame.Regs} {before after : RV32Memory.Bytes}
    (stack : WotsFrame.sp caller = top) (intact : WotsFrame.Intact caller before)
    (same : ∀ addr, top + 76 ≤ addr → after addr = before addr) : WotsFrame.Intact caller after := by
  have load (addr : UInt32) (a : top + 76 ≤ addr) (b : top + 76 ≤ addr + 1)
      (c : top + 76 ≤ addr + 2) (d : top + 76 ≤ addr + 3) :
      RV32Word.load after addr = RV32Word.load before addr :=
    RV32Word.load_congr (same _ a) (same _ b) (same _ c) (same _ d)
  simpa (disch := decide) only [WotsFrame.Intact, stack, load] using intact

theorem finish {fetch : Fetch} (code : WotsExit.Code fetch) (pop : WotsExit.ReturnCode fetch)
    {regs : Frame.Regs} {origin : Machine} (layout : regs 2 = 0x611ffff0) {input index mid}
    (done : Copied regs input origin index mid) (last : ¬ index + 1 < 36) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 21 mid = some final ∧ WotsEntry.Returned regs input origin final := by
  have current : index = 35 := by
    have active := done.active
    apply UInt32.toNat_inj.mp
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.reduceToNat] at active last ⊢
    omega
  obtain ⟨prior, entry, high⟩ := done.origin
  obtain ⟨_, _, _, _, _, _, _, linked, intact, saved⟩ := entry
  have position := linked.stack
  have stack : WotsFrame.sp origin.cpu.regs = top := by
    simp [WotsFrame.sp, position, LeavesEntry.sp, Address.caller, KeygenFrame.pushed,
      KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, layout, top]
  have frame := restore stack intact high
  obtain ⟨live, ran, base, sp, abi⟩ := WotsExit.leaf code pop Frame.sampleRam mid.cpu.regs
    origin.cpu.regs mid.data (done.current.trans current) (done.stack.trans stack.symm)
    (by rw [done.stack]; unfold WotsFrame.Access; decide +kernel) frame linked.link done.arena
  rw [← done.pc] at ran
  have source := done.source
  rw [current, wotsChains, dite_eq_right (by decide)] at source
  refine ⟨_, ran, rfl, base, done.rep, source, linked, sp, abi, ?_⟩
  intro addr above
  exact (high addr (UInt32.le_trans (by decide) above)).trans (saved addr above)

def CopyBack (fetch : Fetch) :=
  ∀ {regs input origin index mid}, WotsGuardCall.Ready regs input origin index mid →
    ∃ final, RV32Memory.run fetch Frame.sampleRam 358 mid = some final ∧ Copied regs input origin index final

structure Code (fetch : Fetch) : Prop where
  setup : WotsNext.SetupCode fetch
  invoke : WotsGuardCall.Code fetch
  exit : WotsExit.Code fetch
  pop : WotsExit.ReturnCode fetch

theorem run {fetch rom : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (chain : WotsRepeat.Chain fetch rom) (copyBack : CopyBack fetch)
    {regs : Frame.Regs} {origin : Machine} (layout : regs 2 = 0x611ffff0) {input index mid} (head : Head regs input origin index mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧ WotsEntry.Returned regs input origin final := by
  obtain ⟨steps, returned, invoked, result⟩ := WotsGuardCall.advance code.invoke runtime chain head
  obtain ⟨written, stores, copied⟩ := copyBack result
  have through := (mapped_append invoked 358).trans (lift_mapped stores rom)
  by_cases more : index + 1 < 36
  · obtain ⟨start, inc, live⟩ := next code.exit copied more
    obtain ⟨cost, final, rest, done⟩ := run code runtime chain copyBack layout live
    have before := (mapped_append through 5).trans (lift_mapped inc rom)
    exact ⟨_, final, (mapped_append before cost).trans rest, done⟩
  · obtain ⟨final, ret, done⟩ := finish code.exit code.pop layout copied more
    exact ⟨_, final, (mapped_append through 21).trans (lift_mapped ret rom), done⟩
termination_by 36 - index.toNat
decreasing_by
  have active := head.active
  simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.reduceToNat] at active ⊢
  omega

end LeanKey.Machine.WotsCycle

#print axioms LeanKey.Machine.WotsCycle.next
#print axioms LeanKey.Machine.WotsCycle.restore
#print axioms LeanKey.Machine.WotsCycle.finish
#print axioms LeanKey.Machine.WotsCycle.run
