import verification.RV32WotsCycle
import verification.RV32WotsPut

set_option autoImplicit false

namespace LeanKey.Machine.WotsComplete

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast WotsNext

theorem copyBack {fetch : Fetch} (code : WotsPut.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) :
    WotsCycle.CopyBack fetch := by
  intro regs input origin index mid ready
  let pos : Fin 36 := ⟨index.toNat, ready.active⟩
  have same : WotsPut.slot pos = slot index := by
    unfold WotsPut.slot slot; rw [show pos.val.toUInt32 = index from UInt32.ofNat_toNat]
  have slots : WotsPut.Slots mid.data := by
    intro idx
    by_cases zero : idx.val = 0
    · rw [zero]; exact ready.guard
    let prev : Fin 12 := ⟨idx.val - 1, by omega⟩
    have eq : ∀ prev : Fin 12, 68 - 4 * (prev.val + 1).toUInt32 = WotsGuard.spill prev.val := by decide +kernel
    rw [show idx.val = prev.val + 1 by dsimp [prev]; omega, eq]
    exact ready.guards prev prev.isLt
  have guards : ∀ idx, mid.cpu.regs (WotsPut.guardReg idx) = 0 := by
    intro idx
    obtain ⟨a, b, c, d, _⟩ := ready.flags
    unfold WotsPut.guardReg
    split_ifs <;> assumption
  obtain ⟨live, mem, ran, kept, base, rep, high⟩ := WotsPut.run code runtime pos mid.cpu.regs mid.data _
    ready.rep (ready.resultBase.trans ready.base.symm) ready.stack ready.base
    (by rw [same]; exact ready.address) slots guards
  rw [← ready.pc] at ran
  rw [same] at rep
  refine ⟨_, ran, rfl, ready.first, ready.active, (kept 2 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ready.stack, base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (kept 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.base
  · exact (kept 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.current
  · exact (kept 24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.pointer
  · exact (kept 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.stride
  · rw [← ready.anchor]; apply RV32Word.load_congr <;> exact high _ (by decide)
  · rw [← ready.mode]; apply RV32Word.load_congr <;> exact high _ (by decide)
  · dsimp only; rw [LaneResume.recover rep]; exact rep
  · dsimp only; rw [LaneResume.recover rep]
    have fits : ∀ idx : Fin 36, ((740 : UInt32) ≤ 65536 && WotsPut.slot idx ≤ 65536 &&
        (18 : UInt32) ≤ 65536 - 740 && (18 : UInt32) ≤ 65536 - WotsPut.slot idx) = true := by
      decide +kernel
    have valid := fits pos
    rw [same] at valid
    have source := ready.source
    rw [copy, ite_eq_left valid] at source
    exact source
  · obtain ⟨prior, entry, saved⟩ := ready.origin
    exact ⟨prior, entry, fun addr above => (high addr (UInt32.le_trans (by decide) above)).trans (saved addr above)⟩

theorem run {fetch rom : Fetch} (code : WotsCycle.Code fetch) (put : WotsPut.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (chain : WotsRepeat.Chain fetch rom)
    {regs : Frame.Regs} {origin : Machine} (layout : regs 2 = 0x611ffff0) {input mid} (ready : WotsBack.Ready regs input origin mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧ WotsEntry.Returned regs input origin final := by
  obtain ⟨start, setup, head⟩ := WotsNext.setup code.setup ready
  obtain ⟨steps, final, rest, done⟩ := WotsCycle.run code runtime chain (copyBack put runtime) layout head
  exact ⟨_, final, (mapped_append (lift_mapped setup rom) steps).trans rest, done⟩

structure Code (fetch : Fetch) : Prop where
  frame : WotsFrame.Code fetch
  mode : WotsMode.Code fetch
  tag : WotsIndex.Code fetch
  head : WotsHead.Code fetch
  save : WotsHead.SaveCode fetch
  spills : ∀ idx : Fin 9, WotsLoad.Code fetch idx
  pointers : ∀ idx : Fin 7, WotsPointers.Code fetch idx
  last : WotsPointers.FinalCode fetch
  invoke : WotsInvoke.Code fetch
  back : WotsBack.Code fetch
  cycle : WotsCycle.Code fetch
  put : WotsPut.Code fetch

theorem call {fetch rom : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (chain : WotsRepeat.Chain fetch rom) {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0)
    {input : Buf} {origin : Machine} (linked : WotsEntry.Linked regs input origin) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps origin = some final ∧
      WotsEntry.Returned regs input origin final := by
  obtain ⟨mid, enter, ready⟩ := WotsEntry.enter code.frame code.mode runtime layout linked
  obtain ⟨head, prep, loaded⟩ := WotsHead.advance code.tag code.head code.save runtime ready
  obtain ⟨caller, invoke, args⟩ :=
    WotsWindow.invoke code.spills code.pointers code.last code.invoke runtime loaded
  obtain ⟨steps, returned, body, result⟩ := chain (ChainEntry.first args)
  obtain ⟨start, back, copied⟩ := WotsBack.advance code.back runtime (ChainResume.first args result)
  obtain ⟨cost, final, rest, done⟩ := run code.cycle code.put runtime chain layout copied
  have pre := (RV32Memory.run_append ((RV32Memory.run_append enter 57).trans prep) 356).trans invoke
  have through := (mapped_append (lift_mapped pre rom) steps).trans body
  have tail := (mapped_append through 340).trans (lift_mapped back rom)
  exact ⟨_, final, (mapped_append tail cost).trans rest, done⟩

end LeanKey.Machine.WotsComplete

#print axioms LeanKey.Machine.WotsComplete.copyBack
#print axioms LeanKey.Machine.WotsComplete.run
#print axioms LeanKey.Machine.WotsComplete.call
