import verification.RV32WotsGuardLoop
import verification.RV32WotsGuardTail
import verification.RV32WotsRepeat

set_option autoImplicit false

namespace LeanKey.Machine.WotsGuardCall

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast WotsNext

structure Code (fetch : Fetch) : Prop where
  index : WotsNext.Code fetch
  head : WotsGuardHead.Code fetch
  middle : ∀ idx, WotsGuard.Code fetch idx
  tail : WotsGuardTail.Code fetch
  call : WotsInvoke.NextCode fetch

structure Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (index : UInt32) (s : Machine) : Prop where
  pc : s.cpu.pc = 0x60066ab4
  first : 1 ≤ index
  active : index < 36
  stack : s.cpu.regs 2 = top
  resultBase : s.cpu.regs 10 = Wipe.base
  base : s.cpu.regs 18 = Wipe.base
  current : s.cpu.regs 19 = index
  pointer : s.cpu.regs 24 = Wipe.base + delta index
  stride : s.cpu.regs 25 = delta index
  address : s.cpu.regs 26 = Wipe.base + slot index + 8
  flags : s.cpu.regs 20 = 0 ∧ s.cpu.regs 21 = 0 ∧ s.cpu.regs 22 = 0 ∧ s.cpu.regs 23 = 0 ∧ s.cpu.regs 27 = 1
  guards : WotsGuardMemory.Saved s.data 12
  guard : RV32Word.load s.data (top + 68) = 0
  anchor : RV32Word.load s.data (top + 12) = 3266
  mode : RV32Word.load s.data (top + 16) = 0
  rep : Frame.Represents s.data (LaneResume.snapshot s.data)
  source : wotsChains (copy (LaneResume.snapshot s.data) 740 (slot index) 18)
    false (index + 1) = wotsChains input false 0
  origin : Origin regs input origin s.data

theorem advance {fetch rom : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (chain : WotsRepeat.Chain fetch rom) {regs input origin index start} (head : Head regs input origin index start) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps start = some final ∧ Ready regs input origin index final := by
  obtain ⟨mid, setup, ready⟩ := WotsNext.advance code.index runtime head
  obtain ⟨first, beginCopy, one, _⟩ := WotsGuardHead.advance code.head runtime ready
  obtain ⟨last, sweep, live⟩ := WotsGuardLoop.advance code.middle runtime one 12 (by decide)
  let pos : Fin 36 := ⟨index.toNat, head.active⟩
  have same : WotsGuardTail.slot pos = slot index := by
    unfold WotsGuardTail.slot slot; rw [show pos.val.toUInt32 = index from UInt32.ofNat_toNat]
  obtain ⟨out, mem, finish, sp, base, current, ptr, stride, addr, f20, f21, f22, f23, f27, rep, kept⟩ :=
    WotsGuardTail.run code.tail runtime pos last.cpu.regs last.data _ live.rep live.base
      (by rw [same]; exact live.offset) (by rw [same]; exact live.address) (by rw [same]; exact live.byte)
  rw [same] at rep
  have site : last.cpu.pc = 0x600669d6 := live.site
  rw [← site] at finish
  have stop : RV32Word.load mem (top + 72) = 15 := by
    rw [← one.stop]
    apply RV32Word.load_congr <;> exact (kept _ (by decide)).trans (live.high _ (by decide) (.inr (by decide)))
  let caller : Machine := ⟨⟨0x60066a9e, out⟩, mem⟩
  obtain ⟨steps, final, traced, result⟩ := WotsRepeat.invoke code.call chain (start := caller) rfl
    (sp.trans live.stack) (base.trans live.base) stop rep
  have prefixRun := (RV32Memory.run_append setup 24).trans beginCopy
  have middle := (RV32Memory.run_append prefixRun _).trans sweep
  have copied := (RV32Memory.run_append middle 98).trans finish
  have high (loc : UInt32) (above : top ≤ loc) : final.data loc = last.data loc :=
    (result.high _ above).trans (kept _ (UInt32.le_trans (by decide) above))
  have outside (loc : UInt32) (above : top ≤ loc) (apart : loc < top + 20 ∨ top + 68 ≤ loc) :
      final.data loc = first.data loc :=
    (high _ above).trans (live.high _ (UInt32.le_trans (by decide) above) apart)
  obtain ⟨_, _, _, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := result.saved
  refine ⟨_, final, (mapped_append (lift_mapped copied rom) steps).trans traced, result.pc,
    head.first, head.active, result.stack, result.base, r18.trans (base.trans live.base), r19.trans (current.trans live.current),
    r24.trans (ptr.trans live.pointer), r25.trans (stride.trans live.stride), r26.trans (addr.trans live.address),
    ⟨r20.trans f20, r21.trans f21, r22.trans f22, r23.trans f23, r27.trans f27⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx bound
    rw [← live.guards idx bound]
    have bounds : ∀ idx : Fin 12, let loc := top + WotsGuard.spill idx.val
        top ≤ loc ∧ top ≤ loc + 1 ∧ top ≤ loc + 2 ∧ top ≤ loc + 3 := by decide +kernel
    obtain ⟨a, b, c, d⟩ := bounds idx
    exact RV32Word.load_congr (high _ a) (high _ b) (high _ c) (high _ d)
  · rw [← one.guard]; apply RV32Word.load_congr <;> exact outside _ (by decide) (by decide)
  · rw [← one.anchor]; apply RV32Word.load_congr <;> exact outside _ (by decide) (by decide)
  · rw [← one.mode]; apply RV32Word.load_congr <;> exact outside _ (by decide) (by decide)
  · rw [LaneResume.recover result.rep]; exact result.rep
  · rw [LaneResume.recover result.rep]
    have continuation := live.copy
    change copyLoop _ _ _ _ 13 = _ at continuation
    rw [continuation]; exact one.source
  · obtain ⟨prior, entry, saved⟩ := one.origin
    refine ⟨prior, entry, ?_⟩
    intro loc large
    exact (outside loc (UInt32.le_trans (by decide) large) (.inr (UInt32.le_trans (by decide) large))).trans
      (saved loc large)

end LeanKey.Machine.WotsGuardCall

#print axioms LeanKey.Machine.WotsGuardCall.advance
