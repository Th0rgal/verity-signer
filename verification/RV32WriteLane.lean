import verification.RV32WriteCode
import verification.RV32WriteShifts
import verification.RV32WriteStep
import verification.RV32StoreValue

set_option autoImplicit false

namespace LeanKey.Machine.WriteLane

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch LanePointers WriteStep WriteShifts

def result (regs : Frame.Regs) :=
  let regs := firstRegs (after regs 0x600646ba 0)
  let regs := secondRegs (after regs 0x600646d4 1)
  let regs := thirdRegs (after regs 0x600646ee 2)
  let regs := after regs 0x60064706 3
  let regs := after regs 0x60064718 4
  let regs := after regs 0x6006472a 5
  let regs := after regs 0x6006473c 6
  after regs 0x6006474e 7

set_option maxRecDepth 4096 in
theorem run {fetch : Fetch} (code : Code fetch) (shifts : WriteShifts.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {top : UInt32} (apart : LaneSweep.Apart top)
    (access : Access allowed top) {data : RV32Memory.Bytes} (saved : Saved data top)
    (regs : Frame.Regs) (stack : regs 2 = top) :
    RV32Memory.run fetch allowed 86 ⟨⟨0x600646ba, regs⟩, data⟩ =
      some ⟨⟨0x60064760, result regs⟩, StoreValue.written data (regs 8) (regs 22)⟩ := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := code
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := access
  obtain ⟨step0, s1⟩ := one c0 runtime permits apart saved regs stack a0 saved.1 (by decide) (by decide)
  let r1 := firstRegs (after regs 0x600646ba 0)
  obtain ⟨step1, s2⟩ := one c1 runtime permits apart s1 r1 stack a1 s1.2.1 (by decide) (by decide)
  let r2 := secondRegs (after r1 0x600646d4 1)
  obtain ⟨step2, s3⟩ := one c2 runtime permits apart s2 r2 stack a2 s2.2.2.1 (by decide) (by decide)
  let r3 := thirdRegs (after r2 0x600646ee 2)
  obtain ⟨step3, s4⟩ := one c3 runtime permits apart s3 r3 stack a3 s3.2.2.2.1 (by decide) (by decide)
  let r4 := after r3 0x60064706 3
  obtain ⟨step4, s5⟩ := one c4 runtime permits apart s4 r4 stack a4 s4.2.2.2.2.1 (by decide) (by decide)
  let r5 := after r4 0x60064718 4
  obtain ⟨step5, s6⟩ := one c5 runtime permits apart s5 r5 stack a5 s5.2.2.2.2.2.1 (by decide) (by decide)
  let r6 := after r5 0x6006472a 5
  obtain ⟨step6, s7⟩ := one c6 runtime permits apart s6 r6 stack a6 s6.2.2.2.2.2.2.1 (by decide) (by decide)
  let r7 := after r6 0x6006473c 6
  have step7 := (one c7 runtime permits apart s7 r7 stack a7 s7.2.2.2.2.2.2.2 (by decide) (by decide)).1
  have p1 := (RV32Memory.run_append step0 2).trans (first shifts allowed _ _)
  have p2 := (RV32Memory.run_append ((RV32Memory.run_append p1 10).trans step1) 2).trans
    (second shifts allowed _ _)
  have p3 := (RV32Memory.run_append ((RV32Memory.run_append p2 10).trans step2) 2).trans
    (third shifts allowed _ _)
  have p4 := (RV32Memory.run_append p3 10).trans step3
  have p5 := (RV32Memory.run_append p4 10).trans step4
  have p6 := (RV32Memory.run_append p5 10).trans step5
  have p7 := (RV32Memory.run_append p6 10).trans step6
  exact (RV32Memory.run_append p7 10).trans step7

def Stored (profile : ShortAbsorb.Profile) (regs : Frame.Regs) (outputRegion : LeanKey.Fast.Region) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  let arena := state input
  let lane := ld arena 0 (by decide) ^^^ lw arena profile.src profile.tag true 0 0
  final.cpu.pc = 0x60064760 ∧ Frame.Represents final.data (st arena 0 lane (by decide)) ∧
  ∃ mid, XorValue.Computed profile regs outputRegion input mid ∧ final.cpu.regs = result mid.cpu.regs ∧
    final.data = StoreValue.written mid.data (mid.cpu.regs 8) (mid.cpu.regs 22)

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : Code fetch) (shifts : WriteShifts.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {outputRegion : LeanKey.Fast.Region} {input : Buf} {mid : RV32Memory.Machine}
    (computed : XorValue.Computed profile regs outputRegion input mid) :
    ∃ final, RV32Memory.run fetch allowed 86 mid = some final ∧ Stored profile regs outputRegion input final := by
  obtain ⟨top, saved⟩ := LanePointers.live computed
  have ran := run code shifts runtime permits stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2
    (access stack) saved mid.cpu.regs top
  rw [← computed.1] at ran
  have rep := StoreValue.refines computed.2.1 (mid.cpu.regs 8) (mid.cpu.regs 22)
  rw [computed.2.2.1] at rep
  exact ⟨_, ran, rfl, rep, mid, computed, rfl, rfl⟩

end LeanKey.Machine.WriteLane

#print axioms LeanKey.Machine.WriteLane.run
#print axioms LeanKey.Machine.WriteLane.advance
