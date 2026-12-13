import verification.RV32LoopBounds
import verification.RV32LoopOutside
import verification.RV32LoopInFirst
import verification.RV32LoopInMiddle
import verification.RV32LoopInLast

set_option autoImplicit false

namespace LeanKey.Machine.LoopInside

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

def result (mid : RV32Memory.Machine) : RV32Memory.Machine :=
  let first := LoopInFirst.registers mid.cpu.regs mid.data
  let firstData := LoopInFirst.saved mid.cpu.regs mid.data
  let second := LoopInMiddle.registers first firstData
  let secondData := LoopInMiddle.saved first firstData
  ⟨⟨0x6006479c, LoopInLast.registers second secondData⟩, secondData⟩

theorem run {profile : ShortAbsorb.Profile} {fetch : Fetch} (first : LoopInFirst.Code fetch) (middle : LoopInMiddle.Code fetch)
    (last : LoopInLast.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs) {lane : UInt32} {input : Buf}
    {mid : RV32Memory.Machine} (ready : LoopRead.Ready profile (sp regs) lane input mid) (early : lane < LoopRegion.full profile) :
    RV32Memory.run fetch allowed 161 mid = some (result mid) := by
  obtain ⟨pc, live, size⟩ := LoopRead.live ready
  obtain ⟨p72, p68, p64, p60, p56, p120, p112, p108⟩ := LoopOutside.access stack
  have safe := LoopBounds.safe permits ready early
  have s0 := safe 0 (by decide)
  have s1 := safe 1 (by decide)
  have s2 := safe 2 (by decide)
  have s3 := safe 3 (by decide)
  have s4 := safe 4 (by decide)
  have s5 := safe 5 (by decide)
  have s6 := safe 6 (by decide)
  have s7 := safe 7 (by decide)
  have a := LoopInFirst.run first runtime allowed mid.cpu.regs mid.data live.x8 live.x22
    (by rw [live.x10, live.x23]) s0.inside s1.inside s0.high s1.high s0.read s1.read
    (by rw [live.x2]; exact p72)
  rw [← pc, ite_eq_left (show mid.cpu.regs 23 + 10 < profile.src.len from s2.inside)] at a
  let reg1 := LoopInFirst.registers mid.cpu.regs mid.data
  let data1 := LoopInFirst.saved mid.cpu.regs mid.data
  have top1 : reg1 2 = sp regs := live.x2
  have b := LoopInMiddle.run middle runtime reg1 data1 allowed rfl live.x22
    s3.inside s4.inside s5.inside s2.high s3.high s4.high s2.read s3.read s4.read
    (by rw [top1]; exact ⟨p68, p64, p60, p56⟩)
  let reg2 := LoopInMiddle.registers reg1 data1
  let data2 := LoopInMiddle.saved reg1 data1
  have top2 : reg2 2 = sp regs := live.x2
  have limit : RV32Word.load data2 (reg2 2 + 120) = profile.src.len := by
    simp (disch := decide +kernel) only [data2, LoopInMiddle.saved, LoopInMiddle.afterThird,
      LoopInMiddle.afterSecond, data1, LoopInFirst.saved, top2, top1, live.x2, XorFrame.load_other, size]
  have c := LoopInLast.run last runtime allowed reg2 data2 rfl limit s6.inside s7.inside
    s5.high s6.high s7.high s5.read s6.read s7.read (by rw [top2]; exact ⟨p120, p112, p108⟩)
  have through := (RV32Memory.run_append a 59).trans b
  exact (RV32Memory.run_append through 64).trans c

theorem raw {profile : ShortAbsorb.Profile} {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile top lane input mid) (apart : LaneSweep.Apart top) (early : lane < LoopRegion.full profile) :
    LoopOutside.RawFor profile.src top lane input (result mid) := by
  obtain ⟨_, live, _⟩ := LoopRead.live ready
  have load (delta : UInt32) (small : delta - 8 < 8) : mid.data (mid.cpu.regs 18 + delta) =
      rdz input profile.src (8 * lane + (delta - 8)) := by
    simpa only [UInt32.add_comm 8 (delta - 8), UInt32.sub_add_cancel] using
      (LoopRegion.load permits ready early small).2.2
  have untouched (delta : UInt32) (small : delta - 8 < 8) {slot : UInt32} (fits : slot ≤ 172) := by
    have same := LoopBounds.unchanged ready apart fits small early
    rw [UInt32.add_comm 8 (delta - 8), UInt32.sub_add_cancel] at same
    exact same
  obtain ⟨_, _, _, rep⟩ := ready
  refine ⟨rfl, ?_, live.x2, ?_⟩
  · intro pos fits
    simp (disch := decide) [result, LoopInMiddle.saved, LoopInMiddle.afterThird,
      LoopInMiddle.afterSecond, LoopInFirst.saved, LoopInFirst.registers, live.x2,
      LaneSweep.unchanged apart _ (Frame.arena_bound pos fits), rep pos fits]
  · simp (disch := decide +kernel) [result, LoopInLast.registers, LoopInMiddle.registers,
      LoopInMiddle.saved, LoopInMiddle.afterThird, LoopInMiddle.afterSecond, LoopInFirst.saved,
      LoopInFirst.registers, live.x2, XorFrame.load_other, RV32Word.load_store,
      untouched, load]

end LeanKey.Machine.LoopInside

#print axioms LeanKey.Machine.LoopInside.run
#print axioms LeanKey.Machine.LoopInside.raw
