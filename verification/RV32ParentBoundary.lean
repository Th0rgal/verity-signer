import verification.RV32ParentPartial
import verification.RV32ChainBoundary

set_option autoImplicit false

namespace LeanKey.Machine.ParentBoundary

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def result (live : Frame.Regs) (data : RV32Memory.Bytes) : Machine :=
  let first := LoopInFirst.registers live data
  let saved := LoopInFirst.saved live data
  let next := LoopInMiddle.prefixFourRegs first saved
  let mem := LoopInMiddle.afterThird first saved
  ⟨⟨0x6006479c, ParentPartial.registers next mem⟩, ParentPartial.saved next mem⟩

theorem read {fetch : Fetch} (first : LoopInFirst.Code fetch) (middle : LoopInMiddle.Code fetch)
    (tail : LoopZero.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (access : LoopZero.Access allowed (live 2))
    (apart : LaneSweep.Apart (live 2)) (zero : live 8 = 0) (start : live 10 = 72)
    (base : live 18 = Wipe.base + 764) (offset : live 21 = 764) (len : live 22 = 76) (index : live 23 = 64)
    (size : RV32Word.load data (live 2 + 120) = 76) :
    RV32Memory.run fetch allowed 94 ⟨⟨0x600649e8, live⟩, data⟩ = some (result live data) ∧
      LoopOutside.RawFor ShortAbsorb.Profile.parent.src (live 2) 9 input (result live data) ∧
      LoopFrame.Kept (live 2) data (result live data).data := by
  obtain ⟨_, _, can0, byte0⟩ := RegionValue.read permits rep ShortAbsorb.Profile.parent.src (index := 72) rfl (by decide)
  obtain ⟨_, _, can1, byte1⟩ := RegionValue.read permits rep ShortAbsorb.Profile.parent.src (index := 73) rfl (by decide)
  obtain ⟨_, _, can2, byte2⟩ := RegionValue.read permits rep ShortAbsorb.Profile.parent.src (index := 74) rfl (by decide)
  obtain ⟨_, _, can3, byte3⟩ := RegionValue.read permits rep ShortAbsorb.Profile.parent.src (index := 75) rfl (by decide)
  have two := LoopInFirst.run first runtime allowed live data zero len (by rw [start, index]; rfl)
    (by rw [index]; decide) (by rw [index]; decide) (by rw [offset]; decide) (by rw [offset]; decide)
    (by rw [base]; exact can0) (by rw [base]; exact can1) access.1
  rw [ite_eq_left (by rw [index]; decide : live 23 + 10 < 76)] at two
  let regs := LoopInFirst.registers live data
  let saved := LoopInFirst.saved live data
  have sp : regs 2 = live 2 := rfl
  have four := LoopInMiddle.prefixFour middle.1 middle.2.1 runtime regs saved allowed rfl len index
    (by change (live 21 + 10) >>> 16 = 0; rw [offset]; decide)
    (by change (live 21 + 11) >>> 16 = 0; rw [offset]; decide)
    (by change allowed (live 18 + 10) = true; rw [base]; exact can2)
    (by change allowed (live 18 + 11) = true; rw [base]; exact can3) access.2.1 access.2.2.1
  have rest := ParentPartial.run tail allowed (LoopInMiddle.prefixFourRegs regs saved)
    (LoopInMiddle.afterThird regs saved) access index len (by
      change RV32Word.load _ (live 2 + 120) = 76
      simp (disch := decide +kernel) only [LoopInMiddle.afterThird, LoopInMiddle.afterSecond, sp,
        saved, LoopInFirst.saved, XorFrame.load_other, size])
  have prefixRun := (RV32Memory.run_append two 38).trans four
  refine ⟨(RV32Memory.run_append prefixRun 18).trans rest, ⟨rfl, ?_, rfl, ?_⟩, ?_⟩
  · intro pos fits
    simp (disch := decide) [result, ParentPartial.saved, LoopInMiddle.afterThird, LoopInMiddle.afterSecond,
      LoopInMiddle.prefixFourRegs, LoopInMiddle.thirdRegs, LoopInMiddle.secondRegs, LoopInFirst.registers,
      LoopInFirst.saved, LaneSweep.unchanged apart _ (Frame.arena_bound pos fits), rep pos fits]
  · have load2 : saved (live 18 + 10) = data (live 18 + 10) := by
      rw [base]; exact LaneSweep.unchanged apart (by decide) (by decide) _ _
    have load3 : LoopInMiddle.afterSecond regs saved (live 18 + 11) = data (live 18 + 11) := by
      change RV32Word.store saved (live 2 + 68) _ (live 18 + 11) = _
      rw [base, LaneSweep.unchanged apart (by decide) (by decide)]
      exact LaneSweep.unchanged apart (by decide) (by decide) _ _
    have empty (pos : UInt32) (out : ¬ 8 * 9 + pos < ShortAbsorb.Profile.parent.src.len) :
        rdz input ShortAbsorb.Profile.parent.src (8 * 9 + pos) = 0 := by rw [rdz, dite_eq_right out]
    have raw0 : data (live 18 + 8) = rdz input ShortAbsorb.Profile.parent.src (8 * 9 + 0) := by rw [base]; exact byte0
    have raw1 : data (live 18 + 9) = rdz input ShortAbsorb.Profile.parent.src (8 * 9 + 1) := by rw [base]; exact byte1
    have raw2 : saved (live 18 + 10) = rdz input ShortAbsorb.Profile.parent.src (8 * 9 + 2) := by
      rw [load2, base]; exact byte2
    have raw3 : LoopInMiddle.afterSecond regs saved (live 18 + 11) =
        rdz input ShortAbsorb.Profile.parent.src (8 * 9 + 3) := by rw [load3, base]; exact byte3
    have stack : LoopInFirst.registers live data 2 = live 2 := rfl
    have addr : LoopInFirst.registers live data 18 = live 18 := rfl
    have top (mem) : LoopInMiddle.prefixFourRegs (LoopInFirst.registers live data) mem 2 = live 2 := rfl
    have firstByte (mem) : LoopInMiddle.prefixFourRegs (LoopInFirst.registers live data) mem 24 =
        (data (live 18 + 8)).toUInt32 := rfl
    simp (disch := decide +kernel) only [result, ParentPartial.saved, top, firstByte,
      LoopInMiddle.afterThird, LoopInMiddle.afterSecond, stack, addr, LoopInFirst.saved,
      XorFrame.load_other, RV32Word.load_store, empty]
    exact ⟨congrArg UInt8.toUInt32 raw0, congrArg UInt8.toUInt32 raw1, congrArg UInt8.toUInt32 raw2,
      congrArg UInt8.toUInt32 raw3, rfl, rfl, rfl, rfl⟩
  · intro slot lo hi
    simp (disch := decide) [result, ParentPartial.saved, LoopInMiddle.afterThird, LoopInMiddle.afterSecond,
      LoopInMiddle.prefixFourRegs, LoopInMiddle.thirdRegs, LoopInMiddle.secondRegs, LoopInFirst.registers,
      LoopInFirst.saved, XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi _)]

theorem live {top : UInt32} {input : Buf} {mid : Machine}
    (ready : LoopRead.Ready .parent top 9 input mid) :
    LoopLive.Live .parent top 9 input (result mid.cpu.regs mid.data) := by
  obtain ⟨_, regs, _⟩ := LoopRead.live ready
  obtain ⟨s96, s92, s88, s84, s80, s100, s104, s108, s112, s116, s120, s44, s48, s52, s76⟩ :=
    LoopLive.slots ready
  constructor <;> simp (disch := decide +kernel) [result, ParentPartial.registers, ParentPartial.saved,
    LoopInMiddle.afterThird, LoopInMiddle.afterSecond, LoopInMiddle.prefixFourRegs, LoopInMiddle.thirdRegs,
    LoopInMiddle.secondRegs, LoopInFirst.registers, LoopInFirst.saved, LoopXorValue.StateBytes,
    regs.x2, regs.x18, regs.x19, regs.x20, regs.x21, regs.x26, regs.x27, XorFrame.load_other, *]

end LeanKey.Machine.ParentBoundary

#print axioms LeanKey.Machine.ParentBoundary.read
#print axioms LeanKey.Machine.ParentBoundary.live
