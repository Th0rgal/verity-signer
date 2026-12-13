import verification.RV32LoopPartial
import verification.RV32LoopPackValue
import verification.RV32LoopFrame
import verification.RV32ShortAbsorb

set_option autoImplicit false

namespace LeanKey.Machine.ChainBoundary

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def result (live : Frame.Regs) (data : RV32Memory.Bytes) : Machine :=
  let first := LoopInFirst.registers live data
  let saved := LoopInFirst.saved live data
  ⟨⟨0x6006479c, LoopPartial.registers first saved⟩, LoopPartial.saved first saved⟩

theorem read {fetch : Fetch} (first : LoopInFirst.Code fetch) (tail : LoopZero.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input)
    (access : LoopZero.Access allowed (live 2)) (apart : LaneSweep.Apart (live 2))
    (zero : live 8 = 0) (start : live 10 = 56) (base : live 18 = Wipe.base + 748)
    (offset : live 21 = 748) (len : live 22 = 58) (index : live 23 = 48)
    (size : RV32Word.load data (live 2 + 120) = 58) :
    RV32Memory.run fetch allowed 63 ⟨⟨0x600649e8, live⟩, data⟩ = some (result live data) ∧
      LoopOutside.RawFor ShortAbsorb.Profile.chain.src (live 2) 7 input (result live data) ∧
      LoopFrame.Kept (live 2) data (result live data).data := by
  obtain ⟨_, _, can0, byte0⟩ := RegionValue.read permits rep ShortAbsorb.Profile.chain.src (index := 56) rfl (by decide)
  obtain ⟨_, _, can1, byte1⟩ := RegionValue.read permits rep ShortAbsorb.Profile.chain.src (index := 57) rfl (by decide)
  have load0 : data (live 18 + 8) = rdz input ShortAbsorb.Profile.chain.src (8 * 7 + 0) := by rw [base]; exact byte0
  have load1 : data (live 18 + 9) = rdz input ShortAbsorb.Profile.chain.src (8 * 7 + 1) := by rw [base]; exact byte1
  have two := LoopInFirst.run first runtime allowed live data zero len (by rw [start, index]; rfl)
    (by rw [index]; decide) (by rw [index]; decide) (by rw [offset]; decide) (by rw [offset]; decide)
    (by rw [base]; exact can0) (by rw [base]; exact can1) access.1
  rw [ite_eq_right (by rw [index]; decide : ¬ live 23 + 10 < 58)] at two
  have rest := LoopPartial.run tail allowed (LoopInFirst.registers live data) (LoopInFirst.saved live data)
    access index len (by
      change RV32Word.load (LoopInFirst.saved live data) (live 2 + 120) = 58
      rw [LoopInFirst.saved, XorFrame.load_other _ _ _ _ _ (by decide +kernel), size])
  refine ⟨(RV32Memory.run_append two 25).trans rest, ⟨rfl, ?_, rfl, ?_⟩, ?_⟩
  · intro pos fits
    simp (disch := decide) [result, LoopPartial.saved, LoopInFirst.registers, LoopInFirst.saved,
      LaneSweep.unchanged apart _ (Frame.arena_bound pos fits), rep pos fits]
  · have empty (pos : UInt32) (out : ¬ 8 * 7 + pos < ShortAbsorb.Profile.chain.src.len) :
        rdz input ShortAbsorb.Profile.chain.src (8 * 7 + pos) = 0 := by rw [rdz, dite_eq_right out]
    have top : LoopInFirst.registers live data 2 = live 2 := rfl
    have byte : LoopInFirst.registers live data 24 = (rdz input ShortAbsorb.Profile.chain.src (8 * 7 + 0)).toUInt32 :=
      congrArg UInt8.toUInt32 load0
    simp (disch := decide +kernel) only [result, LoopPartial.saved, LoopInFirst.saved,
      top, byte, XorFrame.load_other, RV32Word.load_store, load1, empty]
    exact ⟨trivial, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro slot lo hi
    simp (disch := decide) [result, LoopPartial.saved, LoopInFirst.registers, LoopInFirst.saved,
      XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi _)]

theorem live {top : UInt32} {input : Buf} {mid : Machine}
    (ready : LoopRead.Ready .chain top 7 input mid) :
    LoopLive.Live .chain top 7 input (result mid.cpu.regs mid.data) := by
  obtain ⟨_, regs, _⟩ := LoopRead.live ready
  obtain ⟨s96, s92, s88, s84, s80, s100, s104, s108, s112, s116, s120, s44, s48, s52, s76⟩ :=
    LoopLive.slots ready
  constructor <;> simp (disch := decide +kernel) [result, LoopPartial.registers, LoopPartial.saved,
    LoopInFirst.registers, LoopInFirst.saved, LoopXorValue.StateBytes,
    regs.x2, regs.x18, regs.x19, regs.x20, regs.x21, regs.x26, regs.x27, XorFrame.load_other, *]

end LeanKey.Machine.ChainBoundary

#print axioms LeanKey.Machine.ChainBoundary.read

#print axioms LeanKey.Machine.ChainBoundary.live
