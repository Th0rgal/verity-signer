import verification.RV32LoopInside
import verification.RV32LoopXorValue

set_option autoImplicit false

namespace LeanKey.Machine.LoopLive

open LeanNative LeanKey.Fast

structure Live (profile : ShortAbsorb.Profile) (top lane : UInt32) (input : Buf) (final : RV32Memory.Machine) : Prop where
  x8 : final.cpu.regs 8 = 0
  x27 : final.cpu.regs 27 = 8 * (lane - 1) - profile.src.len
  x20 : final.cpu.regs 20 = 120 - 8 * (lane - 1)
  slot48 : RV32Word.load final.data (top + 48) = profile.tag.toUInt32
  state : LoopXorValue.StateBytes final.cpu.regs
    (fun offset => RV32Word.load final.data (top + offset)) input lane
  x19 : final.cpu.regs 19 = LoopWindow.lastAddr lane
  slot104 : RV32Word.load final.data (top + 104) = lane - 17
  x18 : final.cpu.regs 18 = Wipe.base + (700 + 8 * (lane - 1))
  x21 : final.cpu.regs 21 = 700 + 8 * (lane - 1)
  slot44 : RV32Word.load final.data (top + 44) = Wipe.base
  slot52 : RV32Word.load final.data (top + 52) = 1
  slot76 : RV32Word.load final.data (top + 76) = 0
  slot100 : RV32Word.load final.data (top + 100) = LoopWindow.lastAddr lane
  slot116 : RV32Word.load final.data (top + 116) = 8 * (lane - 1)
  slot120 : RV32Word.load final.data (top + 120) = profile.src.len

theorem slots {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile top lane input mid) :
    let word := fun off => RV32Word.load mid.data (top + off)
    let byte := fun i => (LaneDispatch.bytes input lane i).toUInt32
    let prior := 8 * (lane - 1)
    word 96 = byte 3 ∧ word 92 = byte 4 ∧ word 88 = byte 5 ∧ word 84 = byte 6 ∧ word 80 = byte 7 ∧
    word 100 = LoopWindow.lastAddr lane ∧ word 104 = lane - 17 ∧ word 108 = 120 - prior ∧
    word 112 = prior - profile.src.len ∧ word 116 = prior ∧ word 120 = profile.src.len ∧ word 44 = Wipe.base ∧
    word 48 = profile.tag.toUInt32 ∧ word 52 = 1 ∧ word 76 = 0 := by
  obtain ⟨entry, header, rfl, _⟩ := ready
  exact LoopReadSlots.slots header

theorem inside {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile top lane input mid) :
    Live profile top lane input (LoopInside.result mid) := by
  obtain ⟨_, regs, _⟩ := LoopRead.live ready
  obtain ⟨s96, s92, s88, s84, s80, s100, s104, s108, s112, s116, s120, s44, s48, s52, s76⟩ :=
    slots ready
  constructor <;> simp (disch := decide +kernel) [LoopInside.result, LoopInLast.registers,
    LoopInMiddle.registers, LoopInMiddle.saved, LoopInMiddle.afterThird, LoopInMiddle.afterSecond,
    LoopInFirst.registers, LoopInFirst.saved, LoopXorValue.StateBytes,
    regs.x2, regs.x18, regs.x19, regs.x20, regs.x21, regs.x26, regs.x27,
    XorFrame.load_other, *]

theorem outside {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile top lane input mid) :
    Live profile top lane input ⟨⟨0x6006479c, LoopZero.registers mid.cpu.regs mid.data⟩,
      LoopZero.saved mid.cpu.regs mid.data⟩ := by
  obtain ⟨_, regs, _⟩ := LoopRead.live ready
  obtain ⟨s96, s92, s88, s84, s80, s100, s104, s108, s112, s116, s120, s44, s48, s52, s76⟩ :=
    slots ready
  constructor <;> simp (disch := decide +kernel) [LoopZero.registers, LoopZero.saved, LoopXorValue.StateBytes,
    regs.x2, regs.x8, regs.x18, regs.x19, regs.x20, regs.x21, regs.x26, regs.x27,
    XorFrame.load_other, *]

end LeanKey.Machine.LoopLive

#print axioms LeanKey.Machine.LoopLive.inside
#print axioms LeanKey.Machine.LoopLive.outside
