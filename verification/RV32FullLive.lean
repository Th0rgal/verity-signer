import verification.RV32FullBounds

set_option autoImplicit false

namespace LeanKey.Machine.FullLive

open LeanNative LeanNative.RV32Memory LeanKey.Fast FullEntry

structure Slots (block : Phase) (lane : UInt32) (buf : Buf) (data : RV32Memory.Bytes) : Prop where
  state3 : RV32Word.load data (top + 96) = (LaneDispatch.bytes buf lane 3).toUInt32
  state4 : RV32Word.load data (top + 92) = (LaneDispatch.bytes buf lane 4).toUInt32
  state5 : RV32Word.load data (top + 88) = (LaneDispatch.bytes buf lane 5).toUInt32
  state6 : RV32Word.load data (top + 84) = (LaneDispatch.bytes buf lane 6).toUInt32
  state7 : RV32Word.load data (top + 80) = (LaneDispatch.bytes buf lane 7).toUInt32
  last : RV32Word.load data (top + 100) = LoopWindow.lastAddr lane
  count : RV32Word.load data (top + 104) = lane - 17
  remaining : RV32Word.load data (top + 108) = 120 - 8 * (lane - 1)
  delta : RV32Word.load data (top + 112) = FullEntry.position block lane - LeafFinal.src.len
  pos : RV32Word.load data (top + 116) = FullEntry.position block lane
  len : RV32Word.load data (top + 120) = LeafFinal.src.len
  base : RV32Word.load data (top + 44) = Wipe.base
  tag : RV32Word.load data (top + 48) = 1
  flag : RV32Word.load data (top + 52) = block.flag
  start : RV32Word.load data (top + 76) = 0

theorem slots {block : Phase} {lane : UInt32} {buf : Buf} {mid : Machine}
    (ready : Ready block lane buf mid) : Slots block lane buf (FullRead.result block lane buf mid).data := by
  constructor <;> simp (disch := decide +kernel) only [FullRead.result, LoopReadSlots.before_eq,
    LoopReadStart.saved, ready.stack, XorFrame.load_other, RV32Word.load_store, ready.ptr, ready.count,
    ready.remaining, ready.delta, ready.size, ready.base, ready.tag, ready.flag, ready.start]

theorem spills {block : Phase} {lane : UInt32} {buf : Buf} {data : RV32Memory.Bytes}
    (saved : Slots block lane buf data) (first second third : UInt32) :
    Slots block lane buf (RV32Word.store (RV32Word.store (RV32Word.store data (top + 72) first)
      (top + 68) second) (top + 64) third) := by
  constructor <;> simp (disch := decide +kernel) only [XorFrame.load_other, saved.state3, saved.state4,
    saved.state5, saved.state6, saved.state7, saved.last, saved.count, saved.remaining, saved.delta,
    saved.pos, saved.len, saved.base, saved.tag, saved.flag, saved.start]

structure Registers (block : Phase) (lane : UInt32) (buf : Buf) (regs : Frame.Regs) : Prop where
  stack : regs 2 = top
  zero : regs 8 = 0
  offset : regs 10 = FullEntry.position block lane + 8
  ptr : regs 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)
  last : regs 19 = LoopWindow.lastAddr lane
  state0 : regs 20 = (LaneDispatch.bytes buf lane 0).toUInt32
  src : regs 21 = LeafFinal.src.off + FullEntry.position block lane
  len : regs 22 = LeafFinal.src.len
  pos : regs 23 = FullEntry.position block lane
  state2 : regs 26 = (LaneDispatch.bytes buf lane 2).toUInt32
  state1 : regs 27 = (LaneDispatch.bytes buf lane 1).toUInt32

theorem registers {block : Phase} {lane : UInt32} {buf : Buf} {mid : Machine}
    (ready : Ready block lane buf mid) : Registers block lane buf (FullRead.result block lane buf mid).cpu.regs := by
  have zero : RV32Word.load mid.data (mid.cpu.regs 2 + 76) = 0 := by rw [ready.stack, ready.start]
  refine ⟨ready.stack, zero, ?_, ready.source, ?_, rfl, ready.index, ready.len, ?_, rfl, rfl⟩
  · change RV32Word.load mid.data (mid.cpu.regs 2 + 76) + mid.cpu.regs 25 + 8 = _
    rw [zero, UInt32.zero_add, ready.pos]
  · change mid.cpu.regs 9 + RV32Word.load mid.data (mid.cpu.regs 2 + 76) = _
    rw [zero, UInt32.add_zero, ready.ptr]
  · change RV32Word.load mid.data (mid.cpu.regs 2 + 76) + mid.cpu.regs 25 = _
    rw [zero, UInt32.zero_add, ready.pos]

end LeanKey.Machine.FullLive

#print axioms LeanKey.Machine.FullLive.slots
#print axioms LeanKey.Machine.FullLive.spills
#print axioms LeanKey.Machine.FullLive.registers
