import verification.RV32FullBlocks

set_option autoImplicit false

namespace LeanKey.Machine.ResidualZero

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

theorem outside {lane : UInt32} (active : lane < 17) (positive : 0 < lane)
    {buf : Buf} {regs : Frame.Regs} {data : RV32Memory.Bytes}
    (live : FullLive.Registers .residual lane buf regs) (slots : FullLive.Slots .residual lane buf data) :
    LoopZero.OutOfRange regs data := by
  have beyond (offset : UInt32) (small : offset < 8) :
      ¬ FullEntry.position .residual lane + (8 + offset) < LeafFinal.src.len := by
    rw [FullEntry.position, UInt32.add_assoc, LoopRegion.index, Phase.offset]
    change lane.toNat < 17 at active
    change 0 < lane.toNat at positive
    change offset.toNat < 8 at small
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_mul]
    change ¬ (680 + (8 * lane.toNat % 4294967296 + offset.toNat) % 4294967296) % 4294967296 < 688
    omega
  simp (disch := decide +kernel) only [LoopZero.OutOfRange, LoopZero.saved, live.stack,
    XorFrame.load_other, slots.len, live.offset, live.len, live.pos]
  exact ⟨beyond 0 (by decide), beyond 1 (by decide), beyond 2 (by decide), beyond 3 (by decide),
    beyond 4 (by decide), beyond 5 (by decide), beyond 6 (by decide), beyond 7 (by decide)⟩

theorem preserve {lane : UInt32} {buf : Buf} {regs : Frame.Regs} {data : RV32Memory.Bytes}
    (live : FullLive.Registers .residual lane buf regs) (slots : FullLive.Slots .residual lane buf data) :
    FullLive.Slots .residual lane buf (LoopZero.saved regs data) := by
  constructor <;> simp (disch := decide +kernel) only [LoopZero.saved, live.stack, XorFrame.load_other,
    slots.state3, slots.state4, slots.state5, slots.state6, slots.state7, slots.last, slots.count,
    slots.remaining, slots.delta, slots.pos, slots.len, slots.base, slots.tag, slots.flag, slots.start]

theorem run {fetch : Fetch} (header : LoopReadStart.Code fetch) (loads : LoopByte.Layout fetch)
    (gate : LoopReadGate.Code fetch) (zero : LoopZero.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {lane : UInt32} (active : lane < 17) (positive : 0 < lane) {buf : Buf} {mid : Machine}
    (ready : Ready .residual lane buf mid) :
    let read := FullRead.result .residual lane buf mid
    let data := LoopZero.saved read.cpu.regs read.data
    RV32Memory.run fetch LeafSeed.inner 120 mid =
      some ⟨⟨0x6006479c, LoopZero.registers read.cpu.regs read.data⟩, data⟩ ∧
      Frame.Represents data buf ∧ FullLive.Slots .residual lane buf data ∧ LoopFrame.Kept top mid.data data := by
  obtain ⟨prefixRun, rep⟩ := FullRead.run header loads gate runtime active ready
  have live := FullLive.registers ready
  have slots := FullLive.slots ready
  let read := FullRead.result .residual lane buf mid
  have body := LoopZero.run zero LeafSeed.inner read.cpu.regs read.data
    (by rw [live.stack]; unfold LoopZero.Access; decide +kernel) (outside active positive live slots)
  refine ⟨(RV32Memory.run_append prefixRun 32).trans body, ?_, preserve live slots, ?_⟩
  · intro pos fits
    simp (disch := decide) only [LoopZero.saved, live.stack,
      LaneSweep.unchanged apart _ (Frame.arena_bound pos fits), rep pos fits]
  · apply LoopFrame.trans _ (LoopFrame.outside (mid := read) live.stack)
    intro slot lo hi
    simp (disch := decide) only [read, FullRead.result, LoopReadSlots.before_eq, LoopReadStart.saved,
      ready.stack, XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi _)]

end LeanKey.Machine.ResidualZero

#print axioms LeanKey.Machine.ResidualZero.outside
#print axioms LeanKey.Machine.ResidualZero.preserve
#print axioms LeanKey.Machine.ResidualZero.run
