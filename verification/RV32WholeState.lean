import verification.RV32LaneDispatch

set_option autoImplicit false

namespace LeanKey.Machine.WholeState

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast _root_.Spec.Fast

structure Code (fetch : Fetch) : Prop where
  frame : Loaded fetch XorFrame.entry XorFrame.header
  setup : Loaded fetch XorSetup.entry XorSetup.image
  index : Loaded fetch XorIndex.entry XorIndex.image
  first : LaneLoad.Code fetch 0x6006413e 10 96 60
  sweep : LaneSweep.Layout fetch

theorem Code.ofFirst {fetch : Fetch} (code : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch) :
    Code fetch := ⟨code.frame, code.setup, code.index, code.loads.1, layout⟩

def firstRegs (regs : Frame.Regs) (buf : Buf) :=
  LaneLoad.result (XorIndex.indexed (XorSetup.ready (XorFrame.pushed regs))) (at_ buf 0)

def firstData (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  LaneLoad.saved (FirstLane.spilled regs data) (XorFrame.sp regs) 96 60 Wipe.base

def registers (regs : Frame.Regs) (buf : Buf) :=
  LaneSweep.registers (LaneDispatch.bytes buf 0) (LaneSweep.masked (firstRegs regs buf))
    0x6006414a LaneSweep.parts

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) (buf : Buf) :=
  LaneSweep.parts.foldl (LaneSweep.write (XorFrame.sp regs) 0 (LaneDispatch.bytes buf 0))
    (firstData regs data)

private theorem firstReady (regs : Frame.Regs) (buf : Buf) (lane : regs 16 = 0) :
    LaneSweep.Ready (firstRegs regs buf) (XorFrame.sp regs) 0 := by
  simp [LaneSweep.Ready, firstRegs, LaneLoad.result, XorIndex.indexed, XorSetup.ready, XorFrame.pushed, lane]

theorem first {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (buf : Buf) (rep : Frame.Represents data buf) (base : regs 15 = Wipe.base) (lane : regs 16 = 0)
    (space : FirstLane.Space allowed regs) :
    RV32Memory.run fetch allowed 40 ⟨⟨0x600640ee, regs⟩, data⟩ =
      some ⟨⟨0x60064146, firstRegs regs buf⟩, firstData regs data⟩ ∧
    Frame.Represents (firstData regs data) buf ∧
    LaneSweep.Ready (firstRegs regs buf) (XorFrame.sp regs) 0 ∧
    RV32Word.load (firstData regs data) (XorFrame.sp regs + 60) = (at_ buf 0).toUInt32 := by
  let indexed := XorIndex.indexed (XorSetup.ready (XorFrame.pushed regs))
  have sp : indexed 2 = XorFrame.sp regs := rfl
  have addr : indexed 10 = Wipe.base := by
    simp [indexed, XorIndex.indexed, XorSetup.ready, XorFrame.pushed, lane]
  have entered := XorFrame.enter code.frame regs data allowed space.1
  have setup := XorSetup.run code.setup runtime (XorFrame.pushed regs) (XorFrame.saved regs data) allowed
    (by change regs 16 ≤ 16; rw [lane]; decide) base space.2.1 space.2.2.1
  have pushed := (RV32Memory.run_append entered 21).trans setup
  have start := (RV32Memory.run_append pushed 2).trans
    (lift_run (XorIndex.run code.index _) allowed _)
  have spillRep := FirstLane.preserved space data buf rep
  have byte : FirstLane.spilled regs data Wipe.base = at_ buf 0 := spillRep 0 (by decide)
  have apart := space.2.2.2.2.2
  have step := LaneLoad.run code.first indexed (FirstLane.spilled regs data) allowed (by decide)
    (by rw [addr]; exact permits _ (by decide) (by decide)) (by rw [sp]; exact space.2.2.2.1)
    (by rw [sp]; exact space.2.2.2.2.1) (by rw [sp, addr]; exact LaneSweep.apart_byte apart (by decide) (by decide))
  rw [sp, addr, byte] at step
  refine ⟨(RV32Memory.run_append start 3).trans step, ?_, ?_, ?_⟩
  · intro pos inside
    have low := Frame.arena_bound pos inside
    rw [firstData, LaneLoad.saved, LaneSweep.unchanged apart (by decide) low,
      LaneSweep.unchanged apart (by decide) low, spillRep pos inside]
  · exact firstReady regs buf lane
  · rw [firstData, LaneLoad.saved, RV32Word.load_store, byte]

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (buf : Buf) (rep : Frame.Represents data buf) (base : regs 15 = Wipe.base) (lane : regs 16 = 0)
    (space : FirstLane.Space allowed regs)
    (safe : ∀ part ∈ LaneSweep.parts, LaneSweep.Safe allowed (XorFrame.sp regs) part) :
    RV32Memory.run fetch allowed 135 ⟨⟨0x600640ee, regs⟩, data⟩ =
      some ⟨⟨0x60064212, registers regs buf⟩, saved regs data buf⟩ ∧
    Frame.Represents (saved regs data buf) buf ∧
    LanePack.Values (saved regs data buf) (XorFrame.sp regs) buf 0 ∧
    LaneDispatch.packed (saved regs data buf) (XorFrame.sp regs) = ld buf 0 (by decide) := by
  obtain ⟨start, represented, ready, slot⟩ := first code runtime permits regs data buf rep base lane space
  obtain ⟨sweep, finalRep, values, packed⟩ := LaneDispatch.refines code.sweep runtime permits
    space.2.2.2.2.2 safe buf represented 0 (by decide) ready slot
  exact ⟨(RV32Memory.run_append start 95).trans sweep, finalRep, values, packed⟩

end LeanKey.Machine.WholeState

#print axioms LeanKey.Machine.WholeState.first
#print axioms LeanKey.Machine.WholeState.run
