import verification.RV32MoreReads

set_option autoImplicit false

namespace LeanKey.Machine.FiveBytes

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast LaneDispatch MoreReads

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  prior : ThirdRead.Stack allowed regs
  slot : RV32Memory.wordAllowed allowed (sp regs + 8) = true

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  refine ⟨ThirdRead.stack_witness regs top, ?_⟩
  have position : sp regs = 1629486784 := by
    simp [sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp, Address.caller,
      KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  rw [position]; decide +kernel

def Read (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  let byte := fun pos => (inB (state input) KeygenSponge.src 31 true 0 pos).toUInt32
  final.cpu.pc = 0x600642ba ∧ Frame.Represents final.data (state input) ∧
  LanePack.Values final.data (sp regs) (state input) 0 ∧
  final.cpu.regs 24 = byte 0 ∧ final.cpu.regs 19 = byte 1 ∧
  RV32Word.load final.data (sp regs + 12) = byte 2 ∧
  final.cpu.regs 8 = byte 3 ∧ final.cpu.regs 20 = byte 4 ∧
  ∃ mid, ThirdRead.Triple regs data input mid ∧
    final.cpu.regs = fifth (fourth mid.cpu.regs mid.data) mid.data ∧
    final.data = FifthGate.saved (fourth mid.cpu.regs mid.data) mid.data

theorem live {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf}
    {mid : RV32Memory.Machine} (triple : ThirdRead.Triple regs data input mid) :
    mid.cpu.regs 2 = sp regs ∧ mid.cpu.regs 21 = 700 ∧ mid.cpu.regs 22 = 72 ∧
    mid.cpu.regs 25 = 0 ∧ mid.cpu.regs 20 = 3 ∧ mid.cpu.regs 23 = 4 := by
  obtain ⟨_, _, _, _, _, _, prev, pair, last, _⟩ := triple
  obtain ⟨top, src, len, base, _, three, four⟩ := ThirdRead.live pair
  rw [last, ThirdRead.result]
  split <;> exact ⟨top, src, len, base, three, four⟩

theorem dispatch {fetch : Fetch} (first : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (stack : Stack allowed regs) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (gate : InputGate.Code fetch) (second : SecondRead.Code fetch) (third : ThirdRead.Code fetch)
    (more : MoreReads.Code fetch) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        Read regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, mid, ran, decision⟩ := ThirdRead.dispatch first layout allowed permits regs stack.prior
    data input rep ptr gate second third
  rcases decision with ⟨authorized, triple⟩ | denied
  · obtain ⟨top, src, len, base, three, four⟩ := live triple
    have witness := triple
    obtain ⟨pc, arena, values, firstByte, secondByte, thirdByte, _⟩ := triple
    obtain ⟨step, same, stackEq, byte0, byte1, byte3, byte4⟩ := MoreReads.refines more second.reads
      first.block.clear.runtime permits (Or.inl pc) mid.cpu.regs (by rw [top]; exact stack.slot)
      (by rw [top]; exact stack.prior.prior.prior.first.inner.2.2.2.2.2) arena KeygenSponge.src src len
    rw [base, three, four] at step
    rw [base, three] at byte3
    rw [base, four] at byte4
    have old : LanePack.Values (FifthGate.saved (fourth mid.cpu.regs mid.data) mid.data)
        (sp regs) (state input) 0 := by
      simpa (disch := decide +kernel) only [LanePack.Values, FifthGate.saved, stackEq, top,
        XorFrame.load_other] using values
    have word := XorFrame.load_other mid.data (sp regs) 8 12 (fourth mid.cpu.regs mid.data 19)
      (by decide +kernel)
    have stored : RV32Word.load (FifthGate.saved (fourth mid.cpu.regs mid.data) mid.data)
        (sp regs + 12) = (inB (state input) KeygenSponge.src 31 true 0 2).toUInt32 := by
      rw [FifthGate.saved, stackEq, top]; exact word.trans thirdByte
    have pad (pos : UInt32) (small : pos < 5) : inB (state input) KeygenSponge.src 31 true 0 pos =
        rdz (state input) KeygenSponge.src (0 + pos) := by
      have size : pos ≠ KeygenSponge.src.len := UInt32.ne_of_lt (UInt32.lt_trans small (by decide))
      have early : pos ≠ 135 := UInt32.ne_of_lt (UInt32.lt_trans small (by decide))
      simp [inB, size, early]
    exact ⟨_, _, (RV32Memory.run_append ran 35).trans step,
      .inl ⟨authorized, rfl, same, old, byte0.trans firstByte, byte1.trans secondByte, stored,
        byte3.trans (congrArg UInt8.toUInt32 (pad 3 (by decide)).symm),
        byte4.trans (congrArg UInt8.toUInt32 (pad 4 (by decide)).symm), mid, witness, rfl, rfl⟩⟩
  · exact ⟨steps, mid, ran, .inr denied⟩

end LeanKey.Machine.FiveBytes

#print axioms LeanKey.Machine.FiveBytes.stack_witness
#print axioms LeanKey.Machine.FiveBytes.live
#print axioms LeanKey.Machine.FiveBytes.dispatch
