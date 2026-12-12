import verification.RV32InputOffsets
import verification.RV32SixthGate
import verification.RV32SixthLoad

set_option autoImplicit false

namespace LeanKey.Machine.SixthRead

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch MoreReads

def Restore (fetch : Fetch) := fetchInst fetch 0x6006440a = none ∧
  RV32Memory.storeAt fetch 0x6006440a = none ∧
  RV32Memory.stackAt fetch 0x6006440a = some ⟨false, 25, 116⟩

structure Code (fetch : Fetch) : Prop where
  gate : SixthGate.Code fetch
  load : SixthLoad.Code fetch
  restore : Restore fetch

def restored (regs : Frame.Regs) (data : RV32Memory.Bytes) : Frame.Regs := fun reg =>
  if reg = 25 then RV32Word.load data (regs 2 + 116) else regs reg

theorem pop {fetch : Fetch} (code : Restore fetch) (allowed : RV32Memory.Writable)
    (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : RV32Memory.wordAllowed allowed (regs 2 + 116) = true) :
    RV32Memory.run fetch allowed 1 ⟨⟨0x6006440a, regs⟩, data⟩ = some
      ⟨⟨0x6006440c, restored regs data⟩, data⟩ := by
  rw [RV32Memory.stack_next ⟨false, 25, 116⟩]
  case notReg => exact code.1
  case notByte => exact code.2.1
  case decoded => exact code.2.2
  case permitted => exact access
  simp [RV32Memory.run, RV32Memory.stackExec, RV32Memory.StackOp.address, State.read, State.write]
  funext reg
  by_cases zero : reg = 0 <;> simp [restored, zero]

def result (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  let output := SixthGate.saved regs data
  restored (SixthLoad.registers (SixthGate.registers regs data) output) output

theorem refines {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) (regs : Frame.Regs)
    (access : SixthGate.Access allowed (regs 2)) (apart : LaneSweep.Apart (regs 2))
    {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (region : Region) (off : regs 21 = region.off) (len : regs 22 = region.len)
    (inside : RV32Word.load data (regs 2 + 108) + RV32Word.load data (regs 2 + 116) < region.len) :
    let output := SixthGate.saved regs data
    let pos := RV32Word.load data (regs 2 + 108) + RV32Word.load data (regs 2 + 116)
    RV32Memory.run fetch allowed 22 ⟨⟨0x600642ba, regs⟩, data⟩ = some
      ⟨⟨0x6006440c, result regs data⟩, output⟩ ∧ Frame.Represents output input ∧
      result regs data 9 = (rdz input region pos).toUInt32 ∧
      result regs data 25 = RV32Word.load data (regs 2 + 116) := by
  have start := SixthGate.run code.gate allowed regs data access
  rw [len, ite_eq_left inside] at start
  have same : Frame.Represents (SixthGate.saved regs data) input := by
    intro addr fits
    rw [SixthGate.saved, LaneSweep.unchanged apart (by decide) (Frame.arena_bound addr fits),
      rep addr fits]
  let mid := SixthGate.registers regs data
  let output := SixthGate.saved regs data
  have valid : mid 19 < region.len := inside
  have src : mid 21 = region.off := off
  obtain ⟨_, bound, readable, value⟩ := RegionValue.read permits same region src valid
  have load := SixthLoad.run code.load runtime mid output allowed bound readable
  have ran := (RV32Memory.run_append start 16).trans load
  have last := pop code.restore allowed (SixthLoad.registers mid output) output access.1
  refine ⟨(RV32Memory.run_append ran 1).trans last, same, congrArg UInt8.toUInt32 value, ?_⟩
  exact XorFrame.load_other data (regs 2) 20 116 (regs 21) (by decide +kernel)

theorem second_slot {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf}
    {final : RV32Memory.Machine} (read : FiveBytes.Read regs data input final) :
    RV32Word.load final.data (sp regs + 8) = (inB (state input) KeygenSponge.src 31 true 0 1).toUInt32 := by
  obtain ⟨_, _, _, _, _, _, _, _, mid, triple, _, saved⟩ := read
  have top := (FiveBytes.live triple).1
  have stack : fourth mid.cpu.regs mid.data 2 = sp regs :=
    (OptionalRead.kept (FourthGate.registers mid.cpu.regs) mid.data 0x600643a8 18 9 8 2 (by decide)).trans top
  rw [saved, FifthGate.saved, stack, RV32Word.load_store]
  exact (OptionalRead.kept (FourthGate.registers mid.cpu.regs) mid.data 0x600643a8 18 9 8 19
    (by decide)).trans triple.2.2.2.2.1

open LeanKey.Upstream _root_.Spec.Fast

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  prior : FiveBytes.Stack allowed regs
  access : SixthGate.Access allowed (sp regs)

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  refine ⟨FiveBytes.stack_witness regs top, ?_⟩
  have position : sp regs = 1629486784 := by
    simp [sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp, Address.caller,
      KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  rw [position]; unfold SixthGate.Access; decide +kernel

def Read (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  let byte := fun pos => (inB (state input) KeygenSponge.src 31 true 0 pos).toUInt32
  let slot := fun pos => RV32Word.load final.data (sp regs + pos)
  final.cpu.pc = 0x6006440c ∧ Frame.Represents final.data (state input) ∧
  LanePack.Values final.data (sp regs) (state input) 0 ∧
  final.cpu.regs 21 = byte 0 ∧ slot 8 = byte 1 ∧ slot 12 = byte 2 ∧
  final.cpu.regs 8 = byte 3 ∧ final.cpu.regs 20 = byte 4 ∧ final.cpu.regs 9 = byte 5 ∧
  final.cpu.regs 2 = sp regs ∧ final.cpu.regs 25 = 0 ∧ slot 20 = 700 ∧
  InputOffsets.Saved final.data (sp regs) ∧
  ∃ mid, FiveBytes.Read regs data input mid ∧ final.cpu.regs = result mid.cpu.regs mid.data ∧
    final.data = SixthGate.saved mid.cpu.regs mid.data

theorem dispatch {fetch : Fetch} (first : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (stack : Stack allowed regs) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (gate : InputGate.Code fetch) (second : SecondRead.Code fetch) (third : ThirdRead.Code fetch)
    (more : MoreReads.Code fetch) (code : Code fetch) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        Read regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, mid, ran, decision⟩ := FiveBytes.dispatch first layout allowed permits regs stack.prior
    data input rep ptr gate second third more
  rcases decision with ⟨authorized, read⟩ | denied
  · have witness := read
    have byte1 := second_slot read
    obtain ⟨saved, top, src, len⟩ := InputOffsets.fifth_read read
    obtain ⟨pc, arena, values, byte0, _, byte2, byte3, byte4, _⟩ := read
    have pos : RV32Word.load mid.data (mid.cpu.regs 2 + 108) +
        RV32Word.load mid.data (mid.cpu.regs 2 + 116) = 5 := by
      rw [top, saved.1.1, saved.2.1]; rfl
    obtain ⟨step, same, value, base⟩ := refines code first.block.clear.runtime permits mid.cpu.regs
      (by rw [top]; exact stack.access) (by rw [top]; exact stack.prior.prior.prior.prior.first.inner.2.2.2.2.2)
      arena KeygenSponge.src src len (by rw [pos]; decide)
    rw [← pc] at step
    rw [pos] at value
    rw [top, saved.2.1] at base
    have pad : inB (state input) KeygenSponge.src 31 true 0 5 = rdz (state input) KeygenSponge.src 5 := by
      simp [inB, show KeygenSponge.src.len = 72 from rfl]
    rw [← pad] at value
    refine ⟨_, _, (RV32Memory.run_append ran 22).trans step, .inl ⟨authorized,
      rfl, same, ?_, byte0, ?_, ?_, byte3, byte4, value, top, base, ?_, ?_, mid, witness, rfl, rfl⟩⟩
    · simpa (disch := decide +kernel) only [LanePack.Values, SixthGate.saved, top, XorFrame.load_other]
        using values
    · simpa (disch := decide +kernel) only [SixthGate.saved, top, XorFrame.load_other] using byte1
    · simpa (disch := decide +kernel) only [SixthGate.saved, top, XorFrame.load_other] using byte2
    · simp only [SixthGate.saved, top, RV32Word.load_store, src]
    · simpa (disch := decide +kernel) only [InputOffsets.Saved, InputOffsets.Positions,
        SixthGate.saved, top, XorFrame.load_other] using saved
  · exact ⟨steps, mid, ran, .inr denied⟩

end LeanKey.Machine.SixthRead

#print axioms LeanKey.Machine.SixthRead.pop
#print axioms LeanKey.Machine.SixthRead.refines
#print axioms LeanKey.Machine.SixthRead.second_slot
#print axioms LeanKey.Machine.SixthRead.stack_witness
#print axioms LeanKey.Machine.SixthRead.dispatch
