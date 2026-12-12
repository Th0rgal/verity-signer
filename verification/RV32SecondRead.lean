import verification.RV32InputDispatch
import verification.RV32SecondGate

set_option autoImplicit false

namespace LeanKey.Machine.SecondRead

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast LaneDispatch

structure Code (fetch : Fetch) : Prop where
  gates : SecondGate.Code fetch 0x6006424a ∧ SecondGate.Code fetch 0x6006436a
  clear : fetchInst fetch 0x60064250 = some (.li 19 0)
  reads : RegionRead.Layout fetch

def path (pos len : UInt32) : Nat × UInt32 :=
  if pos < len then (17, 0x60064396) else (3, 0x60064252)

def result (regs : Frame.Regs) (data : RV32Memory.Bytes) : Frame.Regs :=
  if regs 18 + regs 25 < regs 22 then
    RegionRead.registers (SecondGate.registers regs) data 0x60064370 18 8 19
  else fun reg => if reg = 19 then 0 else SecondGate.registers regs reg

theorem refines {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {pc : UInt32}
    (start : pc = 0x6006424a ∨ pc = 0x6006436a) (regs : Frame.Regs)
    {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (region : Region) (off : regs 21 = region.off) (len : regs 22 = region.len) :
    let pos := regs 25 + regs 18
    let route := path pos region.len
    RV32Memory.run fetch allowed route.1 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨route.2, result regs data⟩, data⟩ ∧ result regs data 24 = regs 24 ∧
      result regs data 19 = (rdz input region pos).toUInt32 := by
  have gate : SecondGate.Code fetch pc := by
    rcases start with rfl | rfl
    · exact code.gates.1
    · exact code.gates.2
  have next := SecondGate.run gate allowed regs data
  have pos : SecondGate.registers regs 18 = regs 25 + regs 18 := UInt32.add_comm _ _
  rw [len, UInt32.add_comm (regs 18)] at next
  dsimp only [path, result]
  rw [len, UInt32.add_comm (regs 18)]
  split
  · next inside =>
      rw [ite_eq_left inside] at next
      obtain ⟨ran, value⟩ := RegionValue.refines code.reads.2.1 runtime permits
        (SecondGate.registers regs) rep region off (by rw [pos]; exact inside)
      rw [pos] at value
      exact ⟨(RV32Memory.run_append next 15).trans ran, rfl, value⟩
  · next outside =>
      rw [ite_eq_right outside] at next
      refine ⟨?_, rfl, by rw [rdz, dite_eq_right outside]; rfl⟩
      rw [RV32Memory.run_append next 1, RV32Memory.reg_next _ code.clear]
      simp [RV32Memory.run, execute, State.write]
      funext reg
      by_cases zero : reg = 0 <;> simp [zero]

theorem lane {fetch : Fetch} (first : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (gate : InputGate.Code fetch) (clear : fetchInst fetch 0x60064368 = some (.li 24 0))
    (code : Code fetch) (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (rep : Frame.Represents data input) (index : UInt32) (active : index < 17)
    (ready : LaneSweep.Ready regs 1629486784 index) (region : Region)
    (off : regs 21 = region.off) (len : regs 22 = region.len) (fin : regs 18 = 1) :
    let pos := regs 25 + offset index
    let start := InputDispatch.path pos region.len
    let next := path (pos + 1) region.len
    ∃ final, RV32Memory.run fetch Frame.sampleRam (start.1 + next.1)
        ⟨⟨XorIndex.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = next.2 ∧ Frame.Represents final.data input ∧
      packed final.data 1629486784 = ld input index (UInt32.lt_trans active (by decide)) ∧
      final.cpu.regs 24 = (rdz input region pos).toUInt32 ∧
      final.cpu.regs 19 = (rdz input region (pos + 1)).toUInt32 := by
  obtain ⟨mid, ran, pc, same, word, byte, src, size, base, one⟩ := InputDispatch.lane first layout
    gate code.reads.1 clear regs data input rep index active ready region off len fin
  have entry : mid.cpu.pc = 0x6006424a ∨ mid.cpu.pc = 0x6006436a := by
    rw [pc, InputDispatch.path]; split <;> simp
  obtain ⟨step, kept, value⟩ := refines code first.block.clear.runtime Frame.stack_witness.2.2.1
    entry mid.cpu.regs same region src size
  have pos : mid.cpu.regs 25 + mid.cpu.regs 18 = regs 25 + offset index + 1 := by
    rw [base, one, UInt32.add_assoc]
  rw [pos] at step value
  exact ⟨_, (RV32Memory.run_append ran _).trans step, rfl, same, word, kept.trans byte, value⟩

theorem one_byte_region (input : Buf) :
    let region := Region.mk' 700 1 (by decide) (by decide)
    let sample := store (store input 700 17) 701 99
    rdz sample region 0 = 17 ∧ rdz sample region 1 = 0 ∧
      rdz sample region 1 ≠ at_ sample 701 ∧ rdz sample region 1 ≠ rdz sample region 0 := by
  simp (disch := decide) [rdz, rd_at, store_at]

def Pair (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x60064396 ∧ Frame.Represents final.data (state input) ∧
  LanePack.Values final.data (sp regs) (state input) 0 ∧
  final.cpu.regs 24 = (inB (state input) KeygenSponge.src 31 true 0 0).toUInt32 ∧
  final.cpu.regs 19 = (inB (state input) KeygenSponge.src 31 true 0 1).toUInt32 ∧
  ∃ prior, InputDispatch.Loaded regs data input prior ∧ final.data = prior.data ∧
    final.cpu.regs = result prior.cpu.regs prior.data

theorem dispatch {fetch : Fetch} (first : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (stack : InputDispatch.Stack allowed regs) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (gate : InputGate.Code fetch) (code : Code fetch) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        Pair regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, mid, ran, decision⟩ := InputDispatch.dispatch first layout allowed permits regs stack
    data input rep ptr gate code.reads.1
  rcases decision with ⟨authorized, loaded⟩ | denied
  · have witness := loaded
    obtain ⟨pc, same, values, byte, prior, lane, _, last⟩ := loaded
    obtain ⟨_, src, size, base, _, _, one, _⟩ := StateRead.live lane
    have pos : mid.cpu.regs 25 + mid.cpu.regs 18 = 1 := by rw [last]; exact congrArg₂ (· + ·) base one
    obtain ⟨step, kept, value⟩ := refines code first.block.clear.runtime permits (Or.inl pc)
      mid.cpu.regs same KeygenSponge.src (by rw [last]; exact src) (by rw [last]; exact size)
    rw [pos] at step value
    have second : inB (state input) KeygenSponge.src 31 true 0 1 = rdz (state input) KeygenSponge.src 1 := by
      simp [inB, show KeygenSponge.src.len = 72 from rfl]
    rw [← second] at value
    exact ⟨_, _, (RV32Memory.run_append ran 17).trans step,
      .inl ⟨authorized, rfl, same, values, kept.trans byte, value, mid, witness, rfl, rfl⟩⟩
  · exact ⟨steps, mid, ran, .inr denied⟩

end LeanKey.Machine.SecondRead

#print axioms LeanKey.Machine.SecondRead.refines
#print axioms LeanKey.Machine.SecondRead.lane
#print axioms LeanKey.Machine.SecondRead.one_byte_region
#print axioms LeanKey.Machine.SecondRead.dispatch
