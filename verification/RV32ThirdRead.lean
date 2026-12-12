import verification.RV32ThirdGate
import verification.RV32SecondRead

set_option autoImplicit false

namespace LeanKey.Machine.ThirdRead

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch LeanKey.Upstream _root_.Spec.Fast

def Code (fetch : Fetch) :=
  ThirdGate.Code fetch 0x60064396 ∧ ThirdGate.Code fetch 0x60064252 ∧
  LaneLoad.Save fetch 0x60064280 10 12 ∧ LaneLoad.Save fetch 0x6006439e 0 12

def path (pos len : UInt32) : Nat × UInt32 :=
  if pos < len then (19, 0x60064282) else (4, 0x600643a0)

def result (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  if regs 26 + regs 25 < regs 22 then
    RegionRead.registers (ThirdGate.registers regs) (ThirdGate.saved regs data) 0x6006425a 26 8 10
  else ThirdGate.registers regs

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) (value : UInt8) :=
  RV32Word.store (ThirdGate.saved regs data) (regs 2 + 12) value.toUInt32

theorem slots (regs : Frame.Regs) (data : RV32Memory.Bytes) (value : UInt8) :
    RV32Word.load (saved regs data value) (regs 2 + 12) = value.toUInt32 ∧
    RV32Word.load (saved regs data value) (regs 2 + 16) = regs 18 := by
  simp (disch := decide +kernel) only [saved, ThirdGate.saved, XorFrame.load_other, RV32Word.load_store,
    and_self]

theorem preserves (regs : Frame.Regs) (data : RV32Memory.Bytes) (value : UInt8)
    (input : Buf) (lane : UInt32) (prior : LanePack.Values data (regs 2) input lane) :
    LanePack.Values (saved regs data value) (regs 2) input lane := by
  simpa (disch := decide +kernel) only [LanePack.Values, saved, ThirdGate.saved,
    XorFrame.load_other] using prior

def Access (allowed : RV32Memory.Writable) (top : UInt32) :=
  RV32Memory.wordAllowed allowed (top + 16) = true ∧ RV32Memory.wordAllowed allowed (top + 12) = true

theorem refines {fetch : Fetch} (code : Code fetch) (reads : RegionRead.Layout fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {pc : UInt32} (entry : pc = 0x60064396 ∨ pc = 0x60064252)
    (regs : Frame.Regs) (access : Access allowed (regs 2)) (apart : LaneSweep.Apart (regs 2))
    {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (region : Region) (off : regs 21 = region.off) (len : regs 22 = region.len) :
    let pos := regs 25 + regs 26
    let route := path pos region.len
    let output := saved regs data (rdz input region pos)
    RV32Memory.run fetch allowed route.1 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨route.2, result regs data⟩, output⟩ ∧ Frame.Represents output input ∧
      result regs data 24 = regs 24 ∧ result regs data 19 = regs 19 := by
  have gate : ThirdGate.Code fetch pc := by
    rcases entry with rfl | rfl
    · exact code.1
    · exact code.2.1
  have start := ThirdGate.run gate allowed regs data access.1
  have same : Frame.Represents (ThirdGate.saved regs data) input := by
    intro addr fits
    rw [ThirdGate.saved, LaneSweep.unchanged apart (by decide) (Frame.arena_bound addr fits), rep addr fits]
  have output (byte : UInt8) : Frame.Represents (saved regs data byte) input := by
    intro addr fits
    rw [saved, LaneSweep.unchanged apart (by decide) (Frame.arena_bound addr fits), same addr fits]
  have pos : ThirdGate.registers regs 26 = regs 25 + regs 26 := UInt32.add_comm _ _
  rw [len, UInt32.add_comm (regs 26)] at start
  dsimp only [path, result]
  rw [len, UInt32.add_comm (regs 26)]
  split
  · next inside =>
      rw [ite_eq_left inside] at start
      obtain ⟨load, value⟩ := RegionValue.refines reads.2.2.1 runtime permits (ThirdGate.registers regs)
        same region off (by rw [pos]; exact inside)
      let last := RegionRead.registers (ThirdGate.registers regs) (ThirdGate.saved regs data)
        0x6006425a 26 8 10
      have spill := ThirdGate.spill code.2.2.1 allowed last (ThirdGate.saved regs data) access.2
      rw [pos] at value
      change last 10 = _ at value
      rw [ite_eq_right (by decide : (10 : Reg) ≠ 0), value] at spill
      have ran := (RV32Memory.run_append start 15).trans load
      exact ⟨(RV32Memory.run_append ran 1).trans spill, output _, rfl, rfl⟩
  · next outside =>
      rw [ite_eq_right outside] at start
      have spill := ThirdGate.spill code.2.2.2 allowed (ThirdGate.registers regs)
        (ThirdGate.saved regs data) access.2
      rw [rdz, dite_eq_right outside]
      exact ⟨(RV32Memory.run_append start 1).trans spill, output _, rfl, rfl⟩

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  prior : InputDispatch.Stack allowed regs
  access : Access allowed (sp regs)

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  refine ⟨InputDispatch.stack_witness regs top, ?_⟩
  have position : sp regs = 1629486784 := by
    simp [sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp, Address.caller,
      KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  rw [position]; unfold Access; decide +kernel

def Triple (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  let byte := fun pos => (inB (state input) KeygenSponge.src 31 true 0 pos).toUInt32
  final.cpu.pc = 0x60064282 ∧ Frame.Represents final.data (state input) ∧
  LanePack.Values final.data (sp regs) (state input) 0 ∧
  final.cpu.regs 24 = byte 0 ∧ final.cpu.regs 19 = byte 1 ∧
  RV32Word.load final.data (sp regs + 12) = byte 2 ∧
  ∃ mid, SecondRead.Pair regs data input mid ∧ final.cpu.regs = result mid.cpu.regs mid.data ∧
    final.data = saved mid.cpu.regs mid.data (rdz (state input) KeygenSponge.src 2)

theorem live {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf}
    {mid : RV32Memory.Machine} (pair : SecondRead.Pair regs data input mid) :
    mid.cpu.regs 2 = sp regs ∧ mid.cpu.regs 21 = 700 ∧ mid.cpu.regs 22 = 72 ∧
    mid.cpu.regs 25 = 0 ∧ mid.cpu.regs 26 = 2 ∧ mid.cpu.regs 20 = 3 ∧ mid.cpu.regs 23 = 4 := by
  obtain ⟨_, _, _, _, _, prev, loaded, _, last⟩ := pair
  obtain ⟨_, _, _, _, prior, lane, _, first⟩ := loaded
  obtain ⟨top, src, len, base, _, _, _, two, three, four, _⟩ := StateRead.live lane
  rw [last, SecondRead.result, first]
  split <;> exact ⟨top, src, len, base, two, three, four⟩

theorem dispatch {fetch : Fetch} (first : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (stack : Stack allowed regs) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (gate : InputGate.Code fetch) (second : SecondRead.Code fetch) (code : Code fetch) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        Triple regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, mid, ran, decision⟩ := SecondRead.dispatch first layout allowed permits regs stack.prior
    data input rep ptr gate second
  rcases decision with ⟨authorized, pair⟩ | denied
  · obtain ⟨top, src, len, base, two, _⟩ := live pair
    obtain ⟨step, same, firstByte, secondByte⟩ := refines code second.reads first.block.clear.runtime
      permits (Or.inl pair.1) mid.cpu.regs (by rw [top]; exact stack.access)
      (by rw [top]; exact stack.prior.prior.first.inner.2.2.2.2.2) pair.2.1 KeygenSponge.src src len
    have pos : mid.cpu.regs 25 + mid.cpu.regs 26 = 2 := by rw [base, two]; rfl
    rw [pos] at step same
    let byte := rdz (state input) KeygenSponge.src 2
    have values := preserves mid.cpu.regs mid.data byte (state input) 0 (by rw [top]; exact pair.2.2.1)
    have stored := (slots mid.cpu.regs mid.data byte).1
    rw [top] at values stored
    have third : inB (state input) KeygenSponge.src 31 true 0 2 = byte := by
      simp [inB, byte, show KeygenSponge.src.len = 72 from rfl]
    exact ⟨_, _, (RV32Memory.run_append ran 19).trans step,
      .inl ⟨authorized, rfl, same, values, firstByte.trans pair.2.2.2.1,
        secondByte.trans pair.2.2.2.2.1, stored.trans (congrArg UInt8.toUInt32 third.symm),
        mid, pair, rfl, rfl⟩⟩
  · exact ⟨steps, mid, ran, .inr denied⟩

end LeanKey.Machine.ThirdRead

#print axioms LeanKey.Machine.ThirdRead.slots
#print axioms LeanKey.Machine.ThirdRead.preserves
#print axioms LeanKey.Machine.ThirdRead.refines
#print axioms LeanKey.Machine.ThirdRead.stack_witness
#print axioms LeanKey.Machine.ThirdRead.live
#print axioms LeanKey.Machine.ThirdRead.dispatch
