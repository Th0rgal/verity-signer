import verification.RV32StateRead
import verification.RV32InputSlots
import verification.RV32InputLoad

set_option autoImplicit false

namespace LeanKey.Machine.InputDispatch

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast LaneDispatch

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  prior : LaneDispatch.Stack allowed regs
  access : InputGate.Access allowed (sp regs)

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  refine ⟨LaneDispatch.stack_witness regs top, ?_⟩
  have position : sp regs = 1629486784 := by
    simp [sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp, Address.caller,
      KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  rw [position]; unfold InputGate.Access; decide +kernel

private theorem saved_rep (regs : Frame.Regs) {data : RV32Memory.Bytes} {input : Buf}
    (apart : LaneSweep.Apart (regs 2)) (rep : Frame.Represents data input) :
    Frame.Represents (InputGate.saved regs data) input := by
  intro pos fits
  have below := Frame.arena_bound pos fits
  unfold InputGate.saved
  repeat' rw [LaneSweep.unchanged apart (by decide) below]
  exact rep pos fits

theorem refines {fetch : Fetch} (gate : InputGate.Code fetch) (load : InputLoad.Code fetch)
    (runtime : RV32Leaf.Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (access : InputGate.Access allowed (regs 2))
    (apart : LaneSweep.Apart (regs 2)) (data : RV32Memory.Bytes) (input : Buf)
    (rep : Frame.Represents data input) (region : Region) (dom : UInt8)
    (off : regs 21 = region.off) (len : regs 22 = region.len) (fin : regs 19 ≠ 0)
    (inside : regs 25 + regs 27 < region.len) (early : regs 27 ≠ 135) :
    let output := InputGate.saved regs data
    let last := InputLoad.registers (InputGate.registers regs) output
    RV32Memory.run fetch allowed 22 ⟨⟨InputGate.entry, regs⟩, data⟩ = some
      ⟨⟨0x6006424a, last⟩, output⟩ ∧ Frame.Represents output input ∧
      last 24 = (inB input region dom true (regs 25) (regs 27)).toUInt32 := by
  have same := saved_rep regs apart rep
  have start := InputGate.run gate allowed regs access data fin
  rw [InputGate.nextPC, len, UInt32.add_comm (regs 27), ite_eq_left inside] at start
  let pos := region.off.toNat + (regs 25 + regs 27).toNat
  have bound : pos < Fast.arena := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (UInt32.lt_iff_toNat_lt.mp inside) _) region.fits
  have sum : InputGate.registers regs 27 + InputGate.registers regs 21 = UInt32.ofNat pos := by
    simp only [InputGate.registers, pos, UInt32.ofNat_add, UInt32.ofNat_toNat, off]
    simp [UInt32.add_comm]
  have low : Wipe.base ≤ Wipe.base + UInt32.ofNat pos := by
    change pos < 65536 at bound
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_ofNat']
    change 1627389952 ≤ (1627389952 + pos % 4294967296) % 4294967296
    omega
  have step := InputLoad.run load runtime (InputGate.registers regs) (InputGate.saved regs data)
    allowed (by rw [sum, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat'];
                exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) bound)
    (by rw [sum]; exact permits _ low (Frame.arena_bound pos bound))
  refine ⟨(RV32Memory.run_append start 15).trans step, same, ?_⟩
  change ((InputGate.saved regs data) (Wipe.base +
    (InputGate.registers regs 27 + InputGate.registers regs 21))).toUInt32 = _
  rw [sum, same pos bound]
  simp [inB, rdz, inside, early, UInt32.ne_of_lt inside, rd_at, pos]

def path (pos len : UInt32) : Nat × UInt32 :=
  if pos < len then (122, 0x6006424a) else (108, 0x6006436a)

theorem domain_boundary (input : Buf) :
    path (offset 9) KeygenSponge.src.len = (108, 0x6006436a) ∧
    rdz input KeygenSponge.src (offset 9) = 0 ∧
    inB input KeygenSponge.src 31 true 0 (offset 9) = 31 ∧
    rdz input KeygenSponge.src (offset 9) ≠ inB input KeygenSponge.src 31 true 0 (offset 9) := by
  have size : KeygenSponge.src.len = 72 := rfl
  have position : offset 9 = 72 := rfl
  simp [path, inB, rdz, size, position]

theorem lane {fetch : Fetch} (code : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (gate : InputGate.Code fetch) (load : InputLoad.Code fetch)
    (clear : fetchInst fetch 0x60064368 = some (.li 24 0))
    (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input)
    (index : UInt32) (active : index < 17) (ready : LaneSweep.Ready regs 1629486784 index)
    (region : Region) (off : regs 21 = region.off) (len : regs 22 = region.len) (fin : regs 18 = 1) :
    let route := path (regs 25 + offset index) region.len
    ∃ final, RV32Memory.run fetch Frame.sampleRam route.1 ⟨⟨XorIndex.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = route.2 ∧ Frame.Represents final.data input ∧
      packed final.data 1629486784 = ld input index (UInt32.lt_trans active (by decide)) ∧
      final.cpu.regs 24 = (rdz input region (regs 25 + offset index)).toUInt32 := by
  have stack := stack_witness (Frame.sampleRegs 0x611ffff0) rfl
  obtain ⟨_, _, _, addr, byteSlot, apart⟩ := stack.prior.first.inner
  have permits := Frame.stack_witness.2.2.1
  have runtime := code.block.clear.runtime
  obtain ⟨mid, ran, pc, represented, values, _, top, src, size, base, flag, pos, _⟩ :=
    StateRead.refines code.index code.loads.1 layout runtime permits apart
      ⟨addr, byteSlot, stack.prior.safe⟩ input rep index active ready
  rw [ready.1] at top
  have early : offset index ≠ 135 := by
    intro eq
    have same := congrArg UInt32.toNat eq
    rw [offset, UInt32.toNat_ofNat'] at same
    change 8 * index.toNat % 4294967296 = 135 at same
    change index.toNat < 17 at active
    omega
  have kept := InputSlots.values mid.cpu.regs mid.data input index (by rw [top]; exact values)
  rw [top] at kept
  have access : InputGate.Access Frame.sampleRam (mid.cpu.regs 2) := by rw [top]; exact stack.access
  have final : mid.cpu.regs 19 ≠ 0 := by rw [flag, fin]; decide
  dsimp only [path]
  split
  · next inside =>
      obtain ⟨step, arena, value⟩ := refines gate load runtime permits mid.cpu.regs access
        (by rw [top]; exact apart) mid.data input represented region 0 (src.trans off) (size.trans len)
        final (by rw [base, pos]; exact inside) (by rw [pos]; exact early)
      rw [InputGate.entry, ← pc] at step
      simp only [base, pos, inB, early, ↓reduceIte, UInt8.xor_zero, ite_self] at value
      exact ⟨_, (RV32Memory.run_append ran 22).trans step, rfl, arena, LanePack.roundtrip _ kept, value⟩
  · next outside =>
      have step := InputGate.zero gate clear Frame.sampleRam mid.cpu.regs access mid.data final
        (by rw [base, pos, size, len]; exact outside)
      rw [InputGate.entry, ← pc] at step
      refine ⟨_, (RV32Memory.run_append ran 8).trans step, rfl, ?_, LanePack.roundtrip _ kept, ?_⟩
      · exact saved_rep mid.cpu.regs (by rw [top]; exact apart) represented
      · rw [rdz, dite_eq_right outside]; rfl

def Loaded (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x6006424a ∧ Frame.Represents final.data (state input) ∧
  LanePack.Values final.data (sp regs) (state input) 0 ∧
  final.cpu.regs 24 = (inB (state input) KeygenSponge.src 31 true 0 0).toUInt32 ∧
  ∃ prior, LoadedLane regs data input prior ∧ final.data = InputGate.saved prior.cpu.regs prior.data ∧
    final.cpu.regs = InputLoad.registers (InputGate.registers prior.cpu.regs) final.data

theorem dispatch {fetch : Fetch} (code : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (stack : Stack allowed regs) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (gate : InputGate.Code fetch) (load : InputLoad.Code fetch) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        Loaded regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, prior, ran, result⟩ := LaneDispatch.dispatch code layout allowed permits regs
    stack.prior data input rep ptr
  rcases result with ⟨authorized, loaded⟩ | denied
  · obtain ⟨top, off, len, base, fin, lane, _⟩ := StateRead.live loaded
    obtain ⟨step, same, value⟩ := refines gate load code.block.clear.runtime permits prior.cpu.regs
      (by rw [top]; exact stack.access) (by rw [top]; exact stack.prior.first.inner.2.2.2.2.2)
      prior.data (state input) loaded.2.1 KeygenSponge.src 31 off len (by rw [fin]; decide)
      (by rw [base, lane]; decide) (by rw [lane]; decide)
    rw [base, lane] at value
    rw [InputGate.entry, ← loaded.1] at step
    have values := InputSlots.values prior.cpu.regs prior.data (state input) 0
      (by rw [top]; exact loaded.2.2.1)
    rw [top] at values
    exact ⟨_, _, (RV32Memory.run_append ran 22).trans step,
      .inl ⟨authorized, rfl, same, values, value, prior, loaded, rfl, rfl⟩⟩
  · exact ⟨steps, prior, ran, .inr denied⟩

end LeanKey.Machine.InputDispatch

#print axioms LeanKey.Machine.InputDispatch.stack_witness
#print axioms LeanKey.Machine.InputDispatch.refines
#print axioms LeanKey.Machine.InputDispatch.domain_boundary
#print axioms LeanKey.Machine.InputDispatch.lane
#print axioms LeanKey.Machine.InputDispatch.dispatch
