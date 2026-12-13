import verification.RV32WholeEarly
import verification.RV32WholeLate
import verification.RV32WholeXor

set_option autoImplicit false

namespace LeanKey.Machine.WholeLane

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

theorem joined {buf : Buf} {block : Fin 5} {regs : Frame.Regs}
    (low : regs 26 = WholeLate.low (WholeLate.byte buf block))
    (high : regs 8 = WholeLate.high3 (WholeLate.byte buf block))
    (last : regs 10 = WholeLate.byte buf block 7) :
    PackValue.joined regs = lw buf LeafFinal.src 1 false (WholeRead.offset block) 0 := by
  have pack := Padding.pack buf LeafFinal.src 1 false (WholeRead.offset block) 0
  simp only [UInt32.mul_zero, UInt32.zero_add] at pack
  rw [← pack, ← PackWords.join]
  simp only [PackValue.joined, low, high, last, WholeLate.low, WholeLate.high3, WholeLate.byte,
    UInt32.or_comm, UInt32.or_assoc]

theorem preserved (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    let out := LaneXor.result (WholeXor.restored regs data) data
    out 2 = regs 2 ∧ out 21 = regs 21 ∧ out 25 = RV32Word.load data (regs 2 + 116) := by
  simp [LaneXor.result, LaneXor.block, WholeXor.restored, WholeXor.reload, RV32Block.update, RV32Block.value]

structure Code (fetch : Fetch) : Prop where
  early : WholeEarly.Code fetch
  late : WholeLate.Code fetch
  reload : WholeXor.Code fetch
  xorBlock : LaneXor.Code fetch
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes

structure Computed (block : Fin 5) (origin : Machine) (buf : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x600646ba
  rep : Frame.Represents final.data buf
  value : LaneXor.pair (final.cpu.regs 8) (final.cpu.regs 22) = ld buf 0 (by decide) ^^^
    lw buf LeafFinal.src 1 false (WholeRead.offset block) 0
  top : final.cpu.regs 2 = 0x611ffe80
  region : final.cpu.regs 21 = LeafFinal.src.off
  offset : final.cpu.regs 25 = WholeRead.offset block
  mem : final.data = InputGate.saved (WholeState.registers origin.cpu.regs buf)
    (WholeState.saved origin.cpu.regs origin.data buf)

theorem finish {fetch : Fetch} (code : Code fetch) {block : Fin 5} {origin : Machine} {buf : Buf}
    (regs : Frame.Regs) (data : RV32Memory.Bytes) (sp : regs 2 = 0x611ffe80)
    (region : regs 21 = LeafFinal.src.off) (slots : WholeSlots.Saved block data 0x611ffe80)
    (rep : Frame.Represents data buf) (values : LanePack.Values data 0x611ffe80 buf 0)
    (input : PackValue.joined regs = lw buf LeafFinal.src 1 false (WholeRead.offset block) 0)
    (mem : data = InputGate.saved (WholeState.registers origin.cpu.regs buf)
      (WholeState.saved origin.cpu.regs origin.data buf)) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 26 ⟨⟨0x60064680, regs⟩, data⟩ = some final ∧
      Computed block origin buf final := by
  obtain ⟨keep, src, off⟩ := preserved regs data
  rw [sp] at off
  have value := WholeXor.computed (regs := regs) (data := data) (by rw [sp]; exact values) input
  exact ⟨_, WholeXor.run code.reload code.xorBlock regs data sp, rfl, rep, value, keep.trans sp,
    src.trans region, off.trans slots.offset, mem⟩

theorem liveAfter {block : Fin 5} {top : UInt32} {regs : Frame.Regs} (data : RV32Memory.Bytes)
    (flow : WholeHead.Live block top regs) : WholeEarly.Live block top (WholeHead.registers regs data) :=
  ⟨flow.stack, flow.region, flow.len, flow.offset, flow.one, flow.two, flow.three, flow.four⟩

theorem advance {fetch : Fetch} (code : Code fetch) {block : Fin 5} {origin mid : Machine} {buf : Buf}
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)) (stack : origin.cpu.regs 2 = 0x611fff30)
    (read : WholeHead.Read block origin buf mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 171 mid = some final ∧ Computed block origin buf final := by
  have top : XorFrame.sp origin.cpu.regs = 0x611ffe80 := by rw [XorFrame.sp, stack]; rfl
  have slots := WholeSlots.saved args read
  have flow := WholeHead.flow args buf
  have values := read.values
  rw [top] at slots flow values
  have live : WholeEarly.Live block 0x611ffe80 mid.cpu.regs := by
    rw [read.regs]
    exact liveAfter _ flow
  have permits := Frame.stack_witness.2.2.1
  obtain ⟨early, start, ready⟩ := WholeEarly.run code.early code.runtime permits live
    ⟨slots.offset, slots.len, by decide, by decide⟩ read.rep
  rw [← read.pc] at start
  have byte : mid.cpu.regs 27 = WholeLate.byte buf block 0 := by
    simpa [WholeLate.byte, inB] using read.byte
  have access : WholeLate.Access Frame.sampleRam 0x611ffe80 := by
    simp only [WholeLate.Access, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel
  obtain ⟨body, low, high, last, sp, region, _⟩ := WholeLate.run code.late code.runtime permits access
    (l := early) ⟨ready.stack, ready.region, ready.byte0.trans byte, ready.byte1, ready.byte2, ready.byte3, ready.byte4⟩
    ⟨slots.offset, slots.len, slots.pos.1, slots.pos.2.1, slots.pos.2.2⟩ read.rep
  let regs := WholeLate.registers early mid.data
  obtain ⟨final, endRun, result⟩ := finish code regs mid.data sp region slots read.rep values
    (joined low high last) read.mem
  have ran := (RV32Memory.run_append start 72).trans body
  exact ⟨final, (RV32Memory.run_append ran 26).trans endRun, result⟩

end LeanKey.Machine.WholeLane

#print axioms LeanKey.Machine.WholeLane.joined
#print axioms LeanKey.Machine.WholeLane.preserved
#print axioms LeanKey.Machine.WholeLane.finish
#print axioms LeanKey.Machine.WholeLane.liveAfter
#print axioms LeanKey.Machine.WholeLane.advance
