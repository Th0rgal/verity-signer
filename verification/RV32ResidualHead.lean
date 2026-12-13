import verification.RV32FullBlocks

set_option autoImplicit false

namespace LeanKey.Machine.ResidualHead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  input : InputGate.Code fetch
  reads : RegionRead.Layout fetch
  second : SecondGate.Code fetch 0x6006424a
  third : ThirdGate.Code fetch 0x60064396
  spill : LaneLoad.Save fetch 0x60064280 10 12
  fourth : FourthGate.Code fetch 0x60064282
  fifth : FifthGate.Code fetch 0x600643ce

structure Live (r : Frame.Regs) : Prop where
  sp : r 2 = FullEntry.top
  src : r 21 = LeafFinal.src.off
  len : r 22 = LeafFinal.src.len
  pos : r 25 = 680
  fin : r 19 = 1
  lane : r 27 = 0
  one : r 18 = 1
  two : r 26 = 2
  three : r 20 = 3
  four : r 23 = 4

theorem flow {buf origin} (partialCall : FullBlocks.Partial buf origin) :
    Live (WholeState.registers origin.cpu.regs buf) := by
  obtain ⟨_, src, len, _, fin, pos, _, lane⟩ := partialCall.args
  let first := WholeState.firstRegs origin.cpu.regs buf
  obtain ⟨sp, off, count, base, mask, zero, one, two, three, four, _, _⟩ :=
    StateRead.after first (LaneDispatch.bytes buf 0)
  have flag : first 18 = 1 := fin
  have idx : first 27 = 0 := by
    change origin.cpu.regs 16 <<< 3 = 0
    rw [lane]; rfl
  rw [flag] at mask
  rw [idx] at one two three four
  refine ⟨sp.trans ?_, off.trans src, count.trans len, base.trans pos, mask, zero.trans idx,
    one, two, three, four⟩
  change XorFrame.sp origin.cpu.regs = _
  rw [XorFrame.sp, partialCall.stack]; rfl

def byte (buf : Buf) (i : UInt32) := (rdz buf LeafFinal.src (680 + i)).toUInt32

def saved (data : RV32Memory.Bytes) (buf : Buf) :=
  let store := RV32Word.store
  let top := FullEntry.top
  let d := store data (top + 76) 0
  let d := store d (top + 116) 680
  let d := store d (top + 120) LeafFinal.src.len
  let d := store d (top + 52) 1
  let d := store d (top + 16) 681
  let d := store d (top + 12) (byte buf 2)
  store d (top + 8) (byte buf 1)

structure Ready (buf : Buf) (last : Frame.Regs) (data : RV32Memory.Bytes) : Prop where
  sp : last 2 = FullEntry.top
  src : last 21 = LeafFinal.src.off
  len : last 22 = LeafFinal.src.len
  pos : last 25 = 680
  b0 : last 24 = byte buf 0
  b1 : last 19 = byte buf 1
  b2 : RV32Word.load data (FullEntry.top + 12) = byte buf 2
  b3 : last 8 = byte buf 3
  b4 : last 20 = byte buf 4
  slot116 : RV32Word.load data (FullEntry.top + 116) = 680
  x26 : last 26 = 682
  x18 : last 18 = 683
  x23 : last 23 = 684
  x27 : last 27 = 680

private theorem storeRep {data buf} (rep : Frame.Represents data buf) {slot : UInt32}
    (small : slot ≤ 172) (v : UInt32) :
    Frame.Represents (RV32Word.store data (FullEntry.top + slot) v) buf := by
  intro p h
  rw [LaneSweep.unchanged FullEntry.apart small (Frame.arena_bound p h), rep p h]

theorem run {fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {live data buf} (h : Live live) (rep : Frame.Represents data buf) :
    ∃ last, RV32Memory.run fetch LeafSeed.inner 93 ⟨⟨0x60064212, live⟩, data⟩ =
      some ⟨⟨0x600642ba, last⟩, saved data buf⟩ ∧ Frame.Represents (saved data buf) buf ∧
      Ready buf last (saved data buf) := by
  let permits := LeafSeed.region.1
  let d0 := InputGate.saved live data
  have rep0 := InputDispatch.saved_rep live (h.sp.symm ▸ FullEntry.apart) rep
  have gate0 := InputGate.run code.input LeafSeed.inner live (by rw [h.sp]; unfold InputGate.Access; decide +kernel) data
    (by rw [h.fin]; decide)
  rw [InputGate.nextPC, h.lane, h.pos, h.len, ite_eq_left (by decide)] at gate0
  let g0 := InputGate.registers live
  have pos0 : g0 27 = 680 + 0 := by
    change live 27 + live 25 = _
    rw [h.lane, h.pos]; rfl
  obtain ⟨read0, b0⟩ := RegionValue.refines code.reads.1 runtime permits g0 rep0 LeafFinal.src h.src
    (by rw [pos0]; decide)
  let r0 := RegionRead.registers g0 d0 0x60064224 27 9 24
  rw [pos0] at b0
  change r0 24 = byte buf 0 at b0
  have chunk0 := (RV32Memory.run_append gate0 15).trans read0
  have guard1 : r0 18 + r0 25 < r0 22 := by
    change live 18 + live 25 < live 22
    rw [h.one, h.pos, h.len]; decide
  have gate1 := SecondGate.run code.second LeafSeed.inner r0 d0
  rw [ite_eq_left guard1] at gate1
  let g1 := SecondGate.registers r0
  have pos1 : g1 18 = 680 + 1 := by
    change live 18 + live 25 = _
    rw [h.one, h.pos]; rfl
  obtain ⟨read1, b1⟩ := RegionValue.refines code.reads.2.1 runtime permits g1 rep0 LeafFinal.src h.src
    (by rw [pos1]; decide)
  let r1 := RegionRead.registers g1 d0 0x60064370 18 8 19
  rw [pos1] at b1
  change r1 19 = byte buf 1 at b1
  have chunk1 := (RV32Memory.run_append gate1 15).trans read1
  have guard2 : r1 26 + r1 25 < r1 22 := by
    change live 26 + live 25 < live 22
    rw [h.two, h.pos, h.len]; decide
  have gate2 := ThirdGate.run code.third LeafSeed.inner r1 d0 (by change wordAllowed _ (live 2 + 16) = true; rw [h.sp]; decide +kernel)
  rw [ite_eq_left guard2] at gate2
  let d1 := ThirdGate.saved r1 d0
  have rep1 : Frame.Represents d1 buf := by
    change Frame.Represents (RV32Word.store d0 (live 2 + 16) _) buf
    rw [h.sp]; exact storeRep rep0 (by decide) _
  let g2 := ThirdGate.registers r1
  have pos2 : g2 26 = 680 + 2 := by
    change live 26 + live 25 = _
    rw [h.two, h.pos]; rfl
  obtain ⟨read2, b2⟩ := RegionValue.refines code.reads.2.2.1 runtime permits g2 rep1 LeafFinal.src h.src
    (by rw [pos2]; decide)
  let r2 := RegionRead.registers g2 d1 0x6006425a 26 8 10
  rw [pos2] at b2
  change r2 10 = byte buf 2 at b2
  have chunk2 := (RV32Memory.run_append gate2 15).trans read2
  have spill := ThirdGate.spill code.spill LeafSeed.inner r2 d1
    (by change wordAllowed _ (live 2 + 12) = true; rw [h.sp]; decide +kernel)
  rw [ite_eq_right (by decide : (10 : Reg) ≠ 0), b2] at spill
  let d2 := RV32Word.store d1 (r2 2 + 12) (byte buf 2)
  have rep2 : Frame.Represents d2 buf := by
    change Frame.Represents (RV32Word.store d1 (live 2 + 12) _) buf
    rw [h.sp]; exact storeRep rep1 (by decide) _
  have guard3 : r2 20 + r2 25 < r2 22 := by
    change live 20 + live 25 < live 22
    rw [h.three, h.pos, h.len]; decide
  have gate3 := FourthGate.run code.fourth LeafSeed.inner r2 d2
  rw [ite_eq_left guard3] at gate3
  let g3 := FourthGate.registers r2
  have pos3 : g3 18 = 680 + 3 := by
    change live 20 + live 25 = _
    rw [h.three, h.pos]; rfl
  obtain ⟨read3, b3⟩ := RegionValue.refines code.reads.2.2.2.1 runtime permits g3 rep2 LeafFinal.src h.src
    (by rw [pos3]; decide)
  let r3 := RegionRead.registers g3 d2 0x600643a8 18 9 8
  rw [pos3] at b3
  change r3 8 = byte buf 3 at b3
  have chunk3 := (RV32Memory.run_append gate3 15).trans read3
  have guard4 : r3 23 + r3 25 < r3 22 := by
    change live 23 + live 25 < live 22
    rw [h.four, h.pos, h.len]; decide
  have gate4 := FifthGate.run code.fifth LeafSeed.inner r3 d2 (by change wordAllowed _ (live 2 + 8) = true; rw [h.sp]; decide +kernel)
  rw [ite_eq_left guard4] at gate4
  let d3 := FifthGate.saved r3 d2
  have rep3 : Frame.Represents d3 buf := by
    change Frame.Represents (RV32Word.store d2 (live 2 + 8) _) buf
    rw [h.sp]; exact storeRep rep2 (by decide) _
  let g4 := FifthGate.registers r3
  have pos4 : g4 23 = 680 + 4 := by
    change live 23 + live 25 = _
    rw [h.four, h.pos]; rfl
  obtain ⟨read4, b4⟩ := RegionValue.refines code.reads.2.2.2.2 runtime permits g4 rep3 LeafFinal.src h.src
    (by rw [pos4]; decide)
  let r4 := RegionRead.registers g4 d3 0x60064294 23 9 20
  rw [pos4] at b4
  change r4 20 = byte buf 4 at b4
  have chunk4 := (RV32Memory.run_append gate4 15).trans read4
  have a := (RV32Memory.run_append chunk0 17).trans chunk1
  have b := (RV32Memory.run_append a 18).trans chunk2
  have c := (RV32Memory.run_append b 1).trans spill
  have e := (RV32Memory.run_append c 17).trans chunk3
  have f := (RV32Memory.run_append e 18).trans chunk4
  have mem : d3 = saved data buf := by
    change RV32Word.store (RV32Word.store (RV32Word.store (InputGate.saved live data)
      (live 2 + 16) (g1 18)) (live 2 + 12) (byte buf 2)) (live 2 + 8) (r1 19) = _
    rw [pos1, b1]
    simp only [InputGate.saved, saved, h.sp, h.lane, h.pos, h.len, h.fin, UInt32.reduceAdd]
  refine ⟨r4, mem ▸ f, mem ▸ rep3, h.sp, h.src, h.len, h.pos, b0, b1, ?_, b3, b4, ?_,
    pos2, pos3, pos4, pos0⟩
  all_goals simp (disch := decide +kernel) only [saved, XorFrame.load_other, RV32Word.load_store]

end LeanKey.Machine.ResidualHead

#print axioms LeanKey.Machine.ResidualHead.flow
#print axioms LeanKey.Machine.ResidualHead.run
