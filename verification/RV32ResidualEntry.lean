import verification.RV32ResidualStore

set_option autoImplicit false

namespace LeanKey.Machine.ResidualEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

theorem slots {origin mid : Machine} {buf : Buf} (entry : FullBlocks.Partial buf origin)
    (stored : ResidualStore.Stored origin buf mid) :
    RV32Word.load mid.data (top + 100) = 0 ∧ RV32Word.load mid.data (top + 120) = LeafFinal.src.len ∧
    RV32Word.load mid.data (top + 52) = 1 ∧ RV32Word.load mid.data (top + 76) = 0 ∧
    RV32Word.load mid.data (top + 48) = 1 := by
  obtain ⟨_, _, _, written⟩ := stored.written
  have sp : XorFrame.sp origin.cpu.regs = top := by rw [XorFrame.sp, entry.stack]; rfl
  rw [written]
  simp (disch := decide +kernel) only [StoreValue.written, LoopSlots.put_word apart, ResidualRead.memory,
    ResidualRead.saved, ResidualHead.saved, XorFrame.load_other, RV32Word.load_store]
  simp only [WholeState.saved, LaneSweep.parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, LaneSweep.extra]
  simp (disch := decide +kernel) only [WholeState.firstData, LaneLoad.saved, sp, XorFrame.load_other,
    FirstLane.spilled, XorSetup.saved, XorFrame.pushed, ↓reduceIte, RV32Word.load_store,
    entry.args.2.2.2.2.2.2.2, entry.args.2.2.2.1, Fin.reduceEq, and_self]

theorem kept {origin mid : Machine} {buf : Buf} (entry : FullBlocks.Partial buf origin)
    (stored : ResidualStore.Stored origin buf mid) :
    LoopFrame.Kept top (XorFrame.saved origin.cpu.regs origin.data)
      (LoopSetup.saved (LoopGate.registers mid.cpu.regs mid.data) mid.data) := by
  obtain ⟨_, _, _, written⟩ := stored.written
  have start : XorFrame.sp origin.cpu.regs = top := by rw [XorFrame.sp, entry.stack]; rfl
  have sp : LoopGate.registers mid.cpu.regs mid.data 2 = top := stored.stack
  intro slot lo hi
  rw [LoopSetup.saved, sp, XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi (by decide)), written]
  simp (disch := decide) only [StoreValue.written, LoopSlots.put_word apart hi, ResidualRead.memory,
    ResidualRead.saved, ResidualHead.saved, WholeState.saved, LaneSweep.parts, List.foldl_cons, List.foldl_nil,
    LaneSweep.write, LaneSweep.extra, WholeState.firstData, LaneLoad.saved, FirstLane.spilled, XorSetup.saved,
    XorFrame.pushed, start, ↓reduceIte, XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi _)]

theorem advance {fetch : Fetch} (gate : LoopGate.Code fetch) (setup : LoopSetup.Code fetch)
    {origin mid : Machine} {buf : Buf} (entry : FullBlocks.Partial buf origin)
    (stored : ResidualStore.Stored origin buf mid) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 14 mid = some final ∧
      FullEntry.Ready .residual 1 (ResidualStore.updated buf) final ∧
      final.data = LoopSetup.saved (LoopGate.registers mid.cpu.regs mid.data) mid.data := by
  obtain ⟨index, size, flag, start, tag⟩ := slots entry stored
  have sp := stored.stack
  have base := stored.offset
  have src := stored.src
  have test := LoopGate.run gate LeafSeed.inner mid.cpu.regs mid.data (by rw [sp]; decide +kernel)
  rw [sp, index, ite_eq_left (by decide), ← stored.pc] at test
  let entering := LoopGate.registers mid.cpu.regs mid.data
  have next := LoopSetup.run setup LeafSeed.inner entering mid.data (by
    rw [show entering 2 = top from sp]; unfold LoopSetup.Access; decide +kernel)
  have same : Frame.Represents (LoopSetup.saved entering mid.data) (ResidualStore.updated buf) := by
    intro pos fits
    rw [LoopSetup.saved, show entering 2 = top from sp,
      LaneSweep.unchanged apart (by decide) (Frame.arena_bound pos fits)]
    exact stored.rep pos fits
  refine ⟨_, (RV32Memory.run_append test 10).trans next, ?_, rfl⟩
  constructor
  · rfl
  · exact same
  all_goals simp (disch := decide +kernel) [LoopSetup.registers, entering, LoopGate.registers, sp,
    base, src, index, size, LoopSetup.saved, XorFrame.load_other, RV32Word.load_store,
    tag, flag, start, Wipe.base, FullEntry.position, LoopWindow.lastAddr, Phase.flag, Phase.offset, Phase.finalBlock]

end LeanKey.Machine.ResidualEntry

#print axioms LeanKey.Machine.ResidualEntry.slots
#print axioms LeanKey.Machine.ResidualEntry.kept
#print axioms LeanKey.Machine.ResidualEntry.advance
