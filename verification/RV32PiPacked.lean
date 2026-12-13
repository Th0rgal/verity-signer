import verification.RV32PiChosen

set_option autoImplicit false

namespace LeanKey.Machine.PiPacked

open LeanNative LeanNative.RV32Leaf RoundsStack RhoPointers LeanKey.Fast

def Ready (top : UInt32) (index : Lane) (buf : Buf) (final : RV32Memory.Machine) :=
  let live := final.cpu.regs
  final.cpu.pc = 0x60063900 ∧ live 2 = top ∧ live 21 = stride index ∧
  live 25 = lane index + 4 ∧ live 26 = 2 * lane index ∧ live 24 = piDst (lane index) ∧
  live 27 = (rhoF (lane index)).toUInt32 ∧ live 13 = (live 27 <<< 26) >>> 31 ∧
  live 10 = live 12 ∧ LaneXor.pair (live 11) (live 12) = theta buf (lane index) (PiView.bound index) ∧
  RoundState.Pointers top final.data ∧ RV32Word.load final.data (top + 28) = lane index ∧
  RV32Word.load final.data (top + 32) = lane index + 1 ∧ Frame.Represents final.data buf

set_option maxRecDepth 4096 in
theorem preserved (live : Frame.Regs) (data : RV32Memory.Bytes) :
    let result := PiBlock.result live data
    result 21 = live 21 ∧ result 25 = live 25 ∧ result 26 = live 26 := by
  open PiBlock LeanNative.RV32Block in
    simp [PiBlock.result, block, part0, part1, part2, part3, part4, part5, part6, part7, part8, update]

set_option maxRecDepth 4096 in
theorem advanceKept {fetch : Fetch} (dest : PiIndex.Code fetch) (gate : PiGate.Code fetch)
    (block : PiBlock.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine} (ready : PiChosen.Ready (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 272 mid = some final ∧ RoundKeep.Kept (sp regs) mid.data final.data ∧ Ready (sp regs) index buf final := by
  obtain ⟨pc, top, current, magic, step, rightEq, leftEq, twice, rotation, slots, rep,
    original, represented, window⟩ := ready
  have dst := PiIndex.piDst mid.cpu.regs (by rw [current]; exact PiView.bound index) magic
    (by rw [current]; exact twice)
  rw [current] at dst
  have fits : ∀ i : Lane, piDst (lane i) < 8167 := by decide +kernel
  have first := PiIndex.run dest allowed mid.cpu.regs mid.data
  rw [← pc] at first
  have second := PiGate.run gate runtime allowed (PiIndex.registers mid.cpu.regs) mid.data
    (by rw [dst]; exact fits index) (by rw [PiIndex.sp, top]; exact slots.2.1)
    (by rw [PiIndex.sp, top]; exact stack.words 6) (by rw [PiIndex.sp, top]; exact stack.words 7)
    (by rw [PiIndex.sp, top]; exact stack.words 8)
  let live := PiGate.registers (PiIndex.registers mid.cpu.regs)
  let data := PiGate.saved mid.cpu.regs mid.data
  have spEq : live 2 = sp regs := top
  have last := PiBlock.run block live data
    (PiBlock.access (allowed := allowed) (regs := live) (by rw [spEq]; exact stack.words))
  have run := (RV32Memory.run_append first 12).trans second
  have output : PiValue.Output (PiBlock.result live data) live (PiView.view index original) := by
    apply PiValue.compute
    rw [spEq]
    exact window
  obtain ⟨spKept, dstKept, rotKept, flag, copy, lo, hi⟩ := output
  obtain ⟨stepKept, leftKept, twiceKept⟩ := preserved live data
  have kept : RoundKeep.Kept (sp regs) mid.data data := by
    unfold data PiGate.saved
    rw [top]
    exact RoundKeep.trans (PiKeep.store _ 28 _ _ (by decide) (by decide))
      (PiKeep.store _ 32 _ _ (by decide) (by decide))
  refine ⟨_, (RV32Memory.run_append run 246).trans last, kept, rfl, spKept.trans top, stepKept.trans step,
    leftKept.trans leftEq, twiceKept.trans twice, dstKept.trans dst, rotKept.trans rotation,
    flag.trans (congrArg (fun x : UInt32 => (x <<< 26) >>> 31) rotKept.symm), copy.trans hi.symm,
    (congrArg₂ LaneXor.pair lo hi).trans (PiView.computed represented index), ?_, ?_, ?_, ?_⟩
  · change RoundState.Pointers _ data
    unfold RoundState.Pointers at slots ⊢
    simpa (disch := decide) only [data, PiGate.saved, top, XorFrame.load_other] using slots
  · change RV32Word.load data _ = _
    unfold data
    rw [PiGate.saved, top, XorFrame.load_other _ _ 32 28 _ (by decide),
      RV32Word.load_store, current]
  · change RV32Word.load data _ = _
    unfold data
    rw [PiGate.saved, top, RV32Word.load_store, rightEq]
  · intro pos valid
    change data _ = _
    unfold data
    rw [PiGate.saved, top, unchanged stack.apart (by decide) (Frame.arena_bound pos valid),
      unchanged stack.apart (by decide) (Frame.arena_bound pos valid), rep pos valid]

theorem advance {fetch : Fetch} (dest : PiIndex.Code fetch) (gate : PiGate.Code fetch)
    (block : PiBlock.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine} (ready : PiChosen.Ready (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 272 mid = some final ∧ Ready (sp regs) index buf final := by
  obtain ⟨final, ran, _, result⟩ := advanceKept dest gate block runtime stack ready
  exact ⟨final, ran, result⟩

end LeanKey.Machine.PiPacked

#print axioms LeanKey.Machine.PiPacked.preserved
#print axioms LeanKey.Machine.PiPacked.advance

#print axioms LeanKey.Machine.PiPacked.advanceKept
