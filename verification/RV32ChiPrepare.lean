import verification.RV32ChiMix

set_option autoImplicit false

namespace LeanKey.Machine.ChiPrepare

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RhoPointers ChiEntry RoundsStack

theorem fits : ∀ index : Lane, ∀ byte : Fin 8,
    Wipe.base ≤ Wipe.base + off index + byte.val.toUInt32 ∧
    Wipe.base + off index + byte.val.toUInt32 < Wipe.limit := by decide +kernel

theorem advance {fetch : Fetch} (header : ChiIndex.Code fetch) (low : ChiLow.Code fetch)
    (high : ChiHigh.Code fetch) (stores : ChiCurrent.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine} (entry : Entry (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 104 mid = some final ∧
      Kept (sp regs) mid.data final.data ∧ ChiMix.Ready (sp regs) index buf final := by
  obtain ⟨pc, top, base, addr, current, two, one, count, slots, rep⟩ := entry
  have headerRun := ChiIndex.run header allowed mid.cpu.regs mid.data
    (by rw [top]; exact stack.words 91) (by rw [top]; exact stack.words 92)
    (by rw [top]; exact stack.words 93) (by rw [top]; exact stack.words 88)
  dsimp only at headerRun
  rw [← pc] at headerRun
  let magic := RV32Word.load mid.data (mid.cpu.regs 2 + 372)
  let live := ChiIndex.registers mid.cpu.regs magic
  let data := ChiIndex.saved mid.cpu.regs mid.data magic
  have represented : Frame.Represents data buf := by
    intro pos bound
    simp (disch := decide) only [data, ChiIndex.saved, top,
      unchanged stack.apart _ (Frame.arena_bound pos bound)]
    exact rep pos bound
  obtain ⟨left, right⟩ := ChiIndex.addresses mid.cpu.regs mid.data index current two one count base
    (by rw [top]; exact slots.2.2.1)
  have liveTop : live 2 = sp regs := top
  obtain ⟨final, ran, spEq, laneEq, ptrEq, countEq, baseEq, deltaEq⟩ :=
    ChiCurrent.run low high stores runtime permits stack live data liveTop (off index) addr (fits index)
  have kept : Kept (sp regs) mid.data (ChiCurrent.saved data (sp regs) (off index)) := by
    intro offset safe
    have skip (prior : RV32Memory.Bytes) (slot val : UInt32) (lo : 352 ≤ slot.toNat)
        (hi : slot.toNat ≤ 368) := keepStore (sp regs) prior slot val lo hi offset safe
    simp (disch := decide) only [ChiCurrent.saved, data, ChiIndex.saved, top, skip]
  refine ⟨_, (RV32Memory.run_append headerRun 86).trans ran, kept, rfl, spEq,
    laneEq.trans current, ptrEq.trans addr, countEq.trans (count.trans (by rw [current])),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [countEq, deltaEq, baseEq]; exact left
  · simp (disch := decide) only [ChiCurrent.saved, XorFrame.load_other, countEq, baseEq, ← liveTop]
    exact right
  · simp (disch := decide) only [ChiCurrent.saved, XorFrame.load_other, RV32Word.load_store]
    exact ChiValue.load represented _ _
  · simp (disch := decide) only [ChiCurrent.saved, data, ChiIndex.saved, top, XorFrame.load_other,
      RV32Word.load_store, one, current]
  · simp (disch := decide) only [ChiCurrent.saved, data, ChiIndex.saved, top, XorFrame.load_other,
      RV32Word.load_store, two, current]
  · unfold RoundState.Pointers at slots ⊢
    simp (disch := decide) only [show ∀ offset, _ → _ from kept]
    exact slots
  · intro pos bound
    simp (disch := decide) only [ChiCurrent.saved, unchanged stack.apart _ (Frame.arena_bound pos bound)]
    exact represented pos bound

end LeanKey.Machine.ChiPrepare

#print axioms LeanKey.Machine.ChiPrepare.fits
#print axioms LeanKey.Machine.ChiPrepare.advance
