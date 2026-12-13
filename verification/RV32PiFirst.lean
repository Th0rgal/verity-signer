import verification.RV32PiLoop
import verification.RV32PiKeep

set_option autoImplicit false

namespace LeanKey.Machine.PiFirst

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RhoPointers

def Ready (top : UInt32) (index : Lane) (buf : Buf) (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x60062f74 ∧ Live index top 1 final.cpu.regs ∧ RoundState.Pointers top final.data ∧
  Frame.Represents final.data buf ∧ RV32Word.load final.data (top + 368) =
    (final.data (Wipe.base + offset index 0)).toUInt32 ∧ final.cpu.regs 19 = 0xcccccccd ∧
  final.cpu.regs 23 = lane index + 1 ∧ final.cpu.regs 25 = lane index + 4 ∧
  final.cpu.regs 26 = 2 * lane index

private theorem firstAddress : ∀ i : Lane, base i + 8 = Wipe.base + offset i 0 ∧
    Wipe.base ≤ base i + 8 ∧ base i + 8 < Wipe.limit := by decide +kernel

theorem advanceKept {fetch : Fetch} (body : RhoStart.BodyCode fetch) (first : RhoByte.First fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine}
    (entry : PiLoop.Entry (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 22 mid = some final ∧ RoundKeep.Kept (sp regs) mid.data final.data ∧ Ready (sp regs) index buf final := by
  obtain ⟨pc, ⟨top, current, step, count23, arena, count25, count26⟩, slots, rep⟩ := entry
  have ran := RhoStart.body body allowed mid.cpu.regs mid.data (by rw [top]; exact stack.words 93)
  rw [← pc] at ran
  let live := RhoStart.registers mid.cpu.regs mid.data
  have pointer : live 24 + live 21 = base index := by
    change mid.cpu.regs 24 + mid.cpu.regs 21 = _
    rw [arena, step]; rfl
  obtain ⟨address, lower, upper⟩ := firstAddress index
  have stackTop : live 2 = sp regs := top
  have loaded := RhoByte.first first runtime allowed live mid.data
    (by rw [pointer]; exact permits _ lower upper) (by rw [stackTop]; exact stack.words 92)
  dsimp only at loaded
  rw [pointer, stackTop] at loaded
  refine ⟨_, (RV32Memory.run_append ran 11).trans loaded, PiKeep.store _ 368 _ _ (by decide) (by decide), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have neg40 : (0xffffffd8 : UInt32) = -40 := rfl
    simp [Live, RhoByte.registers, Wipe.called, live, RhoStart.registers, RhoStart.bodyRegs,
      top, slots.2.2.1, current, step, count23, arena, count25, stride, left, right,
      RhoIndex.quotient, neg40, UInt32.mul_neg, show ¬64 < 1 by decide, show ¬23 < 1 by decide, show ¬48 < 1 by decide, show ¬8 < 1 by decide, show 1 ≤ 48 by decide, show 1 ≤ 87 by decide, show 1 ≤ 49 by decide, show 1 ≤ 86 by decide]
  · unfold RoundState.Pointers at slots ⊢
    simpa (disch := decide) only [XorFrame.load_other] using slots
  · intro pos fits
    exact (unchanged stack.apart (by decide) (Frame.arena_bound pos fits) _ _).trans (rep pos fits)
  · rw [RV32Word.load_store, ← address]
    exact congrArg UInt8.toUInt32 (unchanged (slot := 368) stack.apart (by decide) upper _ _).symm
  · change RV32Word.load mid.data (mid.cpu.regs 2 + 372) = _
    rw [top]; exact slots.2.2.1
  · exact count23
  · exact count25
  · exact count26

theorem advance {fetch : Fetch} (body : RhoStart.BodyCode fetch) (first : RhoByte.First fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine}
    (entry : PiLoop.Entry (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 22 mid = some final ∧ Ready (sp regs) index buf final := by
  obtain ⟨final, ran, _, result⟩ := advanceKept body first runtime permits stack entry
  exact ⟨final, ran, result⟩

end LeanKey.Machine.PiFirst

#print axioms LeanKey.Machine.PiFirst.advance

#print axioms LeanKey.Machine.PiFirst.advanceKept
