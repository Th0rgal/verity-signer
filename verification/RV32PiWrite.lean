import verification.RV32PiSelect
import verification.RV32PiPointer
import verification.RV32PiRotation
import verification.RV32PiStores

set_option autoImplicit false

namespace LeanKey.Machine.PiWrite

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart LaneXor

def written (buf : Buf) := st buf (25 + piDst 1) (rotF (theta buf 1 (by decide)) (rhoF 1)) (by decide)

def resume (current : Buf) :=
  let mixed := chiF (trp current 2) 0
  LaneResume.afterPermute (roundsF (st mixed 0 (ld mixed 0 (by decide) ^^^ rcF 0) (by decide)) 1)

theorem source (buf : Buf) : resume (written buf) = ThetaWrite.resume buf := by
  unfold ThetaWrite.resume
  rw [trp, dite_eq_left (by decide)]
  rfl

def address := (piDst 1 <<< 3) + Wipe.base

theorem access {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) :
    PiStores.Access allowed address := by
  have fits : ∀ i : Fin 8, Wipe.base ≤ address + (200 + i.val.toUInt32) ∧
      address + (200 + i.val.toUInt32) < Wipe.limit := by decide +kernel
  exact fun i => permits _ (fits i).1 (fits i).2

theorem bytes (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (base : RV32Word.load data (regs 2 + 376) = Wipe.base) (index : regs 24 = piDst 1) :
    let live := PiRotate.result regs data
    PiStores.saved live data = LoopStoreValue.written data (25 + piDst 1) (live 12) (live 8) := by
  obtain ⟨_, _, _, _, _, ptr, _, _, b1, b2, b3, b5, b6, b7⟩ := PiRotate.output regs data
  dsimp only
  rw [PiStores.saved, ptr, index, base, b1, b2, b3, b5, b6, b7]
  rfl

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062f18 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 25 = Wipe.base ∧
    Frame.Represents final.data (written (ThetaWrite.written (absorbed input))) ∧
    resume (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, PiReady.Ready regs input prior ∧
      let live := PiRotate.result (PiSelect.registers prior.cpu.regs) prior.data
      final.data = PiStores.saved live prior.data ∧ final.cpu.regs = Wipe.called live 0x60062f14

set_option maxRecDepth 4096 in
theorem advance {fetch : Fetch} (select : PiSelect.Code fetch) (rotate : PiRotate.Code fetch)
    (stores : PiStores.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : PiReady.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 88 mid = some final ∧ Ready regs input final := by
  have witness := ready
  have pointer := PiPointer.saved stack ready
  obtain ⟨pc, top, dst, amount, zero, _, value, rep, keygen, _⟩ := ready
  let chosen := PiSelect.registers mid.cpu.regs
  have selected : chosen 2 = sp regs ∧ chosen 24 = piDst 1 ∧ chosen 27 = (rhoF 1).toUInt32 ∧
      pair (chosen 10) (chosen 11) = theta (ThetaWrite.written (absorbed input)) 1 (by decide) := by
    simpa [chosen, PiSelect.registers, zero] using And.intro top ⟨dst, amount, value⟩
  obtain ⟨spEq, index, shift, lane⟩ := selected
  have first := PiSelect.run select allowed mid.cpu.regs mid.data
  rw [← pc, ite_eq_left zero] at first
  have second := PiRotate.run rotate chosen mid.data (allowed := allowed)
    (by rw [spEq]; exact stack.words 94)
  have prefixRun := (RV32Memory.run_append first 18).trans second
  let live := PiRotate.result chosen mid.data
  obtain ⟨kept, _, _, _, base, ptr, _⟩ := PiRotate.output chosen mid.data
  rw [spEq, pointer] at base ptr
  rw [index] at ptr
  have last := PiStores.run stores runtime allowed live mid.data (by rw [show live 24 = address from ptr]; exact access permits)
  have rotated := PiRotation.computed chosen mid.data shift
  rw [lane] at rotated
  have updated : Frame.Represents (PiStores.saved live mid.data) (written (ThetaWrite.written (absorbed input))) := by
    have proof := LoopStoreValue.refines rep (show 25 + piDst 1 < 50 by decide) (live 12) (live 8)
    rw [show pair (live 12) (live 8) = _ from rotated] at proof
    exact (bytes chosen mid.data (by rw [spEq]; exact pointer) index).symm ▸ proof
  refine ⟨_, (RV32Memory.run_append prefixRun 64).trans last, rfl, kept.trans spEq, base,
    updated, ?_, mid, witness, rfl, rfl⟩
  rw [LaneResume.recover rep] at keygen
  rw [LaneResume.recover updated, source]
  exact keygen

end LeanKey.Machine.PiWrite

#print axioms LeanKey.Machine.PiWrite.source
#print axioms LeanKey.Machine.PiWrite.access
#print axioms LeanKey.Machine.PiWrite.bytes
#print axioms LeanKey.Machine.PiWrite.advance
