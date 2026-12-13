import verification.RV32ThetaLane
import verification.RV32ThetaStores

set_option autoImplicit false

namespace LeanKey.Machine.ThetaWrite

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart LaneXor

def written (buf : Buf) := st buf 25 (theta buf 0 (by decide)) (by decide)

def resume (current : Buf) :=
  let mixed := chiF (trp current 1) 0
  LaneResume.afterPermute (roundsF (st mixed 0 (ld mixed 0 (by decide) ^^^ rcF 0) (by decide)) 1)

theorem source (buf : Buf) : resume (written buf) = LaneResume.afterAbsorb buf := by
  rw [LaneResume.afterAbsorb, permute, roundsF, ite_eq_left (by decide), trp, dite_eq_left (by decide)]
  rfl

set_option maxRecDepth 4096 in
theorem bytes (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    let live := ThetaXor.result regs data
    ThetaStores.saved live data = LoopStoreValue.written data 25 (live 9) (live 8) := by rfl

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062e5a ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    final.cpu.regs 21 = 0 ∧ Frame.Represents final.data (written (absorbed input)) ∧
    resume (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, ThetaParity.Ready regs input prior ∧
      let live := ThetaXor.result prior.cpu.regs prior.data
      final.data = ThetaStores.saved live prior.data ∧ final.cpu.regs = ThetaStores.registers live

set_option maxRecDepth 4096 in
theorem advance {fetch : Fetch} (mix : ThetaXor.Code fetch) (stores : ThetaStores.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : ThetaParity.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 103 mid = some final ∧ Ready regs input final := by
  have value := ThetaLane.computed ready
  have witness := ready
  obtain ⟨pc, top, base, _, rep, keygen, _⟩ := ready
  have first := ThetaXor.run mix mid.cpu.regs mid.data
    (ThetaXor.access (allowed := allowed) (regs := mid.cpu.regs) (by rw [top]; exact stack.words))
  rw [← pc] at first
  let live := ThetaXor.result mid.cpu.regs mid.data
  have kept := ThetaXor.preserved mid.cpu.regs mid.data
  have second := ThetaStores.run stores runtime allowed permits live mid.data (kept.2.trans base)
  have updated : Frame.Represents (ThetaStores.saved live mid.data) (written (absorbed input)) := by
    have proof := LoopStoreValue.refines rep (show (25 : UInt32) < 50 by decide) (live 9) (live 8)
    rw [show pair (live 9) (live 8) = _ from value] at proof
    exact (bytes mid.cpu.regs mid.data).symm ▸ proof
  refine ⟨_, (RV32Memory.run_append first 73).trans second, rfl, kept.1.trans top, kept.2.trans base,
    rfl, updated, ?_, mid, witness, rfl, rfl⟩
  rw [LaneResume.recover rep] at keygen
  rw [LaneResume.recover updated, source]
  exact keygen

end LeanKey.Machine.ThetaWrite

#print axioms LeanKey.Machine.ThetaWrite.source
#print axioms LeanKey.Machine.ThetaWrite.bytes
#print axioms LeanKey.Machine.ThetaWrite.advance
