import verification.RV32RhoSaved
import verification.RV32RhoIndex
import verification.RV32RhoStart
import verification.RV32ThetaWrite

set_option autoImplicit false

namespace LeanKey.Machine.RhoEntry

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart

theorem outside (live : Frame.Regs) (data : RV32Memory.Bytes) (addr : UInt32) (high : Wipe.limit ≤ addr) :
    ThetaStores.saved live data addr = data addr := by
  have different (offset : UInt32) (bound : Wipe.base + offset < Wipe.limit) :
      addr ≠ Wipe.base + offset := Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le bound high))
  simp (disch := decide) only [ThetaStores.saved, RV32Memory.put, different, ↓reduceIte]

theorem multiplier {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : ThetaWrite.Ready regs input mid) :
    RV32Word.load mid.data (sp regs + 372) = 0xcccccccd := by
  obtain ⟨_, _, _, _, _, _, prior, parity, saved, _⟩ := ready
  rw [saved, ← RhoSaved.parity parity]
  apply RV32Word.load_congr <;> apply outside
  all_goals try rw [UInt32.add_assoc]
  all_goals exact stack.apart _ (by decide)

theorem indices (live : Frame.Regs) (data : RV32Memory.Bytes)
    (word : RV32Word.load data (live 2 + 372) = 0xcccccccd) :
    let final := RhoStart.registers live data
    final 20 = (live 23 / 5) * 40 ∧ final 9 = (live 25 / 5) * 40 ∧
    8 * live 23 + final 22 = 8 * (live 23 % 5) ∧ 8 * live 25 + final 8 = 8 * (live 25 % 5) := by
  simp only [RhoStart.registers, word]
  exact ⟨congrArg (· * 40) (RhoIndex.quotient _), congrArg (· * 40) (RhoIndex.quotient _),
    RhoIndex.remainder _, RhoIndex.remainder _⟩

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062f5c ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    final.cpu.regs 18 = 1 ∧ final.cpu.regs 21 = 0 ∧ final.cpu.regs 20 = 0 ∧
    final.cpu.regs 9 = 40 ∧ final.cpu.regs 22 = 0 ∧ final.cpu.regs 8 = 0xffffffd8 ∧
    Frame.Represents final.data (ThetaWrite.written (absorbed input)) ∧
    ThetaWrite.resume (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, ThetaWrite.Ready regs input prior ∧ final.data = prior.data ∧
      final.cpu.regs = RhoStart.registers (RhoStart.initial prior.cpu.regs) prior.data

theorem advance {fetch : Fetch} (code : RhoStart.Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaWrite.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 16 mid = some final ∧ Ready regs input final := by
  have word := multiplier stack ready
  have witness := ready
  obtain ⟨pc, top, base, zero, rep, keygen, _⟩ := ready
  have ran := RhoStart.run code allowed mid.cpu.regs mid.data (by rw [top]; exact stack.words 93)
  rw [← pc] at ran
  refine ⟨_, ran, rfl, top, base, rfl, zero, ?_, ?_, ?_, ?_, rep, keygen, mid, witness, rfl, rfl⟩
  all_goals simp [RhoStart.registers, RhoStart.bodyRegs, RhoStart.initial, top, word, RhoIndex.quotient]

end LeanKey.Machine.RhoEntry

#print axioms LeanKey.Machine.RhoEntry.outside
#print axioms LeanKey.Machine.RhoEntry.multiplier
#print axioms LeanKey.Machine.RhoEntry.indices
#print axioms LeanKey.Machine.RhoEntry.advance
