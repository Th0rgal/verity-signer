import verification.RV32ThetaValue
import verification.RV32ThetaFinish

set_option autoImplicit false

namespace LeanKey.Machine.ThetaParity

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart ThetaValue LaneXor

def bytes (data : RV32Memory.Bytes) (offset : UInt32) := data (Wipe.base + offset)

theorem inputs {regs : Frame.Regs} {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaEntry.Ready regs input mid) :
    Inputs mid.cpu.regs (fun off => RV32Word.load mid.data (mid.cpu.regs 2 + off)) (bytes mid.data) := by
  obtain ⟨_, top, ptr, rep, _, prior, initial, same, live⟩ := ready
  rw [top, live, same]
  refine ⟨?_, same ▸ ptr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro index
  have fits : ∀ pos : Fin 27, (ByteLayout.offset pos).toNat < arena := by decide +kernel
  have byte := rep _ (fits index)
  rw [UInt32.ofNat_toNat, same] at byte
  dsimp only
  rw [initial.2.2.2.1 index, bytes, byte]

theorem limb_load (data : RV32Memory.Bytes) (off : UInt32) :
    limb (bytes data) off = RV32Word.load data (Wipe.base + off) := by
  simp only [limb, bytes, PackedWord.word, RV32Word.load, UInt32.add_assoc]

theorem rotated {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    {live : Frame.Regs} {top : UInt32} (output : Output live top (bytes data)) :
    pair (ThetaFinish.registers live data 10) (ThetaFinish.registers live data 12) =
      rotF (col buf 1 (by decide)) 1 := by
  obtain ⟨_, _, lo, hi, last, b172, b173, b174⟩ := output
  have packed : ThetaFinish.packed live data = limb (bytes data) 172 := by
    rw [ThetaFinish.packed, b172, b173, b174, limb, PackedWord.low]; rfl
  rw [ThetaFinish.rotated, lo, hi, last, packed]
  change Keccak.rot (pair (((limb (bytes data) 8 ^^^ limb (bytes data) 48) ^^^
    (limb (bytes data) 88 ^^^ limb (bytes data) 128)) ^^^ limb (bytes data) 168)
    (((limb (bytes data) 12 ^^^ limb (bytes data) 52) ^^^
    (limb (bytes data) 92 ^^^ limb (bytes data) 132)) ^^^ limb (bytes data) 172)) 1 = _
  simp only [pair_xor, limb_load]
  have lane (index : UInt32) (bound : index < 25) :
      pair (RV32Word.load data (Wipe.base + 8 * index))
        (RV32Word.load data (Wipe.base + (8 * index + 4))) =
        ld buf index (UInt32.lt_trans bound (by decide)) := RoundsColumnValue.load rep index bound
  unfold col
  rw [← lane 1 (by decide), ← lane (1 + 5) (by decide), ← lane (1 + 10) (by decide),
    ← lane (1 + 15) (by decide), ← lane (1 + 20) (by decide)]
  simp only [UInt64.xor_assoc]
  rfl

def Ready (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062d74 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    pair (final.cpu.regs 10) (final.cpu.regs 12) = rotF (col (absorbed input) 1 (by decide)) 1 ∧
    Frame.Represents final.data (absorbed input) ∧
    LaneResume.afterAbsorb (LaneResume.snapshot final.data) = keygenF input ∧
    ∃ prior, ThetaEntry.Ready regs input prior ∧ final.data = prior.data ∧
      final.cpu.regs = ThetaFinish.registers (ThetaBlock.result prior.cpu.regs prior.data) prior.data

set_option maxRecDepth 4096 in
theorem advance {fetch : Fetch} (block : ThetaBlock.Code fetch) (finish : ThetaFinish.Code fetch)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaEntry.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 103 mid = some final ∧ Ready regs input final := by
  have output : Output (ThetaBlock.result mid.cpu.regs mid.data) (mid.cpu.regs 2) (bytes mid.data) :=
    compute _ _ _ (inputs ready)
  have witness := ready
  obtain ⟨pc, top, _, rep, keygen, _⟩ := ready
  have first := ThetaBlock.run block mid.cpu.regs mid.data
    (ThetaBlock.access (allowed := allowed) (regs := mid.cpu.regs) (by rw [top]; exact stack.words))
  rw [← pc] at first
  have second := ThetaFinish.run finish allowed (ThetaBlock.result mid.cpu.regs mid.data) mid.data
    output.2.1 (permits _ (by decide) (by decide))
  have keep (live : Frame.Regs) : ThetaFinish.registers live mid.data 2 = live 2 ∧
      ThetaFinish.registers live mid.data 24 = live 24 := ⟨rfl, rfl⟩
  have kept := keep (ThetaBlock.result mid.cpu.regs mid.data)
  exact ⟨_, (RV32Memory.run_append first 15).trans second, rfl, kept.1.trans (output.1.trans top),
    kept.2.trans output.2.1,
    rotated rep output, rep, keygen, mid, witness, rfl, rfl⟩

end LeanKey.Machine.ThetaParity

#print axioms LeanKey.Machine.ThetaParity.inputs
#print axioms LeanKey.Machine.ThetaParity.limb_load
#print axioms LeanKey.Machine.ThetaParity.rotated
#print axioms LeanKey.Machine.ThetaParity.advance
