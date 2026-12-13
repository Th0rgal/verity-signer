import verification.RV32ThetaLane
import verification.RV32ThetaStores

set_option autoImplicit false

namespace LeanKey.Machine.ThetaWrite

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack LaneXor

def written (buf : Buf) := st buf 25 (theta buf 0 (by decide)) (by decide)

theorem outside (live : Frame.Regs) (data : RV32Memory.Bytes) (addr : UInt32) (high : Wipe.limit ≤ addr) :
    ThetaStores.saved live data addr = data addr := by
  have different (offset : UInt32) (bound : Wipe.base + offset < Wipe.limit) :
      addr ≠ Wipe.base + offset := Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le bound high))
  simp (disch := decide) only [ThetaStores.saved, RV32Memory.put, different, ↓reduceIte]

set_option maxRecDepth 4096 in
theorem bytes (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    let live := ThetaXor.result regs data
    ThetaStores.saved live data = LoopStoreValue.written data 25 (live 9) (live 8) := by rfl

def Ready (regs : Frame.Regs) (input : RoundState.Input) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062e5a ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    final.cpu.regs 21 = 0 ∧ Frame.Represents final.data (written input.buf) ∧
    RoundState.Words (sp regs) input final.data ∧
    ∃ prior, ThetaParity.Ready regs input prior ∧
      let live := ThetaXor.result prior.cpu.regs prior.data
      final.data = ThetaStores.saved live prior.data ∧ final.cpu.regs = ThetaStores.registers live

set_option maxRecDepth 4096 in
theorem advance {fetch : Fetch} (mix : ThetaXor.Code fetch) (stores : ThetaStores.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : RoundState.Input} {mid : RV32Memory.Machine} (ready : ThetaParity.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 103 mid = some final ∧ Ready regs input final := by
  have value := ThetaLane.computed ready
  have witness := ready
  obtain ⟨pc, top, base, _, rep, frame, _⟩ := ready
  have first := ThetaXor.run mix mid.cpu.regs mid.data
    (ThetaXor.access (allowed := allowed) (regs := mid.cpu.regs) (by rw [top]; exact stack.words))
  rw [← pc] at first
  let live := ThetaXor.result mid.cpu.regs mid.data
  have kept := ThetaXor.preserved mid.cpu.regs mid.data
  have second := ThetaStores.run stores runtime allowed permits live mid.data (kept.2.trans base)
  have updated : Frame.Represents (ThetaStores.saved live mid.data) (written input.buf) := by
    have proof := LoopStoreValue.refines rep (show (25 : UInt32) < 50 by decide) (live 9) (live 8)
    rw [show pair (live 9) (live 8) = _ from value] at proof
    exact (bytes mid.cpu.regs mid.data).symm ▸ proof
  refine ⟨_, (RV32Memory.run_append first 73).trans second, rfl, kept.1.trans top, kept.2.trans base,
    rfl, updated, ?_, mid, witness, rfl, rfl⟩
  have same (off : UInt32) (fits : off.toNat ≤ 428) :
      RV32Word.load (ThetaStores.saved live mid.data) (sp regs + off) =
        RV32Word.load mid.data (sp regs + off) := by
    apply RV32Word.load_congr <;> apply outside
    all_goals try rw [UInt32.add_assoc]
    all_goals apply stack.apart
    all_goals simp (config := { ground := true }) only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
    all_goals omega
  apply RoundState.transfer frame
  · simpa (disch := decide) only [RoundState.Pointers, same] using frame.1.1
  · intro off bound
    exact same off (bound.elim (fun h => Nat.le_trans h (by decide)) And.right)

end LeanKey.Machine.ThetaWrite

#print axioms LeanKey.Machine.ThetaWrite.outside
#print axioms LeanKey.Machine.ThetaWrite.bytes
#print axioms LeanKey.Machine.ThetaWrite.advance
