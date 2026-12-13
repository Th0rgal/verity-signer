import verification.RV32RoundBegin
import verification.RV32RoundsRead
import verification.RV32RoundsPack

set_option autoImplicit false

namespace LeanKey.Machine.RoundsLane

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack _root_.Spec.Fast

def joined (data : RV32Memory.Bytes) (top : UInt32) : UInt64 :=
  (RV32Word.load data (top + 368)).toUInt64 ||| ((RV32Word.load data (top + 364)).toUInt64 <<< 32)

theorem value {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf)
    (top : live 2 = sp regs) (first : live 18 = (at_ buf 0).toUInt32) :
    joined (RoundsPack.saved (RoundsRead.registers live data) data) (sp regs) = ld buf 0 (by decide) := by
  have slot : RoundsRead.registers live data 2 = sp regs := top
  unfold joined RoundsPack.saved RoundsPack.savedLow
  rw [slot, RV32Word.load_store, XorFrame.load_other _ _ 364 368 _ (by decide), RV32Word.load_store]
  unfold RoundsPack.high RoundsPack.savedLow
  rw [slot, unchanged stack.apart (by decide) (by decide)]
  have bytes (pos : Nat) (fits : pos < arena) := rep pos fits
  have byteAt (pos : UInt32) (fits : pos < 8) : data (Wipe.base + pos) = at_ buf pos.toNat := by
    have bound : pos.toNat < 8 := fits
    simpa only [UInt32.ofNat_toNat] using bytes pos.toNat (Nat.lt_trans bound (by decide))
  simp (disch := decide) only [RoundsPack.low, RoundsRead.registers, Wipe.called,
    ↓reduceIte, first, byteAt, UInt32.reduceToNat]
  simp (config := { ground := true }) only [↓reduceIte]
  refine Eq.trans ?_ ((PackWords.join (at_ buf 0) (at_ buf 1) (at_ buf 2) (at_ buf 3)
    (at_ buf 4) (at_ buf 5) (at_ buf 6) (at_ buf 7)).trans ?_)
  · have swap (left right rest : UInt32) : left ||| (right ||| rest) = right ||| (left ||| rest) := by
      rw [← UInt32.or_assoc, UInt32.or_comm left right, UInt32.or_assoc]
    simp only [UInt32.or_assoc, swap, UInt32.or_comm]
  · simp only [ld, byte, uget_at]
    simp (disch := decide) only [off (show (0 : UInt32) < 50 by decide)]
    rw [show (8 * (0 : UInt32).toUInt64) = 0 from rfl, UInt64.shiftLeft_zero]
    rfl

def Ready (regs : Frame.Regs) (input : RoundState.Input) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60062642 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 24 = Wipe.base ∧
    joined final.data (sp regs) = ld input.buf 0 (by decide) ∧
    Frame.Represents final.data input.buf ∧
    RoundState.Words (sp regs) input final.data ∧
    ∃ prior, RoundBegin.Ready (sp regs) input prior ∧
      let live := RoundsRead.registers prior.cpu.regs prior.data
      final.data = RoundsPack.saved live prior.data ∧ final.cpu.regs = RoundsPack.registers live prior.data

theorem advance {fetch : Fetch} (read : RoundsRead.Code fetch) (pack : RoundsPack.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : RoundState.Input} {mid : RV32Memory.Machine} (ready : RoundBegin.Ready (sp regs) input mid) :
    ∃ final, RV32Memory.run fetch allowed 77 mid = some final ∧ Ready regs input final := by
  have witness := ready
  obtain ⟨pc, top, base, first, rep, frame⟩ := ready
  have reads := RoundsRead.run read runtime allowed mid.cpu.regs mid.data base permits
  rw [← pc] at reads
  let live := RoundsRead.registers mid.cpu.regs mid.data
  have slot : live 2 = sp regs := top
  have access : RoundsPack.Access allowed (live 2) := by
    rw [slot]
    exact ⟨stack.words ⟨92, by decide⟩, permits _ (by decide) (by decide), stack.words ⟨91, by decide⟩⟩
  have stores := RoundsPack.run pack allowed live mid.data base access
  have intact : Frame.Represents (RoundsPack.saved live mid.data) input.buf := by
    intro pos fits
    have below := Frame.arena_bound pos fits
    unfold RoundsPack.saved RoundsPack.savedLow
    rw [slot, unchanged stack.apart (by decide) below, unchanged stack.apart (by decide) below]
    exact rep pos fits
  refine ⟨_, (RV32Memory.run_append reads 15).trans stores, rfl, slot, base,
    value stack _ _ _ rep top first, intact, ?_, mid, witness, rfl, rfl⟩
  unfold RoundsPack.saved RoundsPack.savedLow
  rw [slot]
  exact RoundState.store (RoundState.store frame 368 _ (by decide) (by decide)) 364 _ (by decide) (by decide)

end LeanKey.Machine.RoundsLane

#print axioms LeanKey.Machine.RoundsLane.value
#print axioms LeanKey.Machine.RoundsLane.advance
