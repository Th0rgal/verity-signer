import verification.RV32PiLoop
import verification.RV32PiView
import verification.RV32PiStores
import verification.RV32PiBack
import verification.RV32RoundKeep

set_option autoImplicit false

namespace LeanKey.Machine.PiSave

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RhoPointers LaneXor

def Ready (top : UInt32) (index : Lane) (buf : Buf) (state : RV32Memory.Machine) : Prop :=
  let r := state.cpu.regs
  state.cpu.pc = 0x60062ea4 ∧ r 2 = top ∧ r 18 = lane index + 4 ∧ r 21 = stride index ∧
  r 25 = Wipe.base ∧ r 26 = 2 * lane index ∧ RoundState.Pointers top state.data ∧
  RV32Word.load state.data (top + 28) = lane index ∧
  RV32Word.load state.data (top + 32) = lane index + 1 ∧ Frame.Represents state.data buf ∧
  r 24 = (piDst (lane index) <<< 3) + Wipe.base ∧
  pair (r 12) (r 8) = rotF (theta buf (lane index) (PiView.bound index)) (rhoF (lane index)) ∧
  r 19 = r 12 >>> 8 ∧ r 9 = r 12 >>> 16 ∧ r 27 = r 12 >>> 24 ∧
  r 23 = r 8 >>> 8 ∧ r 22 = r 8 >>> 16 ∧ r 20 = r 8 >>> 24

private def ptr (i : Lane) := (piDst (lane i) <<< 3) + Wipe.base

private theorem addresses : ∀ i : Lane, ∀ b : Fin 8,
    let addr := ptr i + (200 + b.val.toUInt32)
    Wipe.base ≤ addr ∧ addr < Wipe.limit ∧
    addr = Wipe.base + UInt32.ofNat (8 * (25 + piDst (lane i)).toNat + b.val) := by decide +kernel

private theorem savedAbove (i : Lane) (r : Frame.Regs) (data : RV32Memory.Bytes)
    (pointer : r 24 = ptr i) {addr : UInt32} (above : Wipe.limit ≤ addr) :
    PiStores.saved r data addr = data addr := by
  have diff (b : Fin 8) : addr ≠ ptr i + (200 + b.val.toUInt32) :=
    Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (addresses i b).2.1 above))
  simp only [PiStores.saved, pointer, RV32Memory.put]
  simp only [ite_eq_right (show addr ≠ ptr i + 200 from diff 0),
    ite_eq_right (show addr ≠ ptr i + 201 from diff 1),
    ite_eq_right (show addr ≠ ptr i + 202 from diff 2),
    ite_eq_right (show addr ≠ ptr i + 203 from diff 3),
    ite_eq_right (show addr ≠ ptr i + 204 from diff 4),
    ite_eq_right (show addr ≠ ptr i + 205 from diff 5),
    ite_eq_right (show addr ≠ ptr i + 206 from diff 6),
    ite_eq_right (show addr ≠ ptr i + 207 from diff 7)]

private theorem counts : ∀ i : Lane,
    (stride i + 8 = 192 ↔ lane i = 24) ∧ stride i + 8 = 8 * (lane i + 1 - 1) ∧
    lane i + 4 + 1 = lane i + 1 + 4 ∧ 2 * lane i + 2 = 2 * (lane i + 1) := by decide +kernel

theorem advanceKept {fetch : Fetch} (stores : PiStores.Code fetch) (back : PiBack.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine} (ready : Ready (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 75 mid = some final ∧ RoundKeep.Kept (sp regs) mid.data final.data ∧
      final.cpu.pc = (if lane index = 24 then 0x60063910 else 0x60062f34) ∧
      PiLoop.Counters (sp regs) (lane index + 1) final.cpu.regs ∧ RoundState.Pointers (sp regs) final.data ∧
      Frame.Represents final.data (st buf (25 + piDst (lane index))
        (rotF (theta buf (lane index) (PiView.bound index)) (rhoF (lane index)))
        (piDst_lt _ (PiView.bound index))) := by
  obtain ⟨pc, top, count18, step, base25, twice, slots, slot28, slot32, rep, pointer,
    value, b1, b2, b3, b5, b6, b7⟩ := ready
  change mid.cpu.regs 24 = ptr index at pointer
  have first := PiStores.run stores runtime allowed mid.cpu.regs mid.data (by
    rw [pointer]; exact fun b => permits _ (addresses index b).1 (addresses index b).2.1)
  rw [← pc] at first
  let data := PiStores.saved mid.cpu.regs mid.data
  have kept (pos : UInt32) (small : pos.toNat ≤ 428) :
      RV32Word.load data (sp regs + pos) = RV32Word.load mid.data (sp regs + pos) := by
    apply RV32Word.load_congr <;> apply savedAbove index _ _ pointer
    all_goals try rw [UInt32.add_assoc]
    all_goals apply stack.apart
    all_goals simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.reduceToNat]
    all_goals omega
  have last := PiBack.run back allowed (Wipe.called mid.cpu.regs 0x60062f14) data (by
    change RV32Memory.wordAllowed allowed (mid.cpu.regs 2 + 32) = true ∧
      RV32Memory.wordAllowed allowed (mid.cpu.regs 2 + 28) = true
    rw [top]; exact ⟨stack.words 8, stack.words 7⟩)
  have keep : RoundKeep.Kept (sp regs) mid.data data := fun pos bound => kept pos (by rcases bound with h | h <;> omega)
  refine ⟨_, (RV32Memory.run_append first 11).trans last, keep, ?_, ?_, ?_, ?_⟩
  · change (if mid.cpu.regs 21 + 8 = 192 then _ else _) = _
    simp only [step, (counts index).1]
  · simp only [PiLoop.Counters, PiBack.registers, Wipe.called]
    refine ⟨top, ?_, ?_, ?_, base25, ?_, ?_⟩
    · change RV32Word.load data (mid.cpu.regs 2 + 28) + 1 = _
      rw [top, kept 28 (by decide), slot28]
    · change mid.cpu.regs 21 + 8 = _
      rw [step]; exact (counts index).2.1
    · change RV32Word.load data (mid.cpu.regs 2 + 32) + 1 = _
      rw [top, kept 32 (by decide), slot32]
    · change mid.cpu.regs 18 + 1 = _
      rw [count18]; exact (counts index).2.2.1
    · change mid.cpu.regs 26 + 2 = _
      rw [twice]; exact (counts index).2.2.2
  · change RoundState.Pointers (sp regs) data
    unfold RoundState.Pointers at slots ⊢
    simpa (disch := decide) only [kept] using slots
  · have bytes : data = LoopStoreValue.written mid.data (25 + piDst (lane index))
        (mid.cpu.regs 12) (mid.cpu.regs 8) := by
      unfold data PiStores.saved LoopStoreValue.written
      rw [pointer, b1, b2, b3, b5, b6, b7]
      dsimp only
      have byte (k : Nat) (small : k < 8) :
          ptr index + (200 + k).toUInt32 =
            Wipe.base + UInt32.ofNat (8 * (25 + piDst (lane index)).toNat + k) := by
        rw [show (200 + k).toUInt32 = 200 + k.toUInt32 from UInt32.ofNat_add 200 k]
        exact (addresses index ⟨k, small⟩).2.2
      rw [← byte 0 (by decide), ← byte 1 (by decide), ← byte 2 (by decide), ← byte 3 (by decide),
        ← byte 4 (by decide), ← byte 5 (by decide), ← byte 6 (by decide), ← byte 7 (by decide)]
      rfl
    have updated := LoopStoreValue.refines rep (piDst_lt _ (PiView.bound index))
      (mid.cpu.regs 12) (mid.cpu.regs 8)
    rw [← bytes, value] at updated
    exact updated

theorem advance {fetch : Fetch} (stores : PiStores.Code fetch) (back : PiBack.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine} (ready : Ready (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 75 mid = some final ∧
      final.cpu.pc = (if lane index = 24 then 0x60063910 else 0x60062f34) ∧
      PiLoop.Counters (sp regs) (lane index + 1) final.cpu.regs ∧ RoundState.Pointers (sp regs) final.data ∧
      Frame.Represents final.data (st buf (25 + piDst (lane index))
        (rotF (theta buf (lane index) (PiView.bound index)) (rhoF (lane index)))
        (piDst_lt _ (PiView.bound index))) := by
  obtain ⟨final, ran, _, result⟩ := advanceKept stores back runtime permits stack ready
  exact ⟨final, ran, result⟩

end LeanKey.Machine.PiSave

#print axioms LeanKey.Machine.PiSave.advance

#print axioms LeanKey.Machine.PiSave.advanceKept
