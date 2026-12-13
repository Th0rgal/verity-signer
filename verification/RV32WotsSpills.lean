import verification.RV32WotsHead
import verification.RV32WotsLoad

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanKey.Machine.WotsSpills

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def offset (pos : Fin 12) : UInt32 :=
  [16, 28, 60, 68, 64, 56, 52, 48, 44, 40, 36, 32][pos.val]'(by simp)

def value (pos : Fin 12) : UInt32 :=
  if pos = 0 then 0 else if pos = 1 then 3266 else if pos = 2 then Wipe.base + 2047
  else Wipe.base + (3238 + pos.val.toUInt32)

def Saved (data : RV32Memory.Bytes) (count : Nat) :=
  ∀ pos : Fin 12, pos.val < count + 3 → RV32Word.load data (0x611fff00 + offset pos) = value pos

private theorem separate : ∀ pos : Fin 12, ∀ idx : Fin 9, pos.val < idx.val + 3 →
    ∀ first second : Fin 4, XorFrame.byteOffset (offset pos) first ≠
      XorFrame.byteOffset (WotsLoad.slot idx) second := by decide +kernel

private theorem stackLayout : ∀ idx : Fin 9, let index := idx.val.toUInt32 + 1
    WotsLoad.slot idx ≤ 68 ∧ wordAllowed Frame.sampleRam (0x611fff00 + WotsLoad.slot idx) = true ∧
    3266 + (idx.val.toUInt32 - 25) + Wipe.base = Wipe.base + (3240 + index) ∧
    741 + idx.val.toUInt32 = 740 + index ∧ (3240 + index).toNat < arena ∧
    (740 + index).toNat < arena ∧ Frame.sampleRam (Wipe.base + (3240 + index)) = true ∧
    Frame.sampleRam (Wipe.base + (740 + index)) = true ∧ Wipe.base + (740 + index) < Wipe.limit ∧
    index < 18 ∧ 0x600661c0 + 40 * idx.val.toUInt32 + 40 = 0x600661c0 + 40 * index ∧
    ∀ delta : Fin 4, 0x611fff00 + WotsLoad.slot idx + delta.val.toUInt32 < 0x611fff48 := by
  decide +kernel

private theorem save {data : RV32Memory.Bytes} (idx : Fin 9) (prior : Saved data idx.val)
    (byte : UInt8) : Saved (RV32Memory.put (RV32Word.store data (0x611fff00 + WotsLoad.slot idx)
      (Wipe.base + (3240 + (idx.val.toUInt32 + 1)))) (Wipe.base + (740 + (idx.val.toUInt32 + 1))) byte)
      (idx.val + 1) := by
  intro pos bound
  have apart : ∀ pos : Fin 12, ∀ idx : Fin 9, ∀ delta : Fin 4,
      0x611fff00 + offset pos + delta.val.toUInt32 ≠ Wipe.base + (740 + (idx.val.toUInt32 + 1)) := by
    decide +kernel
  have drop (mem : RV32Memory.Bytes) : RV32Word.load (RV32Memory.put mem
      (Wipe.base + (740 + (idx.val.toUInt32 + 1))) byte) (0x611fff00 + offset pos) =
      RV32Word.load mem (0x611fff00 + offset pos) := by
    apply RV32Word.load_congr <;> apply ite_eq_right
    · simpa only [show (0 : Fin 4).val.toUInt32 = 0 by rfl, UInt32.add_zero] using apart pos idx 0
    all_goals first | exact apart pos idx 1 | exact apart pos idx 2 | exact apart pos idx 3
  rw [drop]
  by_cases earlier : pos.val < idx.val + 3
  · rw [XorFrame.load_other _ _ _ _ _ (separate pos idx earlier)]; exact prior pos earlier
  have atSlot : ∀ pos : Fin 12, ∀ idx : Fin 9, pos.val = idx.val + 3 →
      offset pos = WotsLoad.slot idx ∧ value pos = Wipe.base + (3240 + (idx.val.toUInt32 + 1)) := by
    decide +kernel
  obtain ⟨slot, addr⟩ := atSlot pos idx (by omega)
  rw [slot, addr, RV32Word.load_store]

def Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (count : Nat) (final : Machine) :=
  final.cpu.pc = 0x600661c0 + 40 * count.toUInt32 ∧ final.cpu.regs 2 = 0x611fff00 ∧
  final.cpu.regs 9 = 3266 ∧ final.cpu.regs 18 = Wipe.base ∧ final.cpu.regs 20 = 0 ∧
  Saved final.data count ∧ Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  WotsHead.afterLoad (copyLoop (LaneResume.snapshot final.data) 3240 740 18 (count.toUInt32 + 1)) = wotsChains input false 0 ∧
  ∃ prior, WotsEntry.Ready regs input origin prior ∧ ∀ addr, 0x611fff48 ≤ addr → final.data addr = prior.data addr

theorem advance {fetch : Fetch} (code : ∀ idx : Fin 9, WotsLoad.Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {regs : Frame.Regs} {origin : Machine} {mid : Machine} {input : Buf}
    (ready : WotsHead.Ready regs input origin mid) (count : Nat) (bound : count ≤ 9) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam (21 * count) mid = some final ∧ Ready regs input origin count final := by
  induction count with
  | zero =>
    obtain ⟨pc, top, off, base, index, rep, source, first, second, mode, rest⟩ := ready
    refine ⟨mid, rfl, pc, top, off, base, index, ?_, ?_, source, rest⟩
    · intro pos fits
      have cases : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
      rcases cases with eq | eq | eq <;> subst pos
      · exact mode
      · exact first
      · exact second
    · rw [LaneResume.recover rep]; exact rep
  | succ count ih =>
    obtain ⟨prior, ran, pc, top, off, base, index, saved, rep, source, origin, entry, high⟩ := ih (by omega)
    let idx : Fin 9 := ⟨count, by omega⟩
    obtain ⟨fits, slot, addr, dest, src, dst, read, write, below, more, next, low⟩ := stackLayout idx
    have step := WotsLoad.run (code idx) runtime Frame.sampleRam prior.cpu.regs prior.data
      (by rw [top]; exact slot) (by rw [off, base, addr]; exact read) (by rw [base, dest]; exact write)
    dsimp only at step
    rw [top, off, base, addr, dest, next, ← pc] at step
    have spilled := WotsHead.stackStore rep (WotsLoad.slot idx) (Wipe.base + (3240 + (idx.val.toUInt32 + 1))) fits
    have byte := spilled _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at byte
    rw [byte] at step
    have stored := Frame.store_byte spilled _ (load (LaneResume.snapshot prior.data) (3240 + (idx.val.toUInt32 + 1))) dst
    rw [Nat.mul_succ]
    refine ⟨_, (RV32Memory.run_append ran 21).trans step, ?_, top, off, base, index, save idx saved _, ?_, ?_, origin, entry, ?_⟩
    · rw [show (count + 1).toUInt32 = count.toUInt32 + 1 from UInt32.ofNat_add count 1]
    · rw [LaneResume.recover stored]; exact stored
    · rw [LaneResume.recover stored, show (count + 1).toUInt32 = count.toUInt32 + 1 from UInt32.ofNat_add count 1]
      rw [copyLoop, dite_eq_left more] at source
      exact source
    · intro address above
      change RV32Memory.put _ _ _ address = _
      rw [RV32Memory.put, ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below
        (UInt32.le_trans (by decide) above)))), RV32Word.store_other, high address above]
      all_goals apply Ne.symm; apply UInt32.ne_of_lt; apply UInt32.lt_of_lt_of_le _ above
      · simpa only [show (0 : Fin 4).val.toUInt32 = 0 by rfl, UInt32.add_zero] using low 0
      all_goals first | exact low 1 | exact low 2 | exact low 3

end LeanKey.Machine.WotsSpills

#print axioms LeanKey.Machine.WotsSpills.advance
