import verification.RV32ChiEntry
import verification.RV32ChiTail

set_option autoImplicit false

namespace LeanKey.Machine.ChiSave

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast RoundsStack RhoPointers

def Ready (top : UInt32) (index : Lane) (buf : Buf) (value : UInt64) (state : Machine) : Prop :=
  let r := state.cpu.regs
  state.cpu.pc = 0x60063e64 ∧ r 2 = top ∧ r 24 = Wipe.base ∧ r 19 = ChiEntry.ptr index ∧
  r 22 = lane index + 1 ∧ r 23 = lane index + 27 ∧
  RV32Word.load state.data (top + 364) = lane index + 1 ∧
  RV32Word.load state.data (top + 368) = lane index + 2 ∧ RoundState.Pointers top state.data ∧
  Frame.Represents state.data buf ∧ LaneXor.pair (r 9) (r 8) = value

def Exit (top : UInt32) (buf : Buf) (final : Machine) : Prop :=
  final.cpu.pc = 0x60063f14 ∧ final.cpu.regs 2 = top ∧ final.cpu.regs 24 = Wipe.base ∧
  RoundState.Pointers top final.data ∧ Frame.Represents final.data buf

def written (index : Lane) (buf : Buf) (value : UInt64) :=
  st buf (lane index) value (UInt32.lt_trans (PiView.bound index) (by decide))

private theorem addresses : ∀ i : Lane, ∀ b : Fin 8,
    let addr := ChiTail.addr (ChiEntry.ptr i) b
    Wipe.base ≤ addr ∧ addr < Wipe.limit ∧
    addr = Wipe.base + UInt32.ofNat (8 * (lane i).toNat + b.val) := by decide +kernel

private theorem bytes {live : Reg → UInt32} (index : Lane) (ptr : live 19 = ChiEntry.ptr index)
    (data : RV32Memory.Bytes) :
    ChiTail.saved live data = LoopStoreValue.written data (lane index) (live 9) (live 8) := by
  unfold ChiTail.saved ChiTail.firstSeven LoopStoreValue.written
  rw [ptr]
  dsimp only
  have byte (k : Nat) (small : k < 8) :
      ChiTail.addr (ChiEntry.ptr index) ⟨k, small⟩ =
        Wipe.base + UInt32.ofNat (8 * (lane index).toNat + k) := (addresses index ⟨k, small⟩).2.2
  rw [← byte 0 (by decide), ← byte 1 (by decide), ← byte 2 (by decide), ← byte 3 (by decide),
    ← byte 4 (by decide), ← byte 5 (by decide), ← byte 6 (by decide), ← byte 7 (by decide)]
  rfl

private theorem unchanged {live : Reg → UInt32} (index : Lane) (ptr : live 19 = ChiEntry.ptr index)
    (data : RV32Memory.Bytes) {addr : UInt32} (above : Wipe.limit ≤ addr) :
    ChiTail.saved live data addr = data addr := by
  have diff (b : Fin 8) : addr ≠ ChiTail.addr (ChiEntry.ptr index) b :=
    Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (addresses index b).2.1 above))
  simp only [ChiTail.saved, ChiTail.firstSeven, ptr, RV32Memory.put,
    ite_eq_right (diff 0), ite_eq_right (diff 1), ite_eq_right (diff 2), ite_eq_right (diff 3),
    ite_eq_right (diff 4), ite_eq_right (diff 5), ite_eq_right (diff 6), ite_eq_right (diff 7)]

private theorem counts : ∀ i : Lane,
    (lane i + 27 + 1 = 52 ↔ ¬i.val + 1 < 24) ∧
    (∀ h : i.val + 1 < 24, let next : Lane := ⟨i.val + 1, h⟩
      ChiEntry.ptr i + 8 = ChiEntry.ptr next ∧ lane i + 1 = lane next) ∧
    lane i + 2 + 1 = lane i + 1 + 2 ∧ lane i + 27 + 1 = lane i + 1 + 27 := by decide +kernel

theorem advance {fetch : Fetch} (code : ChiTail.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {value : UInt64} {mid : Machine} (ready : Ready (sp regs) index buf value mid) :
    ∃ final, RV32Memory.run fetch allowed 87 mid = some final ∧
      (∀ slot : UInt32, slot ≤ 428 → RV32Word.load final.data (sp regs + slot) =
        RV32Word.load mid.data (sp regs + slot)) ∧
      if more : index.val + 1 < 24 then
        ChiEntry.Entry (sp regs) ⟨index.val + 1, more⟩ (written index buf value) final
      else Exit (sp regs) (written index buf value) final := by
  obtain ⟨pc, top, base, ptr, next, count, slot364, slot368, slots, rep, pair⟩ := ready
  have above (slot : UInt32) (small : slot ≤ 428) (j : Fin 4) :
      Wipe.limit ≤ sp regs + slot + j.val.toUInt32 := by
    rw [UInt32.add_assoc]
    apply stack.apart
    change slot.toNat ≤ 428 at small
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.reduceToNat]
    omega
  have access : ChiTail.Access allowed mid.cpu.regs := by
    refine ⟨fun b => ?_, ?_, ?_⟩
    · rw [ptr]; exact permits _ (addresses index b).1 (addresses index b).2.1
    · rw [top]; exact stack.words 91
    · rw [top]; exact stack.words 92
  have apart : ChiTail.Apart mid.cpu.regs := by
    intro slot which j b
    rw [top, ptr]
    apply Ne.symm
    apply UInt32.ne_of_lt
    apply UInt32.lt_of_lt_of_le (addresses index b).2.1
    apply above slot _ j
    rcases which with rfl | rfl <;> decide
  have ran := ChiTail.run code runtime allowed mid.cpu.regs mid.data access apart
  rw [← pc] at ran
  have kept (slot : UInt32) (small : slot ≤ 428) :
      RV32Word.load (ChiTail.saved mid.cpu.regs mid.data) (sp regs + slot) =
        RV32Word.load mid.data (sp regs + slot) := by
    have byte (j : Fin 4) := unchanged index ptr mid.data (above slot small j)
    apply RV32Word.load_congr
    · simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using byte 0
    · exact byte 1
    · exact byte 2
    · exact byte 3
  have restored : RoundState.Pointers (sp regs) (ChiTail.saved mid.cpu.regs mid.data) := by
    unfold RoundState.Pointers at slots ⊢
    simpa (disch := decide) only [kept] using slots
  have updated : Frame.Represents (ChiTail.saved mid.cpu.regs mid.data) (written index buf value) := by
    rw [bytes index ptr, written, ← pair]
    exact LoopStoreValue.refines rep _ _ _
  refine ⟨_, ran, kept, ?_⟩
  split
  · rename_i more
    obtain ⟨ptrNext, laneNext⟩ := (counts index).2.1 more
    refine ⟨?_, top, base, ?_, next.trans laneNext, ?_, ?_, ?_, restored, updated⟩
    · change (if mid.cpu.regs 23 + 1 = 52 then _ else _) = _
      simp only [count, (counts index).1, more, not_true_eq_false, ite_false]
    · change mid.cpu.regs 19 + 8 = _
      rw [ptr, ptrNext]
    · change RV32Word.load mid.data (mid.cpu.regs 2 + 368) + 1 = mid.cpu.regs 22 + 2
      rw [top, slot368, next, (counts index).2.2.1]
    · change RV32Word.load mid.data (mid.cpu.regs 2 + 364) + 1 = mid.cpu.regs 22 + 1
      rw [top, slot364, next]
    · change mid.cpu.regs 23 + 1 = mid.cpu.regs 22 + 27
      rw [count, next, (counts index).2.2.2]
  · rename_i done
    refine ⟨?_, top, base, restored, updated⟩
    change (if mid.cpu.regs 23 + 1 = 52 then _ else _) = _
    simp only [count, (counts index).1.mpr done, ite_true]

end LeanKey.Machine.ChiSave

#print axioms LeanKey.Machine.ChiSave.advance
