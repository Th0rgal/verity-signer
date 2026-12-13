import verification.RV32WotsSpills
import verification.RV32WotsPointers
import verification.RV32WotsInvoke

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanKey.Machine.WotsWindow

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast WotsPointers

def Pointers (live : Frame.Regs) (count : Nat) :=
  ∀ pos : Fin 7, pos.val < count → live (pointer pos) = Wipe.base + (3250 + pos.val.toUInt32)

private theorem layout : ∀ idx : Fin 7, let index := 10 + idx.val.toUInt32
    pointer idx ≠ 2 ∧ pointer idx ≠ 9 ∧ pointer idx ≠ 18 ∧ pointer idx ≠ 20 ∧
    3266 + delta idx + Wipe.base = Wipe.base + (3240 + index) ∧
    3240 + index = 3250 + idx.val.toUInt32 ∧ dst idx = 740 + index ∧
    (3240 + index).toNat < arena ∧ (740 + index).toNat < arena ∧
    Frame.sampleRam (Wipe.base + (3240 + index)) = true ∧
    Frame.sampleRam (Wipe.base + (740 + index)) = true ∧ Wipe.base + (740 + index) < Wipe.limit ∧
    index < 18 ∧ pc idx + 38 = 0x60066328 + 38 * (idx.val + 1).toUInt32 ∧
    10 + (idx.val + 1).toUInt32 = index + 1 := by decide +kernel

private theorem keep {live : Frame.Regs} (idx : Fin 7) (byte : UInt8) (prior : Pointers live idx.val)
    (base : live 18 = Wipe.base) (off : live 9 = 3266) : Pointers (registers idx live byte) (idx.val + 1) := by
  intro pos bound
  have disjoint : ∀ pos idx : Fin 7, pos.val < idx.val → pointer pos ≠ pointer idx ∧
      pointer pos ≠ 8 ∧ pointer pos ≠ 1 ∧ pointer pos ≠ 10 ∧ pointer pos ≠ 11 := by decide +kernel
  by_cases earlier : pos.val < idx.val
  · obtain ⟨diff, temp, link, arg, arg'⟩ := disjoint pos idx earlier
    simp only [registers, WotsLoad.result, Wipe.called, ↓reduceIte, diff, temp, link, arg, arg',
      prior pos earlier]
  have same : pos = idx := by omega
  subst pos
  simp only [registers, ↓reduceIte, WotsPointers.address, off, base, (layout idx).2.2.2.2.1, (layout idx).2.2.2.2.2.1]

def Window (input : Buf) (start : Machine) (count : Nat) (final : Machine) :=
  final.cpu.pc = 0x60066328 + 38 * count.toUInt32 ∧ final.cpu.regs 2 = 0x611fff00 ∧
  final.cpu.regs 9 = 3266 ∧ final.cpu.regs 18 = Wipe.base ∧ final.cpu.regs 20 = 0 ∧
  Pointers final.cpu.regs count ∧ Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  WotsHead.afterLoad (copyLoop (LaneResume.snapshot final.data) 3240 740 18 (10 + count.toUInt32)) = wotsChains input false 0 ∧
  ∀ addr, Wipe.limit ≤ addr → final.data addr = start.data addr

theorem advance {fetch : Fetch} (code : ∀ idx : Fin 7, Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {regs : Frame.Regs} {origin : Machine} {mid : Machine} {input : Buf}
    (ready : WotsSpills.Ready regs input origin 9 mid) (count : Nat) (bound : count ≤ 7) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam (20 * count) mid = some final ∧ Window input mid count final := by
  induction count with
  | zero =>
    obtain ⟨here, top, off, base, index, _, rep, source, _⟩ := ready
    exact ⟨mid, rfl, here, top, off, base, index, fun _ h => False.elim (Nat.not_lt_zero _ h), rep, source, fun _ _ => rfl⟩
  | succ count ih =>
    obtain ⟨prior, ran, here, top, off, base, index, saved, rep, source, high⟩ := ih (by omega)
    let idx : Fin 7 := ⟨count, by omega⟩
    obtain ⟨sp, offset, arenaBase, chain, addr, _, dest, src, destFit, read, write, below, more, next, inc⟩ := layout idx
    have ptr : WotsPointers.address idx prior.cpu.regs = Wipe.base + (3240 + (10 + idx.val.toUInt32)) := by
      rw [WotsPointers.address, off, base, addr]
    have step := WotsPointers.run (code idx) runtime Frame.sampleRam prior.cpu.regs prior.data
      (by rw [ptr]; exact read) (by rw [base, dest]; exact write)
    have byte := rep _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at byte
    dsimp only at step
    change prior.cpu.pc = pc idx at here
    rw [next, ← here, ptr, byte, base, dest] at step
    have stored := Frame.store_byte rep _ (load (LaneResume.snapshot prior.data) (3240 + (10 + idx.val.toUInt32))) destFit
    rw [Nat.mul_succ]
    refine ⟨_, (RV32Memory.run_append ran 20).trans step, rfl, ?_, ?_, ?_, ?_, keep idx _ saved base off, ?_, ?_, ?_⟩
    · simp [registers, Ne.symm sp, WotsLoad.result, Wipe.called, top]
    · simp [registers, Ne.symm offset, WotsLoad.result, Wipe.called, off]
    · simp [registers, Ne.symm arenaBase, WotsLoad.result, Wipe.called, base]
    · simp [registers, Ne.symm chain, WotsLoad.result, Wipe.called, index]
    · rw [LaneResume.recover stored]; exact stored
    · change 10 + (count + 1).toUInt32 = _ at inc
      rw [LaneResume.recover stored, inc]
      rw [copyLoop, dite_eq_left more] at source
      exact source
    · intro address above
      change RV32Memory.put _ _ _ address = _
      rw [RV32Memory.put, ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below above))), high address above]

def Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (final : Machine) :=
  final.cpu.pc = 0x60065976 ∧ final.cpu.regs 1 = 0x6006646e ∧ final.cpu.regs 2 = 0x611fff00 ∧
  final.cpu.regs 10 = 700 ∧ final.cpu.regs 11 = 58 ∧ final.cpu.regs 12 = Wipe.base ∧
  final.cpu.regs 13 = 0 ∧ final.cpu.regs 14 = 15 ∧ final.cpu.regs 18 = Wipe.base ∧
  final.cpu.regs 20 = 0 ∧ final.cpu.regs 23 = Wipe.base + 3257 ∧ Pointers final.cpu.regs 7 ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  WotsHead.afterLoad (LaneResume.snapshot final.data) = wotsChains input false 0 ∧
  ∃ start, WotsSpills.Ready regs input origin 9 start ∧ ∀ addr, Wipe.limit ≤ addr → final.data addr = start.data addr

theorem invoke {fetch : Fetch} (spills : ∀ idx : Fin 9, WotsLoad.Code fetch idx)
    (code : ∀ idx : Fin 7, Code fetch idx) (last : FinalCode fetch) (call : WotsInvoke.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {regs : Frame.Regs} {origin : Machine} {mid : Machine} {input : Buf}
    (ready : WotsHead.Ready regs input origin mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 356 mid = some final ∧ Ready regs input origin final := by
  obtain ⟨start, stackRun, stackReady⟩ := WotsSpills.advance spills runtime ready 9 (by decide)
  obtain ⟨prior, ran, here, top, off, base, index, saved, rep, source, high⟩ :=
    advance code runtime stackReady 7 (by decide)
  have ptr : finalAddress prior.cpu.regs = Wipe.base + 3257 := by rw [finalAddress, base, off]; rfl
  have step := finalRun last runtime Frame.sampleRam prior.cpu.regs prior.data
    (by rw [ptr]; decide) (by rw [base]; decide)
  have byte : prior.data (Wipe.base + 3257) = load (LaneResume.snapshot prior.data) 3257 := by
    rw [_root_.Spec.Fast.load_at _ _ (by decide)]; exact rep 3257 (by decide)
  dsimp only at step
  change prior.cpu.pc = 0x60066432 at here
  rw [← here, ptr, byte, base] at step
  let live := finalRegisters prior.cpu.regs (load (LaneResume.snapshot prior.data) 3257)
  let data := RV32Memory.put prior.data (Wipe.base + 757) (load (LaneResume.snapshot prior.data) 3257)
  have stack : live 2 = 0x611fff00 := top
  have finalCall := WotsInvoke.call call (.inl ⟨rfl, rfl⟩) Frame.sampleRam live data (by rw [stack]; decide)
  have intact (addr : UInt32) (above : Wipe.limit ≤ addr) : data addr = start.data addr := by
    unfold data
    rw [RV32Memory.put, ite_eq_right (Ne.symm (UInt32.ne_of_lt
      (UInt32.lt_of_lt_of_le (by decide) above))), high addr above]
  have count : RV32Word.load data (live 2 + 72) = 15 := by
    obtain ⟨_, _, _, _, _, _, _, _, origin, entry, preserved⟩ := stackReady
    rw [stack, ← entry.2.2.2.2.2.1]
    apply RV32Word.load_congr <;> rw [intact _ (by decide), preserved _ (by decide)]
  have stored := Frame.store_byte rep 757 (load (LaneResume.snapshot prior.data) 3257) (by decide)
  have prefixRun := (RV32Memory.run_append stackRun (20 * 7)).trans ran
  have copied := (RV32Memory.run_append prefixRun 20).trans step
  refine ⟨_, (RV32Memory.run_append copied 7).trans finalCall, rfl, rfl, stack, rfl, rfl, base, rfl,
    count, base, index, ptr, ?_, ?_, ?_, start, stackReady, intact⟩
  · intro pos inside
    have stable : ∀ pos : Fin 7, pointer pos ≠ 1 ∧ pointer pos ≠ 8 ∧ pointer pos ≠ 9 ∧
        pointer pos ≠ 10 ∧ pointer pos ≠ 11 ∧ pointer pos ≠ 12 ∧ pointer pos ≠ 13 ∧
        pointer pos ≠ 14 ∧ pointer pos ≠ 23 := by decide +kernel
    obtain ⟨link, temp, offset, arg0, arg1, arg2, arg3, arg4, finalPtr⟩ := stable pos
    simp only [WotsInvoke.registers, live, finalRegisters, WotsLoad.result, Wipe.called, link, temp,
      offset, arg0, arg1, arg2, arg3, arg4, finalPtr, ↓reduceIte, saved pos inside]
  · change Frame.Represents data (LaneResume.snapshot data)
    rw [show LaneResume.snapshot data = _ from LaneResume.recover stored]; exact stored
  · change WotsHead.afterLoad (LaneResume.snapshot data) = _
    rw [show LaneResume.snapshot data = _ from LaneResume.recover stored]
    rw [copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_right (by decide)] at source
    exact source

end LeanKey.Machine.WotsWindow

#print axioms LeanKey.Machine.WotsWindow.advance
#print axioms LeanKey.Machine.WotsWindow.invoke
