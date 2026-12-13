import verification.RV32WotsSpills

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanKey.Machine.WotsBackSlots

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def pc (n : Nat) : UInt32 := 0x6006649a + 34 * n.toUInt32

def Code (fetch : Fetch) (idx : Fin 9) : Prop :=
  let p := pc idx.val
  CopyBlock.Call fetch p ∧ fetchInst fetch (p + 12) = none ∧ storeAt fetch (p + 12) = none ∧
  stackAt fetch (p + 12) = none ∧ loadAt fetch (p + 12) = some ⟨18, 8, 741 + idx.val.toUInt32⟩ ∧
  CopyBlock.Call fetch (p + 16) ∧ fetchInst fetch (p + 28) = none ∧ storeAt fetch (p + 28) = none ∧
  stackAt fetch (p + 28) = some ⟨false, 10, WotsLoad.slot idx⟩ ∧
  fetchInst fetch (p + 30) = none ∧ storeAt fetch (p + 30) = some ⟨10, 8, 0⟩

instance (f i) : Decidable (Code f i) := by unfold Code; infer_instance

def registers (live : Frame.Regs) (ret dest : UInt32) (byte : UInt8) (r : Reg) :=
  if r = 10 then dest else if r = 8 then byte.toUInt32 else Wipe.called live ret r

theorem blockRun {fetch : Fetch} {idx : Fin 9} (code : Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable) (live : Frame.Regs)
    (data : RV32Memory.Bytes) (read : allowed (live 18 + (741 + idx.val.toUInt32)) = true)
    (slot : wordAllowed allowed (live 2 + WotsLoad.slot idx) = true)
    (write : allowed (RV32Word.load data (live 2 + WotsLoad.slot idx)) = true) :
    let byte := data (live 18 + (741 + idx.val.toUInt32))
    let dst := RV32Word.load data (live 2 + WotsLoad.slot idx)
    RV32Memory.run fetch allowed 19 ⟨⟨pc idx.val, live⟩, data⟩ =
      some ⟨⟨pc idx.val + 34, registers live (pc idx.val + 28) dst byte⟩, put data dst byte⟩ := by
  obtain ⟨first, nr, ns, nt, lb, second, nr', ns', lw, nr'', sb⟩ := code
  let p := pc idx.val
  let byte := data (live 18 + (741 + idx.val.toUInt32))
  let mid := fun r : Reg => if r = 8 then byte.toUInt32 else Wipe.called live (p + 12) r
  let dst := RV32Word.load data (live 2 + WotsLoad.slot idx)
  dsimp only
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime first live) allowed data) 11]
  rw [load_next (state := ⟨⟨p + 12, Wipe.called live (p + 12)⟩, data⟩) (allowed := allowed) _ nr ns nt lb (by exact read)]
  have loaded : readByte ⟨⟨p + 12, Wipe.called live (p + 12)⟩, data⟩ ⟨18, 8, 741 + idx.val.toUInt32⟩ =
      ⟨⟨p + 16, mid⟩, data⟩ := by
    simp [readByte, Load.address, State.read, State.write, Wipe.called, UInt32.add_assoc]
    funext r
    by_cases h : r = 8 <;> simp [mid, byte, Wipe.called, *]
  rw [loaded, RV32Memory.run_append (lift_run (BoxCall.call runtime second mid) allowed data) 2]
  simp only [UInt32.add_assoc, UInt32.reduceAdd]
  rw [stack_next (state := ⟨⟨p + 28, Wipe.called mid (p + 28)⟩, data⟩) (allowed := allowed)
    _ nr' ns' lw (by exact slot)]
  let last := fun r : Reg => if r = 10 then dst else Wipe.called mid (p + 28) r
  have reload : stackExec ⟨⟨p + 28, Wipe.called mid (p + 28)⟩, data⟩ ⟨false, 10, WotsLoad.slot idx⟩ =
      ⟨⟨p + 30, last⟩, data⟩ := by
    simp [stackExec, StackOp.address, State.read, State.write, Wipe.called, mid, UInt32.add_assoc]
    funext r
    by_cases h : r = 10 <;> simp [last, dst, Wipe.called, mid, *]
  rw [reload, store_next (state := ⟨⟨p + 30, last⟩, data⟩) (allowed := allowed) _ nr'' sb
    (by simpa [Store.address, State.read, last, dst] using write)]
  simp [RV32Memory.run, RV32Memory.write, Store.address, State.read, last, dst, Wipe.called, mid, byte,
    UInt32.add_assoc, p]
  funext r
  by_cases a : r = 10 <;> by_cases b : r = 8 <;>
    simp (config := {contextual := true}) [registers, Wipe.called, *]

def Kept (before after : Frame.Regs) : Prop :=
  ∀ r, r ≠ 1 → r ≠ 8 → r ≠ 10 → r ≠ 11 → after r = before r

private theorem slotLayout : ∀ i : Fin 9, let pos : Fin 12 := ⟨i.val + 3, by omega⟩
    WotsSpills.offset pos = WotsLoad.slot i ∧
    WotsSpills.value pos = Wipe.base + (3241 + i.val.toUInt32) ∧
    wordAllowed Frame.sampleRam (0x611fff00 + WotsLoad.slot i) = true ∧
    ∀ k : Fin 4, Wipe.limit ≤ 0x611fff00 + WotsLoad.slot i + k.val.toUInt32 := by decide +kernel

private theorem layout : ∀ i : Fin 9, let n := i.val.toUInt32
    Frame.sampleRam (Wipe.base + (741 + n)) = true ∧
    Frame.sampleRam (Wipe.base + (3241 + n)) = true ∧ Wipe.base + (3241 + n) < Wipe.limit ∧
    (741 + n).toNat < arena ∧ (3241 + n).toNat < arena ∧
    pc i.val + 34 = pc (i.val + 1) ∧ n + 1 < 18 ∧
    740 + (n + 1) = 741 + n ∧ 3240 + (n + 1) = 3241 + n ∧
    (n + 1) + 1 = (i.val + 1).toUInt32 + 1 := by decide +kernel

private theorem advance {fetch : Fetch} (code : ∀ idx : Fin 9, Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (live : Frame.Regs)
    (top : live 2 = 0x611fff00) (base : live 18 = Wipe.base)
    (data : RV32Memory.Bytes) (saved : WotsSpills.Saved data 9)
    (buf : Buf) (rep : Frame.Represents data buf) (count : Nat) (bound : count ≤ 9) :
    ∃ regs mem newBuf, RV32Memory.run fetch Frame.sampleRam (19 * count) ⟨⟨pc 0, live⟩, data⟩ =
      some ⟨⟨pc count, regs⟩, mem⟩ ∧ Kept live regs ∧
      (∀ addr, Wipe.limit ≤ addr → mem addr = data addr) ∧ Frame.Represents mem newBuf ∧
      copyLoop newBuf 740 3240 18 (count.toUInt32 + 1) = copyLoop buf 740 3240 18 1 := by
  induction count with
  | zero => exact ⟨live, data, buf, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, rep, rfl⟩
  | succ n ih =>
    obtain ⟨regs, mem, b, ran, kept, high, represented, remaining⟩ := ih (by omega)
    let idx : Fin 9 := ⟨n, by omega⟩
    let pos : Fin 12 := ⟨n + 3, by omega⟩
    obtain ⟨offset, value, slot, above⟩ := slotLayout idx
    obtain ⟨read, write, below, srcFit, dstFit, next, inside, src, dst, inc⟩ := layout idx
    have stack := (kept 2 (by decide) (by decide) (by decide) (by decide)).trans top
    have arenaBase := (kept 18 (by decide) (by decide) (by decide) (by decide)).trans base
    have pointer := saved pos (by dsimp [pos]; omega)
    change WotsSpills.offset pos = _ at offset
    change WotsSpills.value pos = _ at value
    rw [offset, value] at pointer
    have stackWord : RV32Word.load mem (regs 2 + WotsLoad.slot idx) =
        Wipe.base + (3241 + idx.val.toUInt32) := by
      rw [stack, ← pointer]
      apply RV32Word.load_congr
      · apply high
        simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using above 0
      all_goals first | exact high _ (above 1) | exact high _ (above 2) | exact high _ (above 3)
    have step := blockRun (code idx) runtime Frame.sampleRam regs mem
      (by rw [arenaBase]; exact read) (by rw [stack]; exact slot) (by rw [stackWord]; exact write)
    dsimp only at step
    have byte := represented _ srcFit
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ srcFit] at byte
    rw [next, stackWord, arenaBase, byte] at step
    rw [Nat.mul_succ]
    refine ⟨_, _, _, (RV32Memory.run_append ran 19).trans step, ?_, ?_,
      Frame.store_byte represented _ _ dstFit, ?_⟩
    · intro r ra tmp a0 a1
      simpa only [registers, Wipe.called, ra, tmp, a0, a1, ↓reduceIte] using kept r ra tmp a0 a1
    · intro addr h
      rw [RV32Memory.put, ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below h))), high addr h]
    · change copyLoop b 740 3240 18 (idx.val.toUInt32 + 1) = _ at remaining
      rw [copyLoop, dite_eq_left inside, src, dst, inc] at remaining
      exact remaining

theorem run {fetch : Fetch} (code : ∀ idx : Fin 9, Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (live : Frame.Regs)
    (top : live 2 = 0x611fff00) (base : live 18 = Wipe.base)
    (data : RV32Memory.Bytes) (saved : WotsSpills.Saved data 9) (buf : Buf)
    (rep : Frame.Represents data buf) :
    ∃ regs mem newBuf, RV32Memory.run fetch Frame.sampleRam 171 ⟨⟨0x6006649a, live⟩, data⟩ =
      some ⟨⟨0x600665cc, regs⟩, mem⟩ ∧ Kept live regs ∧
      (∀ addr, Wipe.limit ≤ addr → mem addr = data addr) ∧ Frame.Represents mem newBuf ∧
      copyLoop newBuf 740 3240 18 10 = copyLoop buf 740 3240 18 1 :=
  advance code runtime live top base data saved buf rep 9 (by decide)

end LeanKey.Machine.WotsBackSlots

#print axioms LeanKey.Machine.WotsBackSlots.Code
#print axioms LeanKey.Machine.WotsBackSlots.blockRun
#print axioms LeanKey.Machine.WotsBackSlots.run
