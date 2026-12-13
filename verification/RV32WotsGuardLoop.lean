import verification.RV32WotsGuardMemory
import verification.RV32WotsGuardStep

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanKey.Machine.WotsGuardLoop

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast WotsGuard WotsNext WotsGuardMemory

def cost : Nat → Nat
  | 0 => 0
  | n + 1 => cost n + (if n = 6 then 21 else 22)

structure Live (start : Machine) (index : UInt32) (count : Nat) (mid : Machine) : Prop where
  site : mid.cpu.pc = pc count
  stack : mid.cpu.regs 2 = top
  base : mid.cpu.regs 18 = Wipe.base
  current : mid.cpu.regs 19 = index
  offset : mid.cpu.regs 22 = slot index + 8
  pointer : mid.cpu.regs 24 = Wipe.base + delta index
  stride : mid.cpu.regs 25 = delta index
  address : mid.cpu.regs 26 = Wipe.base + slot index + 8
  byte : mid.cpu.regs (byteReg count) =
    (load (LaneResume.snapshot mid.data) (slot index + (count.toUInt32 + 1))).toUInt32
  guards : Saved mid.data count
  high : Outside start.data mid.data
  rep : Frame.Represents mid.data (LaneResume.snapshot mid.data)
  copy : copyLoop (LaneResume.snapshot mid.data) (slot index) 740 18 (count.toUInt32 + 1) =
    copyLoop (LaneResume.snapshot start.data) (slot index) 740 18 1

private theorem layout : ∀ idx : Fin 12, let n := idx.val.toUInt32
    Frame.sampleRam (Wipe.base + (741 + n)) = true ∧ wordAllowed Frame.sampleRam (top + spill idx.val) = true ∧
    n + 1 < 18 ∧ 740 + (n + 1) = 741 + n ∧ n + 1 + 1 = (idx.val + 1).toUInt32 + 1 ∧
    ∀ pos : Fin 36, let src := slot pos.val.toUInt32
      let next := src + ((idx.val + 1).toUInt32 + 1)
      (src + 8 + (n - 6)) >>> 16 = 0 ∧ Wipe.base + src + 8 + (n - 6) = Wipe.base + next ∧
      Frame.sampleRam (Wipe.base + next) = true ∧ next.toNat < arena := by decide +kernel

theorem advance {fetch : Fetch} (code : ∀ idx, WotsGuard.Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {regs input origin index start}
    (head : WotsGuardHead.Ready regs input origin index start) (count : Nat) (bound : count ≤ 12) :
    ∃ mid, RV32Memory.run fetch Frame.sampleRam (cost count) start = some mid ∧ Live start index count mid := by
  induction count with
  | zero =>
    exact ⟨start, rfl, head.pc, head.stack, head.base, head.current, head.offset, head.pointer,
      head.stride, head.address, head.byte1, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ _ => rfl, head.rep, rfl⟩
  | succ n ih =>
    obtain ⟨mid, ran, live⟩ := ih (by omega)
    let idx : Fin 12 := ⟨n, by omega⟩
    let pos : Fin 36 := ⟨index.toNat, head.active⟩
    obtain ⟨writable, stack, active, dst, inc, slots⟩ := layout idx
    have facts := slots pos
    rw [show pos.val.toUInt32 = index from UInt32.ofNat_toNat] at facts
    obtain ⟨guard, addr, readable, fits⟩ := facts
    obtain ⟨last, step, byte, sp, base, current, offset, ptr, stride, address⟩ :=
      WotsGuardStep.run (code idx) runtime Frame.sampleRam mid.cpu.regs mid.data
        (by rw [live.offset]; exact guard) (by rw [live.address, addr]; exact readable)
        (by rw [live.base]; exact writable) (by rw [live.stack]; exact stack)
    let value := load (LaneResume.snapshot mid.data) (slot index + (n.toUInt32 + 1))
    have mem : WotsGuardStep.saved idx mid.cpu.regs mid.data = WotsGuardMemory.write mid.data idx value := by
      unfold WotsGuardStep.saved
      rw [live.base, live.stack, show mid.cpu.regs (byteReg idx.val) = value.toUInt32 from live.byte,
        UInt8.toUInt8_toUInt32]; rfl
    rw [mem, show pc idx.val = mid.cpu.pc from live.site.symm] at step
    rw [mem, live.address, addr] at byte
    have rep := represents live.rep idx value
    have actual := rep _ fits
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ fits] at actual
    rw [actual] at byte
    refine ⟨_, (RV32Memory.run_append ran _).trans step, rfl, sp.trans live.stack, base.trans live.base,
      current.trans live.current, offset.trans live.offset, ptr.trans live.pointer, stride.trans live.stride,
      address.trans live.address, ?_, saved idx value live.guards, ?_, ?_, ?_⟩
    · dsimp only; rw [LaneResume.recover rep]; exact byte
    · intro loc high out
      exact (keep mid.data idx value loc high out).trans (live.high loc high out)
    · dsimp only; rw [LaneResume.recover rep]; exact rep
    · dsimp only; rw [LaneResume.recover rep]
      have prior := live.copy
      change copyLoop _ _ _ _ (idx.val.toUInt32 + 1) = _ at prior
      rw [copyLoop, dite_eq_left active, dst, inc] at prior
      exact prior

end LeanKey.Machine.WotsGuardLoop

#print axioms LeanKey.Machine.WotsGuardLoop.advance
