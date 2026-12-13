import verification.RV32LoopBack
import verification.RV32LoopEntry
import verification.RV32LoopWindow

set_option autoImplicit false

namespace LeanKey.Machine.LoopNext

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

def Ready (profile : ShortAbsorb.Profile) (top lane : UInt32) (input : Buf) (mid : RV32Memory.Machine) : Prop :=
  let regs := mid.cpu.regs
  let slot := fun off => RV32Word.load mid.data (top + off)
  let prior := 8 * (lane - 1)
  mid.cpu.pc = 0x60064928 ∧ Frame.Represents mid.data input ∧ regs 2 = top ∧
  regs 26 = lane - 17 ∧ regs 18 = Wipe.base + (700 + prior) ∧
  regs 21 = 700 + prior ∧ regs 20 = 120 - prior ∧ regs 27 = prior - profile.src.len ∧
  slot 44 = Wipe.base ∧ slot 48 = profile.tag.toUInt32 ∧ slot 52 = 1 ∧ slot 76 = 0 ∧ slot 120 = profile.src.len ∧
  slot 100 = LoopWindow.lastAddr lane ∧ slot 116 = prior

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : LoopBack.Access allowed (sp regs) :=
  ⟨stack.eighth.1, (LoopWindow.access stack).2.2.2.2, stack.eighth.2.2⟩

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : LoopBack.Code fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs) {lane : UInt32} (active : lane < 17)
    {input : Buf} {mid : RV32Memory.Machine} (ready : Ready profile (sp regs) lane input mid) :
    ∃ final, RV32Memory.run fetch allowed 11 mid = some final ∧ final.data = mid.data ∧
      (if lane < 16 then LoopEntry.Ready profile (sp regs) (lane + 1) input final
       else lane = 16 ∧ final.cpu.pc = 0x60064db2 ∧ Frame.Represents final.data input ∧
         final.cpu.regs 2 = sp regs) := by
  obtain ⟨pc, rep, top, count, ptr, src, remaining, offset, base, size, flag, start, limit,
    last, prior⟩ := ready
  have ran := LoopBack.run code allowed mid.cpu.regs mid.data (by rw [top]; exact access stack)
  rw [← pc, count] at ran
  refine ⟨_, ran, rfl, ?_⟩
  by_cases more : lane < 16
  · let i : Fin 16 := ⟨lane.toNat, more⟩
    have eqLane : lane = UInt32.ofNat i.val := UInt32.ofNat_toNat.symm
    have nz : lane - 17 + 1 ≠ 0 := by
      rw [eqLane]
      exact (show ∀ j : Fin 16, UInt32.ofNat j.val - 17 + 1 ≠ 0 by decide +kernel) i
    simp only [ite_eq_left more, ite_eq_right nz]
    unfold LoopEntry.Ready
    simp [LoopBack.registers, top, count, ptr, src, remaining, offset, base, size, flag, start,
      limit, last, prior, LoopWindow.lastAddr, rep]
    rw [eqLane]
    generalize i = j
    revert j
    cases profile <;> decide +kernel
  · have done : lane = 16 := by
      change lane.toNat < 17 at active
      change ¬ lane.toNat < 16 at more
      apply UInt32.toNat_inj.mp
      change lane.toNat = 16
      omega
    subst lane
    exact ⟨rfl, rfl, rep, top⟩

end LeanKey.Machine.LoopNext

#print axioms LeanKey.Machine.LoopNext.access
#print axioms LeanKey.Machine.LoopNext.advance
