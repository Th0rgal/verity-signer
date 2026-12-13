import verification.RV32FullWrite

set_option autoImplicit false

namespace LeanKey.Machine.FullNext

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

def Done (buf : Buf) (final : Machine) := final.cpu.pc = 0x60064db2 ∧
  Frame.Represents final.data buf ∧ final.cpu.regs 2 = top ∧ RV32Word.load final.data (top + 44) = Wipe.base

theorem advance {fetch : Fetch} (code : LoopBack.Code fetch) {block : Phase} {lane : UInt32}
    (active : lane < 17) {buf : Buf} {mid : Machine} (ready : FullWrite.Ready block lane buf mid) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 11 mid = some final ∧ final.data = mid.data ∧
      (if lane < 16 then Ready block (lane + 1) buf final else lane = 16 ∧ Done buf final) := by
  have ran := LoopBack.run code LeafSeed.inner mid.cpu.regs mid.data (by
    rw [ready.stack]; unfold LoopBack.Access; decide +kernel)
  rw [← ready.pc, ready.count] at ran
  refine ⟨_, ran, rfl, ?_⟩
  by_cases more : lane < 16
  · let idx : Fin 16 := ⟨lane.toNat, more⟩
    have eqLane : lane = UInt32.ofNat idx.val := UInt32.ofNat_toNat.symm
    have nz : lane - 17 + 1 ≠ 0 := by
      rw [eqLane]
      exact (show ∀ num : Fin 16, UInt32.ofNat num.val - 17 + 1 ≠ 0 by decide +kernel) idx
    simp only [ite_eq_left more, ite_eq_right nz]
    refine ⟨rfl, ready.rep, ready.stack, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ready.base,
      ready.tag, ready.flag, ready.start, ready.size⟩
    all_goals
      simp [LoopBack.registers, ready.size, ready.stack, ready.count, ready.ptr,
        ready.src, ready.remaining, ready.delta, ready.last, ready.pos, LoopWindow.lastAddr]
    all_goals
      rw [eqLane]
      generalize idx = num
      clear ready
      cases block with
      | full idx => revert num idx; decide +kernel
      | residual => revert num; decide +kernel
  · have done : lane = 16 := by
      change lane.toNat < 17 at active
      change ¬ lane.toNat < 16 at more
      apply UInt32.toNat_inj.mp
      change lane.toNat = 16
      omega
    subst lane
    exact ⟨rfl, rfl, ready.rep, ready.stack, ready.base⟩

end LeanKey.Machine.FullNext

#print axioms LeanKey.Machine.FullNext.advance
