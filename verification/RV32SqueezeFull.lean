import verification.RV32SqueezeRestart

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeFull

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast SqueezeWindow SqueezeLoop
open SqueezeEntry (sp)

structure Code (fetch rom : Fetch) : Prop where
  setup : SqueezeSetup.Code fetch
  loop : SqueezeLoop.Code fetch
  restart : SqueezeRestart.Code fetch rom

theorem refines {fetch rom : Fetch} (code : Code fetch rom) {allowed narrow : Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (space : SqueezeRestart.Space rom allowed narrow regs)
    {dst : Region} {j : UInt32} {pos : Fin 136} {buf : Buf} {mid : Machine}
    (ready : SqueezeState.Ready (sp regs) dst j pos buf mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
      Exit (sp regs) (squeezeF dst buf j (index pos) (bounds pos).1) final := by
  obtain ⟨cost, next, ran, done⟩ := step code.loop permits space.stack ready
  have first := lift_mapped ran rom
  have boundary : ∀ i : Fin 136, index i + 1 = 136 ↔ i.val = 135 := by decide +kernel
  rw [squeezeF, dite_eq_left ready.active]
  unfold Next at done
  by_cases rate : pos.val = 135
  · rw [dite_eq_left rate] at done
    rw [dite_eq_left ((boundary pos).mpr rate)]
    by_cases more : j + 1 < dst.len
    · rw [ite_eq_left more]
      obtain ⟨cycles, resumed, body, live⟩ := SqueezeRestart.restart code.restart space done more
      obtain ⟨steps, final, rest, exit⟩ := refines code permits space live
      exact ⟨_, final, (mapped_append ((mapped_append first cycles).trans body) steps).trans rest, exit⟩
    · rw [ite_eq_right more]
      obtain ⟨final, body, exit⟩ := SqueezeRestart.finish code.restart space.stack done more
      exact ⟨_, final, (mapped_append first 3).trans body, exit⟩
  · rw [dite_eq_right rate] at done
    rw [dite_eq_right (mt (boundary pos).mp rate)]
    by_cases more : j + 1 < dst.len
    · rw [ite_eq_left more] at done
      have successor : index ⟨pos.val + 1, by omega⟩ = index pos + 1 := by
        unfold index; rw [Nat.toUInt32_eq, UInt32.ofNat_add]; rfl
      obtain ⟨steps, final, rest, exit⟩ := refines code permits space done
      simp only [← successor]
      exact ⟨_, final, (mapped_append first steps).trans rest, exit⟩
    · rw [ite_eq_right more] at done
      rw [squeezeF, dite_eq_right more]
      exact ⟨cost, next, first, done⟩
termination_by dst.len.toNat - j.toNat
decreasing_by all_goals exact squeeze_dec ready.active

theorem linked {fetch rom : Fetch} (code : Code fetch rom) {allowed narrow : Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (space : SqueezeRestart.Space rom allowed narrow regs)
    {input : Buf} {dst : Region} {mid : Machine} (positive : 0 < dst.len)
    {src : Region} {domain : UInt8} (short : src.len < 136)
    (entry : Permutation.Linked regs dst (xorLanes src domain true 0 (LaneDispatch.state input) 0) mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
      Exit (sp regs) (sponge domain src dst input) final := by
  obtain ⟨_, init, ready⟩ := SqueezeEntry.advance code.setup space.stack positive entry
  obtain ⟨cost, final, ran, done⟩ := refines code permits space ready
  rw [sponge, ShortAbsorb.source _ _ _ short]
  exact ⟨_, final, (mapped_append (lift_mapped init rom) cost).trans ran, done⟩

end LeanKey.Machine.SqueezeFull

#print axioms LeanKey.Machine.SqueezeFull.refines
#print axioms LeanKey.Machine.SqueezeFull.linked
