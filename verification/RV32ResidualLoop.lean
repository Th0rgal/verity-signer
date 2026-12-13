import verification.RV32ResidualCombine

set_option autoImplicit false

namespace LeanKey.Machine.ResidualLoop

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

theorem step {fetch : Fetch} (code : Loop.Code fetch) : FullLoop.Iteration fetch .residual 299 := by
  intro lane active positive buf mid ready
  obtain ⟨start, rep, slots, kept⟩ := ResidualZero.run code.header code.loads code.gate code.body.zero
    code.body.runtime active positive ready
  obtain ⟨written, stores, next, preserved⟩ := ResidualCombine.run code.body.pack code.body.xorBlock
    code.stores code.body.runtime active positive (FullLive.registers ready) rep slots
  obtain ⟨final, tail, same, branch⟩ := FullNext.advance code.back active next
  have body := (RV32Memory.run_append start 168).trans stores
  exact ⟨final, (RV32Memory.run_append body 11).trans tail, by rw [same]; exact LoopFrame.trans kept preserved, branch⟩

end LeanKey.Machine.ResidualLoop

#print axioms LeanKey.Machine.ResidualLoop.step
