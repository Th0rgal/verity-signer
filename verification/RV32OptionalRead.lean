import verification.RV32RegionValue

set_option autoImplicit false

namespace LeanKey.Machine.OptionalRead

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

def result (regs : Frame.Regs) (data : RV32Memory.Bytes) (pc : UInt32) (src tmp out : Reg) :=
  if regs src < regs 22 then RegionRead.registers regs data pc src tmp out
  else fun reg => if reg = out then 0 else regs reg

theorem refines {fetch : Fetch} {pc zero trap : UInt32} {src tmp out : Reg}
    (code : RegionRead.Code fetch pc src tmp out trap)
    (clear : fetchInst fetch zero = some (.li out 0))
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) {data : RV32Memory.Bytes} {input : Buf}
    (rep : Frame.Represents data input) (region : Region) (off : regs 21 = region.off)
    (len : regs 22 = region.len) :
    let inside := decide (regs src < regs 22)
    let last := result regs data pc src tmp out
    RV32Memory.run fetch allowed (if inside then 15 else 1)
        ⟨⟨if inside then pc else zero, regs⟩, data⟩ = some
      ⟨⟨if inside then pc + 38 else zero + 2, last⟩, data⟩ ∧
      last out = (rdz input region (regs src)).toUInt32 := by
  dsimp only [result]
  by_cases inside : regs src < regs 22
  · simp only [inside, decide_true, ↓reduceIte]
    exact RegionValue.refines code runtime permits regs rep region off (len ▸ inside)
  · have outside : ¬ regs src < region.len := by rw [← len]; exact inside
    simp only [inside, decide_false, Bool.false_eq_true, ↓reduceIte, rdz, outside]
    rw [RV32Memory.reg_next _ clear]
    refine ⟨?_, rfl⟩
    simp only [RV32Memory.run, execute, State.write, Option.some.injEq, RV32Memory.Machine.mk.injEq,
      State.mk.injEq, true_and, and_true]
    funext reg
    have nonzero : out ≠ 0 := code.2.2.2.2.2.2.1
    by_cases zeroReg : reg = 0 <;> simp [zeroReg, Ne.symm nonzero]

theorem follow {fetch : Fetch} {pc zero trap : UInt32} {src tmp out : Reg}
    (code : RegionRead.Code fetch pc src tmp out trap)
    (clear : fetchInst fetch zero = some (.li out 0))
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) {data : RV32Memory.Bytes} {input : Buf}
    (rep : Frame.Represents data input) (region : Region) (off : regs 21 = region.off)
    (len : regs 22 = region.len) {start : RV32Memory.Machine} {steps : Nat}
    (ran : RV32Memory.run fetch allowed steps start = some
      ⟨⟨if regs src < regs 22 then pc else zero, regs⟩, data⟩) :
    let last := result regs data pc src tmp out
    RV32Memory.run fetch allowed (steps + if regs src < regs 22 then 15 else 1) start = some
      ⟨⟨if regs src < regs 22 then pc + 38 else zero + 2, last⟩, data⟩ ∧
      last out = (rdz input region (regs src)).toUInt32 := by
  obtain ⟨step, value⟩ := refines code clear runtime permits regs rep region off len
  simp only [decide_eq_true_eq] at step
  exact ⟨(RV32Memory.run_append ran _).trans step, value⟩

theorem kept (regs : Frame.Regs) (data : RV32Memory.Bytes) (pc : UInt32) (src tmp out reg : Reg)
    (safe : reg ≠ out ∧ reg ≠ tmp ∧ reg ≠ 1 ∧ reg ≠ 10 ∧ reg ≠ 11) :
    result regs data pc src tmp out reg = regs reg := by
  obtain ⟨dst, temp, link, arg, arg'⟩ := safe
  unfold result
  split <;> simp [RegionRead.registers, RegionRead.result, Wipe.called, dst, temp, link, arg, arg']

end LeanKey.Machine.OptionalRead

#print axioms LeanKey.Machine.OptionalRead.refines
#print axioms LeanKey.Machine.OptionalRead.follow
#print axioms LeanKey.Machine.OptionalRead.kept
