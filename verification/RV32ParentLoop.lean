import verification.RV32ParentBody

set_option autoImplicit false

namespace LeanKey.Machine.ParentLoop

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LevelRange ParentBody

theorem next {level : Fin 11} {index : UInt32} {regs : Frame.Regs} (live : Live level index regs) :
    Live level (index + 1) (ParentBack.registers regs) := by
  refine ⟨live.stack, live.ptr, congrArg (· + 1) live.indexReg, live.guard, ?_, ?_, live.width,
    live.root, ?_, live.bias, live.flag, live.limit⟩
  · change regs 20 + 36 = _
    rw [live.source, src, src, UInt32.mul_add, UInt32.mul_one, UInt32.add_assoc _ 17 36, UInt32.add_comm 17 36, ← UInt32.add_assoc _ 36 17,
      UInt32.add_assoc Wipe.base, UInt32.add_assoc (base level)]
  · change regs 21 + 36 = _
    rw [live.last, src, src, UInt32.mul_add, UInt32.mul_one, UInt32.add_assoc _ 35 36, UInt32.add_comm 35 36, ← UInt32.add_assoc _ 36 35,
      UInt32.add_assoc (base level)]
  · change regs 24 + 18 = _
    rw [live.target, dst, dst, UInt32.mul_add, UInt32.mul_one, UInt32.add_assoc]

theorem run {fetch rom : Fetch} (code : Code fetch) (short : ParentHash.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {level : Fin 11} (active : level.val < 10) {index : UInt32} (inside : index < count level)
    {buf : Buf} {mid : Machine} (pc : mid.cpu.pc = 0x60069686) (arena : mid.cpu.regs 8 = Wipe.base)
    (live : Live level index mid.cpu.regs) (rep : Frame.Represents mid.data buf) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = 0x60069612 ∧ final.cpu.regs 8 = Wipe.base ∧ Live level (count level) final.cpu.regs ∧
      Frame.Represents final.data (parentsF buf (base level) (count level) index) ∧ Above mid.data final.data := by
  obtain ⟨cost, out, ran, returned, ptr, context, output, high⟩ :=
    ParentBody.run code short protectedBytes active inside pc arena live rep
  have back := ParentBack.run code.back Frame.sampleRam out.cpu.regs out.data
  rw [← returned, context.width, context.indexReg] at back
  have through := (mapped_append ran 5).trans (lift_mapped back rom)
  rw [parentsF, dite_eq_left inside]
  by_cases done : count level = index + 1
  · rw [ite_eq_left done] at through
    rw [parentsF, dite_eq_right (by rw [← done]; exact UInt32.lt_irrefl _)]
    have finalLive := next context
    rw [← done] at finalLive
    exact ⟨_, _, through, rfl, ptr, finalLive, output, high⟩
  · rw [ite_eq_right done] at through
    have more : index + 1 < count level := by
      have small := (shape level active).2.1
      rw [UInt32.lt_iff_toNat_lt] at inside ⊢
      rw [← UInt32.toNat_inj] at done
      simp only [UInt32.toNat_add, UInt32.reduceToNat, Nat.mod_eq_of_lt (by omega : index.toNat + 1 < 2 ^ 32)] at done ⊢
      omega
    let mid' : Machine := ⟨⟨0x60069686, ParentBack.registers out.cpu.regs⟩, out.data⟩
    obtain ⟨steps, final, rest, exitPc, basePtr, exitLive, result, same⟩ :=
      run code short protectedBytes active more (mid := mid') rfl ptr (next context) output
    exact ⟨_, final, (mapped_append through steps).trans rest, exitPc, basePtr, exitLive, result, high.trans same⟩
termination_by (count level).toNat - index.toNat
decreasing_by exact put_dec inside

end LeanKey.Machine.ParentLoop

#print axioms LeanKey.Machine.ParentLoop.next
#print axioms LeanKey.Machine.ParentLoop.run
