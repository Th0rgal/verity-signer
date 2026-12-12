import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.AddressSetup

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x60065a80
def image : List UInt8 := [
  0x42, 0x89, 0x3e, 0x8b, 0xba, 0x8b, 0xb6, 0x89, 0x32, 0x8a, 0xae, 0x8a, 0xaa, 0x84,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xd0, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x9b,
  0x37, 0x05, 0x00, 0x61, 0x13, 0x04, 0x05, 0x00, 0x63, 0x9d, 0x84, 0x3c]

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [run_next (inst := $inst) (by
               try simp [execute, State.read, State.write]
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

set_option maxRecDepth 4096

private def CallerRegs (before after : Reg → UInt32) : Prop :=
  ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 24 ≤ reg ∧ reg ≤ 27 → after reg = before reg

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (ptr : regs 10 = Wipe.base) (allowed : RV32Memory.Writable) (data : RV32Memory.Bytes) :
    ∃ final, RV32Memory.run fetch allowed 18 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60065aa6, final⟩, data⟩ ∧ final 8 = Wipe.base ∧ final 9 = Wipe.base ∧
      final 21 = regs 11 ∧ final 20 = regs 12 ∧ final 19 = regs 13 ∧ final 23 = regs 14 ∧
      final 22 = regs 15 ∧ final 18 = regs 16 ∧ final 2 = regs 2 ∧
      (∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 24 ≤ reg ∧ reg ≤ 27 → final reg = regs reg) := by
  suffices h : ∃ final, LeanNative.RV32Leaf.run fetch 18 ⟨entry, regs⟩ = some ⟨0x60065aa6, final⟩ ∧
      final 8 = Wipe.base ∧ final 9 = Wipe.base ∧ final 21 = regs 11 ∧ final 20 = regs 12 ∧
      final 19 = regs 13 ∧ final 23 = regs 14 ∧ final 22 = regs 15 ∧ final 18 = regs 16 ∧
      final 2 = regs 2 ∧ CallerRegs regs final by
    obtain ⟨final, ran, args⟩ := h
    exact ⟨final, RV32Memory.lift_run ran allowed data, args⟩
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  have code : BoxCall.Code fetch 0x60065a8e 0xffffd000 0xfffff9b2 := by
    unfold BoxCall.Code
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    decide +kernel
  unfold entry
  consume 0x60065a80 (.compact .add 18 0 16) using loaded
  consume 0x60065a82 (.compact .add 22 0 15) using loaded
  consume 0x60065a84 (.compact .add 23 0 14) using loaded
  consume 0x60065a86 (.compact .add 19 0 13) using loaded
  consume 0x60065a88 (.compact .add 20 0 12) using loaded
  consume 0x60065a8a (.compact .add 21 0 11) using loaded
  consume 0x60065a8c (.compact .add 9 0 10) using loaded
  simp only [execute, State.write, UInt32.reduceAdd]
  rw [run_append (BoxCall.call runtime code _) 3]
  consume 0x60065a9a (.immediate 10 0 0x61000000) using loaded
  consume 0x60065a9e (.immediate 8 10 0) using loaded
  consume 0x60065aa2 (.equality false false 9 8 986) using loaded
  simp [LeanNative.RV32Leaf.run, execute, Op.eval, State.read, State.write, Wipe.called, ptr, Wipe.base]
  intro reg member
  have cases : reg = 3 ∨ reg = 4 ∨ reg = 24 ∨ reg = 25 ∨ reg = 26 ∨ reg = 27 := by
    simp only [Fin.ext_iff, Fin.le_def] at member ⊢
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end LeanKey.Machine.AddressSetup

#print axioms LeanKey.Machine.AddressSetup.run
