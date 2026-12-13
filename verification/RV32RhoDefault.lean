import LeanNative.Semantics.RV32Memory
import LeanKey.Fast.Permute

set_option autoImplicit false

namespace LeanKey.Machine.RhoDefault

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006364e = some (.immediate 27 0 56) ∧
  fetchInst fetch 0x60063652 = some (.immediate 10 0 176) ∧
  fetchInst fetch 0x60063656 = some (.equality false true 21 10 10) ∧
  fetchInst fetch 0x6006365a = some (.li 27 14) ∧
  fetchInst fetch 0x6006365c = some (.jump 4)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (regs : Reg → UInt32) (lane : UInt32) (reg : Reg) : UInt32 :=
  if reg = 27 then (rhoF lane).toUInt32 else if reg = 10 then 176 else regs reg

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (lane : UInt32)
    (last : lane = 23 ∨ lane = 24) (offset : regs 21 = 8 * (lane - 1)) :
    RV32Memory.run fetch allowed (if lane = 23 then 3 else 5) ⟨⟨0x6006364e, regs⟩, data⟩ =
      some ⟨⟨0x60063660, registers regs lane⟩, data⟩ := by
  obtain ⟨rotation, limit, branch, alternative, jump⟩ := code
  rcases last with rfl | rfl
  · change RV32Memory.run fetch allowed 3 _ = _
    rw [reg_next _ rotation, reg_next _ limit, reg_next _ branch]
    simp [RV32Memory.run, execute, State.read, State.write, offset]
    funext reg
    by_cases rot : reg = 27 <;> by_cases tmp : reg = 10 <;>
      simp_all [registers, show (rhoF 23).toUInt32 = 56 by decide]
  · change RV32Memory.run fetch allowed 5 _ = _
    rw [reg_next _ rotation, reg_next _ limit, reg_next _ branch]
    simp [execute, State.read, State.write, offset]
    rw [reg_next _ alternative, reg_next _ jump]
    simp [RV32Memory.run, execute, State.write]
    funext reg
    by_cases rot : reg = 27 <;> by_cases tmp : reg = 10 <;>
      simp_all [registers, show (rhoF 24).toUInt32 = 14 by decide]

end LeanKey.Machine.RhoDefault

#print axioms LeanKey.Machine.RhoDefault.run
