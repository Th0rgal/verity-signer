import LeanNative.Semantics.RV32Memory
import LeanKey.Fast.Permute

set_option autoImplicit false

namespace LeanKey.Machine.RhoCases

open LeanNative LeanNative.RV32Leaf

/-- Index zero denotes lane one. The entries are the linked case PCs in lane order. -/
def target (i : Fin 22) : UInt32 :=
  ([0x60063660, 0x600635ec, 0x60063610, 0x6006361a, 0x60063602, 0x6006362c,
    0x6006363e, 0x6006361e, 0x6006364a, 0x6006360c, 0x60063646, 0x600635fc,
    0x60063608, 0x60063638, 0x600635f6, 0x60063614, 0x600635f2, 0x60063624,
    0x60063642, 0x6006365e, 0x60063628, 0x60063632] : List UInt32)[i.val]'(by simp)

private def literal (i : Fin 22) : UInt32 :=
  ([1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61] :
    List UInt32)[i.val]'(by simp)

private def nextPC (i : Fin 22) := target i + (if literal i < 32 then 2 else 4)

def steps (i : Fin 22) : Nat := if i = 0 then 0 else if i = 19 then 1 else 2

def Code (fetch : Fetch) : Prop :=
  ∀ i : Fin 22, i ≠ 0 →
    fetchInst fetch (target i) =
      some (if literal i < 32 then .li 27 (literal i) else .immediate 27 0 (literal i)) ∧
    (i ≠ 19 → fetchInst fetch (nextPC i) = some (.jump (0x60063660 - nextPC i)))

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (i : Fin 22) (r : Reg) : UInt32 :=
  if r = 27 then (Fast.rhoF (UInt32.ofNat (i.val + 1))).toUInt32 else regs r

private theorem load (i : Fin 22) (regs : Reg → UInt32) :
    execute ⟨target i, regs⟩ (if literal i < 32 then .li 27 (literal i) else .immediate 27 0 (literal i)) =
      ⟨nextPC i, registers regs i⟩ := by
  have values : ∀ j : Fin 22, literal j = (Fast.rhoF (UInt32.ofNat (j.val + 1))).toUInt32 := by
    decide +kernel
  by_cases short : literal i < 32 <;>
    simp [execute, State.read, State.write, nextPC, short] <;> funext r <;>
    by_cases zero : r = 0 <;> simp [registers, zero, values i]

theorem run {fetch : Fetch} (i : Fin 22) (code : Code fetch) (allowed : RV32Memory.Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (one : regs 27 = 1) :
    RV32Memory.run fetch allowed (steps i) ⟨⟨target i, regs⟩, data⟩ =
      some ⟨⟨0x60063660, registers regs i⟩, data⟩ := by
  by_cases first : i = 0
  · subst i
    change some (⟨⟨0x60063660, regs⟩, data⟩ : RV32Memory.Machine) = _
    congr 3
    funext r
    by_cases dst : r = 27
    · subst r; exact one
    · simp [registers, dst]
  obtain ⟨imm, jump⟩ := code i first
  by_cases fall : i = 19
  · subst i
    change RV32Memory.run fetch allowed 1 _ = _
    rw [RV32Memory.reg_next _ imm, load]
    rfl
  · rw [steps, ite_eq_right first, ite_eq_right fall, RV32Memory.reg_next _ imm, load,
      RV32Memory.reg_next (state := ⟨⟨nextPC i, registers regs i⟩, data⟩) (fuel := 0) _ (jump fall)]
    simp [RV32Memory.run, execute, UInt32.add_comm (nextPC i)]

end LeanKey.Machine.RhoCases

#print axioms LeanKey.Machine.RhoCases.run
