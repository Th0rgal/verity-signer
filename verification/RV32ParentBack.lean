import LeanNative.Semantics.RV32Memory

set_option autoImplicit false
namespace LeanKey.Machine.ParentBack
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (f : Fetch) : Prop :=
  fetchInst f 0x60069676 = some (.addi 18 1) ∧
  fetchInst f 0x60069678 = some (.addi 24 18) ∧
  fetchInst f 0x6006967a = some (.immediate 21 21 36) ∧
  fetchInst f 0x6006967e = some (.immediate 20 20 36) ∧
  fetchInst f 0x60069682 = some (.equality false true 22 18 (0x60069612-0x60069682))

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) :=
  if r = 18 then live 18 + 1 else if r = 24 then live 24 + 18
  else if r = 21 then live 21 + 36 else if r = 20 then live 20 + 36 else live r

theorem run {f} (code : Code f) (allowed : Writable) (live : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run f allowed 5 ⟨⟨0x60069676,live⟩,data⟩ =
      some ⟨⟨if live 22 = live 18 + 1 then 0x60069612 else 0x60069686,registers live⟩,data⟩ := by
  obtain ⟨inc,dst,src,ptr,branch⟩ := code
  rw [reg_next _ inc,reg_next _ dst,reg_next _ src,reg_next _ ptr,reg_next _ branch]
  simp [RV32Memory.run,execute,State.read,State.write]
  constructor
  · by_cases eq : live 22 = live 18 + 1 <;> simp [eq]
  · funext r
    by_cases a : r=18
    · subst r; rfl
    by_cases b : r=24
    · subst r; rfl
    by_cases c : r=21
    · subst r; rfl
    by_cases d : r=20
    · subst r; rfl
    simp [registers,a,b,c,d]

end LeanKey.Machine.ParentBack
#print axioms LeanKey.Machine.ParentBack.run
