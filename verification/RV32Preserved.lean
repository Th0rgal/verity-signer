import LeanNative.Semantics.RV32Leaf

namespace LeanKey.Machine

open LeanNative.RV32Leaf

def Preserved (before after : Reg → UInt32) : Prop :=
  ∀ reg, (reg = 2 ∨ reg = 3 ∨ reg = 4 ∨ 18 ≤ reg ∧ reg ≤ 27) → after reg = before reg

theorem Preserved.trans {a b c : Reg → UInt32} (ab : Preserved a b) (bc : Preserved b c) :
    Preserved a c := fun reg h => (bc reg h).trans (ab reg h)

theorem preserved_of_cases (before after : Reg → UInt32)
    (same : ∀ reg ∈ ([2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
      after reg = before reg) : Preserved before after := by
  intro reg h
  apply same
  simp only [List.mem_cons, List.not_mem_nil]
  simp only [Fin.ext_iff, Fin.le_def] at h ⊢
  omega

macro "provePreserved" : tactic =>
  `(tactic| (apply preserved_of_cases
             intro reg h
             simp only [List.mem_cons, List.not_mem_nil] at h
             repeat' first | apply Or.elim h <;> clear h <;> intro h
             all_goals first | subst reg; rfl | contradiction))

end LeanKey.Machine

#print axioms LeanKey.Machine.Preserved.trans
