import LeanNative.Semantics.RV32Block

set_option autoImplicit false
namespace LeanKey.Machine.LevelsBack
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def body : List Assignment := [
  ⟨10,.binary false .mul 10 11⟩, ⟨23,.binary true .add 23 10⟩,
  ⟨16,.reload 24⟩, ⟨10,.reload 8⟩]

def Code (f : Fetch) : Prop :=
  matchesAt f 0x60069612 ⟨10,.reload 20⟩ = true ∧
  fetchInst f 0x60069614 = some (.li 11 18) ∧ check f 0x60069616 body = true ∧
  fetchInst f 0x60069620 = some (.equality false true 16 10 0x570)

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (word : UInt32 → UInt32) (r : Reg) :=
  if r = 10 then word 8 else if r = 11 then 18 else if r = 16 then word 24
  else if r = 23 then live 23 + word 20 * 18 else live r

theorem run {f} (code : Code f) (allowed : Writable) (live : Reg → UInt32)
    (data : RV32Memory.Bytes)
    (a20 : wordAllowed allowed (live 2+20) = true)
    (a24 : wordAllowed allowed (live 2+24) = true)
    (a8 : wordAllowed allowed (live 2+8) = true) :
    let word := fun off => RV32Word.load data (live 2 + off)
    RV32Memory.run f allowed 7 ⟨⟨0x60069612,live⟩,data⟩ =
      some ⟨⟨if word 24 = word 8 then 0x60069b90 else 0x60069624, registers live word⟩,data⟩ := by
  dsimp only
  obtain ⟨load,li,block,branch⟩ := code
  simp [matchesAt] at load
  rw [stack_next _ load.1 load.2.1 load.2.2 (by exact a20), reg_next _ li]
  let word := fun off => RV32Word.load data (live 2 + off)
  let start := fun (r : Reg) => if r = 11 then (18 : UInt32) else if r = 10 then word 20 else live r
  have init : ((stackExec ⟨⟨0x60069612,live⟩,data⟩ ⟨false,10,20⟩).cpu.write 11 18).regs = start := by
    funext r
    by_cases h : r = 11
    · subst r; rfl
    by_cases k : r = 10
    · subst r; rfl
    simp [stackExec,State.write,start,h,k]
  change RV32Memory.run f allowed 5 ⟨⟨0x60069616,_⟩,data⟩ = _
  rw [init]
  have perms : Permits allowed (start 2) body := ⟨trivial,trivial,a24,a8,trivial⟩
  have ran := validate (regs := start) block perms data
  let out := body.foldl (update word) start
  change RV32Memory.run f allowed 4 _ = some ⟨⟨0x60069620,out⟩,data⟩ at ran
  rw [show 5 = 4+1 by decide, run_append ran 1, reg_next _ branch]
  have exactRegs : out = registers live word := by
    funext r
    by_cases a : r=10
    · subst r; rfl
    by_cases b : r=11
    · subst r; rfl
    by_cases c : r=16
    · subst r; rfl
    by_cases d : r=23
    · subst r; rfl
    simp [out,body,update,start,registers,a,b,c,d]
  change some (⟨⟨0x60069620 + (if decide (word 24 = word 8) == true then 0x570 else 4),out⟩,data⟩ : Machine) = _
  rw [exactRegs]
  by_cases eq : word 24 = word 8
  · rw [decide_eq_true eq, ite_eq_left eq]; rfl
  · rw [decide_eq_false eq, ite_eq_right eq]; rfl

end LeanKey.Machine.LevelsBack
#print axioms LeanKey.Machine.LevelsBack.run
