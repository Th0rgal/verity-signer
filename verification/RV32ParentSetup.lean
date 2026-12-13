import LeanNative.Semantics.RV32Memory

set_option autoImplicit false
namespace LeanKey.Machine.ParentSetup
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (f : Fetch) : Prop :=
  fetchInst f 0x6006963e = none ∧ storeAt f 0x6006963e = none ∧
  stackAt f 0x6006963e = some ⟨true,22,20⟩ ∧
  fetchInst f 0x60069640 = some (.srli 22 22 1) ∧
  fetchInst f 0x60069644 = some (.compact .add 8 0 9) ∧
  fetchInst f 0x60069646 = some (.equality false true 22 0 (0x60069612-0x60069646)) ∧
  fetchInst f 0x6006964a = some (.li 18 0) ∧
  fetchInst f 0x6006964c = some (.immediate 10 0 36) ∧
  fetchInst f 0x60069650 = some (.alu .mul 24 22 10) ∧
  fetchInst f 0x60069654 = some (.compact .add 24 24 23) ∧
  fetchInst f 0x60069656 = some (.immediate 21 23 35) ∧
  fetchInst f 0x6006965a = some (.alu .add 20 9 23) ∧
  fetchInst f 0x6006965e = some (.addi 20 17) ∧
  fetchInst f 0x60069660 = some (.compact .add 8 0 9) ∧
  fetchInst f 0x60069662 = some (.jump 36)

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) :=
  if r = 8 then live 9 else if r = 10 then 36 else if r = 18 then 0
  else if r = 20 then live 9 + live 23 + 17 else if r = 21 then live 23 + 35
  else if r = 22 then live 22 >>> 1 else if r = 24 then (live 22 >>> 1) * 36 + live 23
  else live r

def saved (live : Reg → UInt32) (data : RV32Memory.Bytes) :=
  RV32Word.store data (live 2 + 20) (live 22)

theorem saved_width (live : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Word.load (saved live data) (live 2 + 20) = live 22 := RV32Word.load_store ..

set_option maxHeartbeats 1500000 in
theorem run {f} (code : Code f) (allowed : Writable) (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : wordAllowed allowed (live 2 + 20) = true) (active : live 22 >>> 1 ≠ 0) :
    RV32Memory.run f allowed 13 ⟨⟨0x6006963e,live⟩,data⟩ =
      some ⟨⟨0x60069686,registers live⟩,saved live data⟩ := by
  obtain ⟨nr,ns,sw,shift,copy,guard,zero,size,mul,dst,src,base,advance,again,jump⟩ := code
  rw [stack_next (state := ⟨⟨0x6006963e,live⟩,data⟩) (allowed := allowed) ⟨true,22,20⟩ nr ns sw access,
    reg_next _ shift,reg_next _ copy,reg_next _ guard]
  simp [stackExec,StackOp.address,execute,Op.eval,State.read,State.write,active]
  rw [reg_next _ zero,reg_next _ size,reg_next _ mul,reg_next _ dst,reg_next _ src,
    reg_next _ base,reg_next _ advance,reg_next _ again,reg_next _ jump]
  simp [RV32Memory.run,execute,Op.eval,State.read,State.write,saved]
  funext r
  by_cases a : r=8
  · subst r; rfl
  by_cases b : r=10
  · subst r; rfl
  by_cases c : r=18
  · subst r; rfl
  by_cases d : r=20
  · subst r; rfl
  by_cases e : r=21
  · subst r; rfl
  by_cases g : r=22
  · subst r; rfl
  by_cases h : r=24
  · subst r; rfl
  simp [registers,a,b,c,d,e,g,h]

end LeanKey.Machine.ParentSetup
#print axioms LeanKey.Machine.ParentSetup.saved_width
#print axioms LeanKey.Machine.ParentSetup.run
