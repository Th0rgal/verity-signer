import verification.RV32WotsPutBlock

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1500000
namespace LeanKey.Machine.WotsPut
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def FirstCode (f : Fetch) : Prop :=
  fetchInst f 0x60066ab4 = some (.compact .add 9 0 10) ∧ CopyBlock.Call f 0x60066ab6 ∧
  fetchInst f 0x60066ac2 = some (.equality false false 9 18 0x326) ∧
  fetchInst f 0x60066ac6 = none ∧ storeAt f 0x60066ac6 = none ∧ stackAt f 0x60066ac6 = none ∧
  loadAt f 0x60066ac6 = some ⟨18,8,740⟩ ∧ CopyBlock.Call f 0x60066aca ∧
  fetchInst f 0x60066ad6 = none ∧ storeAt f 0x60066ad6 = some ⟨26,8,0xfffffff8⟩

instance (f) : Decidable (FirstCode f) := by unfold FirstCode; infer_instance

def Kept (before after : Frame.Regs) : Prop :=
  ∀ r : Reg, 2 ≤ r → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → after r = before r

theorem firstRun {f} (code : FirstCode f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (ret : live 10 = live 18) (readable : allowed (live 18 + 740) = true)
    (writable : allowed (live 26 + 0xfffffff8) = true) :
    ∃ r, RV32Memory.run f allowed 20 ⟨⟨0x60066ab4,live⟩,data⟩ =
      some ⟨⟨0x60066ada,r⟩,put data (live 26 + 0xfffffff8) (data (live 18 + 740))⟩ ∧ Kept live r := by
  obtain ⟨mv,call,br,nr,ns,nt,lb,again,nr',sb⟩ := code
  rw [reg_next _ mv]
  change ∃ _, RV32Memory.run f allowed (8+11) ⟨⟨0x60066ab6,_⟩,_⟩ = _ ∧ _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed data) 11, reg_next _ br]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, ret]
  rw [load_next _ nr ns nt lb readable]
  change ∃ _, RV32Memory.run f allowed (8+1) ⟨⟨0x60066aca,_⟩,_⟩ = _ ∧ _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime again _) allowed data) 1,
    store_next (allowed := allowed) ⟨26,8,0xfffffff8⟩ nr' sb (by exact writable)]
  simp only [RV32Memory.run, write, UInt32.reduceAdd, Fin.isValue, ne_eq, Load.address, State.read,
    Fin.reduceEq, ↓reduceIte, Wipe.called, not_false_eq_true, and_false, Store.address, and_self,
    UInt8.toUInt8_toUInt32]
  refine ⟨_, rfl, ?_⟩
  · intro r hr h8 h9 h10 h11
    have h1 : r ≠ 1 := fun e => (by decide : ¬ (2 : Reg) ≤ 1) (e ▸ hr)
    simp [Wipe.called,h1,h8,h9,h10,h11]

def guardReg (j : Fin 4) : Reg := if j=0 then 20 else if j=1 then 21 else if j=2 then 23 else 22
def regPC (j : Fin 4) : UInt32 := 0x60066d38 + 46*j.val.toUInt32

def RegCode (f : Fetch) (j : Fin 4) : Prop :=
  ReadCode f (regPC j) (754+j.val.toUInt32) ∧
  fetchInst f (regPC j+28) = some (.equality false (j≠3) (guardReg j) 0 (if j=3 then 0xfffff932 else 14)) ∧
  fetchInst f (regPC j+(if j=3 then 32 else 42)) = none ∧
  storeAt f (regPC j+(if j=3 then 32 else 42)) = some ⟨26,8,6+j.val.toUInt32⟩

instance (f j) : Decidable (RegCode f j) := by unfold RegCode; infer_instance

theorem regRun {f j} (code : RegCode f j) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (zero : live (guardReg j) = 0) (readable : allowed (live 18 + (754+j.val.toUInt32)) = true)
    (writable : allowed (live 26 + (6+j.val.toUInt32)) = true) :
    let byte := data (live 18 + (754+j.val.toUInt32))
    let out := loaded live (regPC j+28) byte
    RV32Memory.run f allowed 19 ⟨⟨regPC j,live⟩,data⟩ =
      some ⟨⟨regPC j+(if j=3 then 32 else 42)+4,out⟩,put data (live 26 + (6+j.val.toUInt32)) byte⟩ := by
  obtain ⟨rd,br,nr,sb⟩ := code
  dsimp only
  rw [show 19 = 17 + 2 by decide, RV32Memory.run_append (readRun rd runtime allowed live data readable) 2,
    reg_next _ br]
  let out := loaded live (regPC j+28) (data (live 18 + (754+j.val.toUInt32)))
  have gz : (State.mk (regPC j+28) out).read (guardReg j) = 0 := by
    obtain ⟨a,b,c,d,e⟩ := (by decide +kernel : ∀ k : Fin 4, guardReg k ≠ 0 ∧ guardReg k ≠ 8 ∧
      guardReg k ≠ 10 ∧ guardReg k ≠ 11 ∧ guardReg k ≠ 1) j
    simpa [State.read,out,loaded,Wipe.called,a,b,c,d,e] using zero
  have next : execute ⟨regPC j+28,out⟩ (.equality false (j≠3) (guardReg j) 0 (if j=3 then 0xfffff932 else 14)) =
      ⟨regPC j+(if j=3 then 32 else 42),out⟩ := by
    simp only [execute,gz]
    by_cases h : j=3 <;> simp [h,State.read,UInt32.add_assoc]
  rw [next, store_next _ nr sb writable]
  change some (Machine.mk ⟨_,out⟩ (put data _ (data (live 18 + (754+j.val.toUInt32))).toUInt32.toUInt8)) = _
  rw [UInt8.toUInt8_toUInt32]
  rfl

end LeanKey.Machine.WotsPut
#print axioms LeanKey.Machine.WotsPut.firstRun
#print axioms LeanKey.Machine.WotsPut.regRun
