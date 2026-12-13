import verification.RV32LeafCopyBlock
import verification.RV32Frame

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LeanKey.Machine.WotsPut
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def ReadCode (f : Fetch) (pc src : UInt32) : Prop :=
  CopyBlock.Call f pc ∧ fetchInst f (pc+12) = none ∧ storeAt f (pc+12) = none ∧
  stackAt f (pc+12) = none ∧ loadAt f (pc+12) = some ⟨18,8,src⟩ ∧ CopyBlock.Call f (pc+16)

instance (f pc src) : Decidable (ReadCode f pc src) := by unfold ReadCode; infer_instance

def loaded (live : Frame.Regs) (link : UInt32) (byte : UInt8) (r : Reg) :=
  if r = 8 then byte.toUInt32 else Wipe.called live link r

theorem readRun {f pc src} (code : ReadCode f pc src) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Frame.Regs) (data : RV32Memory.Bytes) (readable : allowed (live 18 + src) = true) :
    RV32Memory.run f allowed 17 ⟨⟨pc,live⟩,data⟩ =
      some ⟨⟨pc+28,loaded live (pc+28) (data (live 18 + src))⟩,data⟩ := by
  obtain ⟨call,nr,ns,nt,lb,again⟩ := code
  rw [show 17 = 8+9 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime call _) _ _) 9,
    load_next (state := ⟨⟨pc+12,Wipe.called live (pc+12)⟩,data⟩) (allowed := allowed) ⟨18,8,src⟩ nr ns nt lb readable]
  let mid := (readByte ⟨⟨pc+12,Wipe.called live (pc+12)⟩,data⟩ ⟨18,8,src⟩).cpu.regs
  change RV32Memory.run f allowed 8 ⟨⟨pc+12+4,mid⟩,data⟩ = _
  rw [UInt32.add_assoc, show (12+4 : UInt32) = 16 by rfl, lift_run (BoxCall.call runtime again mid) allowed data]
  simp only [UInt32.add_assoc, UInt32.reduceAdd, Option.some.injEq, Machine.mk.injEq, State.mk.injEq, true_and, and_true]
  funext r
  by_cases tmp : r = 8
  · subst r; rfl
  simp (config := {contextual := true}) [loaded, mid, Wipe.called, readByte, State.write, tmp]

def SpillCode (f : Fetch) (pc off jump dst : UInt32) : Prop :=
  fetchInst f pc = none ∧ storeAt f pc = none ∧ stackAt f pc = some ⟨false,10,off⟩ ∧
  fetchInst f (pc+2) = some (.equality true true 10 0 jump) ∧
  fetchInst f (pc+2+jump) = none ∧ storeAt f (pc+2+jump) = some ⟨26,8,dst⟩

instance (f pc off jump dst) : Decidable (SpillCode f pc off jump dst) := by unfold SpillCode; infer_instance

def cleared (live : Frame.Regs) (r : Reg) := if r = 10 then 0 else live r

theorem spillRun {f pc off jump dst} (code : SpillCode f pc off jump dst) (allowed : Writable)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (access : wordAllowed allowed (live 2 + off) = true)
    (zero : RV32Word.load data (live 2 + off) = 0) (writable : allowed (live 26 + dst) = true) :
    RV32Memory.run f allowed 3 ⟨⟨pc,live⟩,data⟩ =
      some ⟨⟨pc+2+jump+4,cleared live⟩,put data (live 26 + dst) (live 8).toUInt8⟩ := by
  obtain ⟨nr,ns,lw,branch,nr',sb⟩ := code
  rw [stack_next (state := ⟨⟨pc,live⟩,data⟩) (allowed := allowed) ⟨false,10,off⟩ nr ns lw access, reg_next _ branch]
  simp [stackExec, StackOp.address, State.read, State.write, execute, zero]
  rw [store_next _ nr' sb writable]
  simp [RV32Memory.run, RV32Memory.write, Store.address, State.read]
  funext r
  by_cases h : r = 10
  · subst r; rfl
  simp [cleared,h]

def pc (j : Fin 13) : UInt32 :=
  if j.val = 0 then 0x60066ada else 0x60066b10 + 46 * (j.val-1).toUInt32

def Block (f : Fetch) (j : Fin 13) : Prop :=
  ReadCode f (pc j) (741+j.val.toUInt32) ∧
  SpillCode f (pc j+28) (68-4*j.val.toUInt32) (if j.val=0 then 16 else 12) (j.val.toUInt32-7)

instance (f j) : Decidable (Block f j) := by unfold Block; infer_instance

theorem blockRun {f j} (code : Block f j) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (readable : allowed (live 18 + (741+j.val.toUInt32)) = true)
    (access : wordAllowed allowed (live 2 + (68-4*j.val.toUInt32)) = true)
    (zero : RV32Word.load data (live 2 + (68-4*j.val.toUInt32)) = 0)
    (writable : allowed (live 26 + (j.val.toUInt32-7)) = true) :
    let byte := data (live 18 + (741+j.val.toUInt32))
    RV32Memory.run f allowed 20 ⟨⟨pc j,live⟩,data⟩ =
      some ⟨⟨pc j+28+2+(if j.val=0 then 16 else 12)+4,cleared (loaded live (pc j+28) byte)⟩,
        put data (live 26 + (j.val.toUInt32-7)) byte⟩ := by
  dsimp only
  rw [show 20 = 17 + 3 by decide, RV32Memory.run_append (readRun code.1 runtime allowed live data readable) 3]
  simpa only [loaded, Wipe.called, Fin.isValue, Fin.reduceEq, ↓reduceIte, UInt8.toUInt8_toUInt32] using
    spillRun code.2 allowed (loaded live (pc j+28) (data (live 18 + (741+j.val.toUInt32)))) data access zero writable

end LeanKey.Machine.WotsPut
#print axioms LeanKey.Machine.WotsPut.blockRun
