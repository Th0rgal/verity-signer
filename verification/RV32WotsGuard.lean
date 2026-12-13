import verification.RV32WotsLoad
import verification.RV32WotsGuardHeadCall

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanKey.Machine.WotsGuard

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Block (fetch : Fetch) (pc tail : UInt32) (src dst : Reg) (delta off spill : UInt32) :=
  CopyBlock.Call fetch pc ∧ fetchInst fetch (pc + 12) = some (.li dst 0) ∧
  (if delta = 0 then tail = pc + 18 ∧ fetchInst fetch (pc + 14) = some (.srli 10 22 16)
   else tail = pc + 20 ∧ fetchInst fetch (pc + 14) = some (.immediate 10 22 delta) ∧
     fetchInst fetch (pc + 18) = some (.cshift false 10 16)) ∧
  fetchInst fetch tail = none ∧ storeAt fetch tail = some ⟨18, src, off⟩ ∧
  fetchInst fetch (tail + 4) = none ∧ storeAt fetch (tail + 4) = none ∧
  stackAt fetch (tail + 4) = some ⟨true, 10, spill⟩ ∧
  fetchInst fetch (tail + 6) = some (.equality true false 10 0 16)

instance (f p t s d n a b) : Decidable (Block f p t s d n a b) := by unfold Block; infer_instance

def byteReg (n : Nat) : Reg := [9,8,9,8,9,20,8,9,8,9,8,9,8][n]?.getD 0
def pc (n : Nat) : UInt32 := 0x600667e0 + 42 * n.toUInt32 - (if n ≤ 6 then 0 else 2)
def tail (n : Nat) : UInt32 := pc (n + 1) - 22
def spill (n : Nat) : UInt32 := 64 - 4 * n.toUInt32

def Next (fetch : Fetch) (start : UInt32) (dst : Reg) (delta : UInt32) :=
  WotsGuardHead.ShortCode fetch (start + 28) 0xffffc000 (Wipe.boxPC - (start + 30 + 0xffffc000)) ∧
  fetchInst fetch (start + 38) = none ∧ storeAt fetch (start + 38) = none ∧
  stackAt fetch (start + 38) = none ∧ loadAt fetch (start + 38) = some ⟨26, dst, delta⟩

instance (f p d n) : Decidable (Next f p d n) := by unfold Next; infer_instance

def Code (fetch : Fetch) (idx : Fin 12) :=
  Block fetch (pc idx.val) (tail idx.val) (byteReg idx.val) (byteReg (idx.val + 1))
    (idx.val.toUInt32 - 6) (741 + idx.val.toUInt32) (spill idx.val) ∧
  Next fetch (tail idx.val - 20) (byteReg (idx.val + 1)) (idx.val.toUInt32 - 6)

instance (fetch idx) : Decidable (Code fetch idx) := by unfold Code; infer_instance

def result (live : Reg → UInt32) (link : UInt32) (dst : Reg) (reg : Reg) :=
  if reg = 10 ∨ reg = dst then 0 else Wipe.called live link reg

theorem run {fetch start storePC src dst delta off slot} (code : Block fetch start storePC src dst delta off slot)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (pair : (src = 9 ∧ dst = 8) ∨ (src = 8 ∧ dst = 9) ∨
      (src = 9 ∧ dst = 20) ∨ (src = 20 ∧ dst = 8))
    (guard : (live 22 + delta) >>> 16 = 0) (write : allowed (live 18 + off) = true)
    (stack : wordAllowed allowed (live 2 + slot) = true) :
    RV32Memory.run fetch allowed (8 + ((if delta = 0 then 2 else 3) + 3)) ⟨⟨start, live⟩, data⟩ =
      some ⟨⟨storePC + 8, result live (start + 12) dst⟩,
        RV32Word.store (put data (live 18 + off) (live src).toUInt8) (live 2 + slot) 0⟩ := by
  obtain ⟨call, li, setup, nr, sb, nr', ns, sw, branch⟩ := code
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call live) allowed data) _]
  let mid := Wipe.called live (start + 12)
  change (live 22 + delta) >>> UInt32.ofNat (16 : Fin 32).val = 0 at guard
  have prep : RV32Leaf.run fetch (if delta = 0 then 2 else 3) ⟨start + 12, mid⟩ =
      some ⟨storePC, result live (start + 12) dst⟩ := by
    have diff : dst ≠ 22 := by rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have argDiff : dst ≠ 10 := by rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    by_cases zero : delta = 0
    · rw [ite_eq_left zero] at setup ⊢
      obtain ⟨rfl, shift⟩ := setup
      rw [zero, UInt32.add_zero] at guard
      rw [run_next li, run_next (inst := .srli 10 22 16) (by simpa [execute, UInt32.add_assoc] using shift)]
      simp [RV32Leaf.run, execute, State.read, State.write, mid, Wipe.called, guard, UInt32.add_assoc, Ne.symm diff]
      funext reg
      by_cases arg : reg = 10
      · subst reg; simp [result]
      by_cases z : reg = 0
      · subst reg; rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      simp [result, Wipe.called, arg, z]
    rw [ite_eq_right zero] at setup ⊢
    obtain ⟨rfl, add, shift⟩ := setup
    rw [run_next li, run_next (inst := .immediate 10 22 delta) (by
      simpa [execute, UInt32.add_assoc] using add), run_next (inst := .cshift false 10 16) (by
      simpa [execute, UInt32.add_assoc] using shift)]
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      simp [RV32Leaf.run, execute, State.read, State.write, mid, Wipe.called, guard, UInt32.add_assoc]
      funext reg
      by_cases arg : reg = 10
      · subst reg; rfl
      by_cases zero : reg = 0
      · subst reg; rfl
      simp [result, Wipe.called, arg, zero]
  rw [RV32Memory.run_append (lift_run prep allowed data) 3]
  let regs := result live (start + 12) dst
  have facts : regs 18 = live 18 ∧ regs 2 = live 2 ∧ regs src = live src ∧ src ≠ 0 := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl, by decide⟩
  obtain ⟨base, top, value, nz⟩ := facts
  have arg : regs 10 = 0 := rfl
  rw [store_next (state := ⟨⟨storePC, regs⟩, data⟩) (allowed := allowed) _ nr sb
    (by simpa [Store.address, State.read, base] using write)]
  simp only [RV32Memory.write]
  rw [stack_next ⟨true, 10, slot⟩]
  all_goals simp [stackExec, StackOp.address, State.read, top, arg, UInt32.add_assoc, nr', ns, sw, stack]
  rw [reg_next _ branch]
  simp [RV32Memory.run, execute, State.read, Store.address, base, nz, value, arg, UInt32.add_assoc]
  rfl

def loaded (live : Reg → UInt32) (link : UInt32) (dst : Reg) (byte : UInt8) (reg : Reg) :=
  if reg = dst then byte.toUInt32 else Wipe.called live link reg

theorem read {fetch start dst delta} (code : Next fetch start dst delta)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (nz : dst ≠ 0) (zero : live 10 = 0)
    (access : allowed (live 26 + delta) = true) :
    RV32Memory.run fetch allowed 8 ⟨⟨start + 28, live⟩, data⟩ =
      some ⟨⟨start + 42, loaded live (start + 38) dst (data (live 26 + delta))⟩, data⟩ := by
  obtain ⟨short, nr, ns, nt, lb⟩ := code
  have ran := WotsGuardHead.shortCall runtime short live zero
  rw [show 8 = 7 + 1 by decide, RV32Memory.run_append (lift_run ran allowed data) 1]
  simp only [UInt32.add_assoc, UInt32.reduceAdd]
  rw [load_next ⟨26, dst, delta⟩]
  all_goals simp [RV32Memory.run, readByte, Load.address, State.read, State.write, Wipe.called,
    UInt32.add_assoc, nr, ns, nt, lb, access]
  funext reg
  by_cases zeroReg : reg = 0
  · subst reg; simp [loaded, Wipe.called, Ne.symm nz]
  simp [loaded, Wipe.called, zeroReg]

end LeanKey.Machine.WotsGuard

#print axioms LeanKey.Machine.WotsGuard.Code
#print axioms LeanKey.Machine.WotsGuard.run
#print axioms LeanKey.Machine.WotsGuard.read
