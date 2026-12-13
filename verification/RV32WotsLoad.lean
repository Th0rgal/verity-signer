import verification.RV32CopyBlock

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanKey.Machine.WotsLoad

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Tail (fetch : Fetch) (pc : UInt32) (src : Reg) (dst : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
  loadAt fetch pc = some ⟨src, 8, 0⟩ ∧ CopyBlock.Call fetch (pc + 4) ∧
  fetchInst fetch (pc + 16) = none ∧ storeAt fetch (pc + 16) = some ⟨18, 8, dst⟩

instance (f p s d) : Decidable (Tail f p s d) := by unfold Tail; infer_instance

def result (live : Reg → UInt32) (ret : UInt32) (byte : UInt8) (r : Reg) :=
  if r = 8 then byte.toUInt32 else Wipe.called live ret r

theorem tailRun {fetch pc src dst} (code : Tail fetch pc src dst)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (nz : src ≠ 0)
    (read : allowed (live src) = true) (write : allowed (live 18 + dst) = true) :
    let byte := data (live src)
    RV32Memory.run fetch allowed 10 ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨pc + 20, result live (pc + 16) byte⟩, put data (live 18 + dst) byte⟩ := by
  obtain ⟨nr, ns, nt, lb, call, nr', sb⟩ := code
  dsimp only
  rw [load_next (state := ⟨⟨pc, live⟩, data⟩) (allowed := allowed) _ nr ns nt lb (by simpa [Load.address, State.read, nz] using read)]
  let mid := fun r : Reg => if r = 8 then (data (live src)).toUInt32 else live r
  have loaded : readByte ⟨⟨pc, live⟩, data⟩ ⟨src, 8, 0⟩ = ⟨⟨pc + 4, mid⟩, data⟩ := by
    simp [readByte, Load.address, State.read, State.write, nz]
    funext r
    by_cases h : r = 8 <;> simp [mid, *]
  rw [loaded]
  rw [show 9 = 8 + 1 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime call mid) allowed data) 1]
  simp only [UInt32.add_assoc, UInt32.reduceAdd]
  rw [store_next (state := ⟨⟨pc + 16, Wipe.called mid (pc + 16)⟩, data⟩) (allowed := allowed) _ nr' sb (by exact write)]
  simp [RV32Memory.run, RV32Memory.write, Store.address, State.read, Wipe.called, mid, UInt32.add_assoc]
  funext r
  by_cases h : r = 8 <;> simp [result, Wipe.called, *]

def Block (fetch : Fetch) (pc delta slot dst : UInt32) : Prop :=
  fetchInst fetch pc = some (.immediate 8 9 delta) ∧ CopyBlock.Call fetch (pc + 4) ∧
  fetchInst fetch (pc + 16) = some (.compact .add 8 8 18) ∧
  fetchInst fetch (pc + 18) = none ∧ storeAt fetch (pc + 18) = none ∧
  stackAt fetch (pc + 18) = some ⟨true, 8, slot⟩ ∧ Tail fetch (pc + 20) 8 dst

instance (f p d s o) : Decidable (Block f p d s o) := by unfold Block; infer_instance

def slot (i : Fin 9) : UInt32 :=
  [68, 64, 56, 52, 48, 44, 40, 36, 32][i.val]'(by simp)

def Code (fetch : Fetch) (i : Fin 9) :=
  Block fetch (0x600661c0 + 40 * i.val.toUInt32) (i.val.toUInt32 - 25) (slot i) (741 + i.val.toUInt32)

instance (f i) : Decidable (Code f i) := by unfold Code; infer_instance

theorem run {fetch pc delta slot dst} (code : Block fetch pc delta slot dst)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes)
    (stack : wordAllowed allowed (live 2 + slot) = true)
    (read : allowed (live 9 + delta + live 18) = true) (write : allowed (live 18 + dst) = true) :
    let address := live 9 + delta + live 18
    let mem := RV32Word.store data (live 2 + slot) address
    RV32Memory.run fetch allowed 21 ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨pc + 40, result live (pc + 36) (mem address)⟩, put mem (live 18 + dst) (mem address)⟩ := by
  obtain ⟨off, call, add, nr, ns, st, tail⟩ := code
  let shifted := fun r : Reg => if r = 8 then live 9 + delta else live r
  let address := live 9 + delta + live 18
  let ptr := fun r : Reg => if r = 8 then address else Wipe.called shifted (pc + 16) r
  let mem := RV32Word.store data (live 2 + slot) address
  dsimp only
  rw [reg_next _ off]
  have shiftedEq : execute ⟨pc, live⟩ (.immediate 8 9 delta) = ⟨pc + 4, shifted⟩ := by
    simp [execute, State.read, State.write]
    funext r
    by_cases h : r = 8 <;> simp [shifted, *]
  rw [shiftedEq]
  rw [show 20 = 8 + 12 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime call shifted) allowed data) 12]
  simp only [UInt32.add_assoc, UInt32.reduceAdd]
  rw [reg_next _ add]
  have ptrEq : execute ⟨pc + 16, Wipe.called shifted (pc + 16)⟩ (.compact .add 8 8 18) =
      ⟨pc + 18, ptr⟩ := by
    simp [execute, Op.eval, State.read, State.write, Wipe.called, shifted, UInt32.add_assoc]
    funext r
    by_cases h : r = 8 <;> simp [ptr, address, Wipe.called, shifted, UInt32.add_assoc, *]
  rw [ptrEq]
  rw [stack_next (state := ⟨⟨pc + 18, ptr⟩, data⟩) (allowed := allowed) _ nr ns st (by exact stack)]
  have spill : stackExec ⟨⟨pc + 18, ptr⟩, data⟩ ⟨true, 8, slot⟩ = ⟨⟨pc + 20, ptr⟩, mem⟩ := by
    simp [stackExec, StackOp.address, State.read, ptr, Wipe.called, shifted, mem, UInt32.add_assoc]
  rw [spill]
  rw [tailRun tail runtime allowed ptr mem (by decide) (by exact read) (by exact write)]
  simp [ptr, Wipe.called, shifted, mem, address, UInt32.add_assoc]
  funext r
  by_cases h : r = 8 <;> simp (config := { contextual := true }) [result, Wipe.called, h]

/-- Each LBU after the first byte starts a ten-step load, box call and store. -/
def loadPC (i : Fin 17) : UInt32 :=
  if i.val < 9 then 0x600661d4 + 40 * i.val.toUInt32
  else 0x6006633a + 38 * (i.val.toUInt32 - 9)

def sourceReg (i : Fin 17) : Reg :=
  if h : i.val < 9 then 8 else [21, 22, 24, 25, 26, 27, 19, 23][i.val - 9]'(by
    simp only [List.length_cons, List.length_nil]
    omega)

def TailCode (fetch : Fetch) (i : Fin 17) :=
  Tail fetch (loadPC i) (sourceReg i) (741 + i.val.toUInt32)

instance (f i) : Decidable (TailCode f i) := by unfold TailCode; infer_instance

end LeanKey.Machine.WotsLoad

#print axioms LeanKey.Machine.WotsLoad.tailRun
#print axioms LeanKey.Machine.WotsLoad.run
