import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Read (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
  loadAt fetch pc = some ⟨8, dst, off⟩

def Code (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x6006583e ∧
  fetchInst fetch 0x6006584a = some (.srli 10 24 16) ∧
  fetchInst fetch 0x6006584e = some (.equality false false 10 0 0x126) ∧
  fetchInst fetch 0x60065852 = some (.equality false false 20 18 0x122) ∧
  fetchInst fetch 0x60065856 = some (.aluImm .and 10 24 0xfffffff8) ∧
  fetchInst fetch 0x6006585a = some (.alu .add 8 18 10) ∧
  Read fetch 0x6006585e 20 0 ∧
  fetchInst fetch 0x60065862 = none ∧ storeAt fetch 0x60065862 = none ∧
  stackAt fetch 0x60065862 = some ⟨false, 10, 20⟩ ∧
  fetchInst fetch 0x60065864 = some (.compact .add 10 10 9) ∧
  fetchInst fetch 0x60065866 = none ∧ storeAt fetch 0x60065866 = none ∧
  stackAt fetch 0x60065866 = some ⟨true, 10, 24⟩ ∧
  CopyBlock.Call fetch 0x60065868 ∧ Read fetch 0x60065874 26 1 ∧
  CopyBlock.Call fetch 0x60065878 ∧ Read fetch 0x60065884 27 2 ∧
  CopyBlock.Call fetch 0x60065888 ∧ Read fetch 0x60065894 19 3 ∧
  CopyBlock.Call fetch 0x60065898 ∧ Read fetch 0x600658a4 22 4 ∧
  CopyBlock.Call fetch 0x600658a8 ∧ Read fetch 0x600658b4 23 5 ∧
  CopyBlock.Call fetch 0x600658b8 ∧ Read fetch 0x600658c4 21 6 ∧
  CopyBlock.Call fetch 0x600658c8

set_option synthInstance.maxSize 4096 in
instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code Read; infer_instance

def address (live : Reg → UInt32) := live 18 + (live 24 &&& 0xfffffff8)

def Access (allowed : Writable) (live : Reg → UInt32) : Prop :=
  (∀ i : Fin 7, allowed (address live + i.val.toUInt32) = true) ∧
  wordAllowed allowed (live 2 + 20) = true ∧ wordAllowed allowed (live 2 + 24) = true

def saved (live : Reg → UInt32) (data : Bytes) :=
  RV32Word.store data (live 2 + 24) (RV32Word.load data (live 2 + 20) + live 9)

def registers (live : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  let ptr := address live
  let after := saved live data
  if r = 21 then (after (ptr + 6)).toUInt32 else if r = 23 then (after (ptr + 5)).toUInt32
  else if r = 22 then (after (ptr + 4)).toUInt32 else if r = 19 then (after (ptr + 3)).toUInt32
  else if r = 27 then (after (ptr + 2)).toUInt32 else if r = 26 then (after (ptr + 1)).toUInt32
  else if r = 20 then (data ptr).toUInt32 else if r = 8 then ptr
  else Wipe.called live 0x600658d4 r

theorem shift (i : Fin 136) : i.val.toUInt32 >>> 16 = 0 := by
  exact (by decide +kernel : ∀ j : Fin 136, j.val.toUInt32 >>> 16 = 0) i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes) (small : live 24 >>> 16 = 0)
    (base : live 20 = live 18) (access : Access allowed live) :
    RV32Memory.run fetch allowed 79 ⟨⟨0x6006583e, live⟩, data⟩ =
      some ⟨⟨0x600658d4, registers live data⟩, saved live data⟩ := by
  obtain ⟨call0, shift16, gate, same, mask, add, b0, nr20, ns20, load20, count, nr24, ns24,
    store24, call1, b1, call2, b2, call3, b3, call4, b4, call5, b5, call6, b6, call7⟩ := code
  rw [show 79 = 8 + 71 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime call0 _) allowed _) 71,
    reg_next _ shift16, reg_next _ gate]
  simp [execute, State.read, State.write, Wipe.called, show UInt32.ofNat (16 : Fin 32).val = 16 from rfl, small]
  rw [reg_next _ same]
  simp [execute, State.read, base]
  rw [reg_next _ mask, reg_next _ add, load_next _ b0.1 b0.2.1 b0.2.2.1 b0.2.2.2 (by exact access.1 0),
    stack_next _ nr20 ns20 load20 (by exact access.2.1), reg_next _ count,
    stack_next _ nr24 ns24 store24 (by exact access.2.2)]
  change RV32Memory.run fetch allowed (8 + 54) ⟨⟨0x60065868, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call1 _) allowed _) 54,
    load_next _ b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 (by exact access.1 1)]
  change RV32Memory.run fetch allowed (8 + 45) ⟨⟨0x60065878, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call2 _) allowed _) 45,
    load_next _ b2.1 b2.2.1 b2.2.2.1 b2.2.2.2 (by exact access.1 2)]
  change RV32Memory.run fetch allowed (8 + 36) ⟨⟨0x60065888, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call3 _) allowed _) 36,
    load_next _ b3.1 b3.2.1 b3.2.2.1 b3.2.2.2 (by exact access.1 3)]
  change RV32Memory.run fetch allowed (8 + 27) ⟨⟨0x60065898, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call4 _) allowed _) 27,
    load_next _ b4.1 b4.2.1 b4.2.2.1 b4.2.2.2 (by exact access.1 4)]
  change RV32Memory.run fetch allowed (8 + 18) ⟨⟨0x600658a8, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call5 _) allowed _) 18,
    load_next _ b5.1 b5.2.1 b5.2.2.1 b5.2.2.2 (by exact access.1 5)]
  change RV32Memory.run fetch allowed (8 + 9) ⟨⟨0x600658b8, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call6 _) allowed _) 9,
    load_next _ b6.1 b6.2.1 b6.2.2.1 b6.2.2.2 (by exact access.1 6)]
  change RV32Memory.run fetch allowed (8 + 0) ⟨⟨0x600658c8, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call7 _) allowed _) 0]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, stackExec, StackOp.address,
    readByte, Load.address, Wipe.called, saved]
  funext r
  by_cases r0 : r = 0
  · subst r; rfl
  by_cases r1 : r = 1
  · subst r; rfl
  by_cases r10 : r = 10
  · subst r; rfl
  by_cases r11 : r = 11
  · subst r; rfl
  by_cases r8 : r = 8
  · subst r; rfl
  by_cases r19 : r = 19
  · subst r; rfl
  by_cases r20 : r = 20
  · subst r; rfl
  by_cases r21 : r = 21
  · subst r; rfl
  by_cases r22 : r = 22
  · subst r; rfl
  by_cases r23 : r = 23
  · subst r; rfl
  by_cases r26 : r = 26
  · subst r; rfl
  by_cases r27 : r = 27
  · subst r; rfl
  simp [registers, Wipe.called, *]

theorem runAt {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes) (i : Fin 136)
    (index : live 24 = i.val.toUInt32) (base : live 20 = live 18) (access : Access allowed live) :
    RV32Memory.run fetch allowed 79 ⟨⟨0x6006583e, live⟩, data⟩ =
      some ⟨⟨0x600658d4, registers live data⟩, saved live data⟩ :=
  run code runtime allowed live data (index ▸ shift i) base access

end LeanKey.Machine.SqueezeRead

#print axioms LeanKey.Machine.SqueezeRead.Code
#print axioms LeanKey.Machine.SqueezeRead.run

#print axioms LeanKey.Machine.SqueezeRead.runAt
