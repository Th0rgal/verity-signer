import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LoopInLast

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

private def fifth (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064c32 = some (.alu .add 10 8 21) ∧
  fetchInst fetch 0x60064c36 = some (.compact .add 9 0 8) ∧
  fetchInst fetch 0x60064c38 = some (.immediate 8 10 13) ∧
  CopyBlock.Call fetch 0x60064c3c ∧
  fetchInst fetch 0x60064c48 = some (.cshift false 8 16) ∧
  fetchInst fetch 0x60064c4a = some (.equality false false 8 0 0x18a) ∧
  fetchInst fetch 0x60064c4e = some (.alu .add 10 18 9) ∧
  fetchInst fetch 0x60064c52 = none ∧ storeAt fetch 0x60064c52 = none ∧
  stackAt fetch 0x60064c52 = none ∧ loadAt fetch 0x60064c52 = some ⟨10, 16, 13⟩ ∧
  fetchInst fetch 0x60064c56 = some (.compact .add 8 0 9) ∧
  fetchInst fetch 0x60064c58 = some (.immediate 10 23 14) ∧
  fetchInst fetch 0x60064c5c = none ∧ storeAt fetch 0x60064c5c = none ∧
  stackAt fetch 0x60064c5c = some ⟨false, 11, 120⟩ ∧
  fetchInst fetch 0x60064c5e = some (.branch true 10 11 0xfffffe42)

private def sixth (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064aa0 = some (.compact .add 22 0 16) ∧
  fetchInst fetch 0x60064aa2 = some (.alu .add 10 8 21) ∧
  fetchInst fetch 0x60064aa6 = some (.compact .add 9 0 8) ∧
  fetchInst fetch 0x60064aa8 = some (.immediate 8 10 14) ∧
  CopyBlock.Call fetch 0x60064aac ∧
  fetchInst fetch 0x60064ab8 = some (.cshift false 8 16) ∧
  fetchInst fetch 0x60064aba = some (.equality false false 8 0 0x31a) ∧
  fetchInst fetch 0x60064abe = some (.alu .add 10 18 9) ∧
  fetchInst fetch 0x60064ac2 = none ∧ storeAt fetch 0x60064ac2 = none ∧
  stackAt fetch 0x60064ac2 = none ∧ loadAt fetch 0x60064ac2 = some ⟨10, 26, 14⟩ ∧
  fetchInst fetch 0x60064ac6 = some (.compact .add 8 0 9) ∧
  fetchInst fetch 0x60064ac8 = some (.compact .add 16 0 22) ∧
  fetchInst fetch 0x60064aca = some (.addi 23 15) ∧
  fetchInst fetch 0x60064acc = none ∧ storeAt fetch 0x60064acc = none ∧
  stackAt fetch 0x60064acc = some ⟨false, 10, 120⟩ ∧
  fetchInst fetch 0x60064ace = some (.branch false 23 10 0xfffffcc4) ∧
  fetchInst fetch 0x60064ad2 = some (.jump 0x19a)

private def seventh (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064c6c = some (.compact .add 25 0 16) ∧
  fetchInst fetch 0x60064c6e = some (.alu .add 10 8 21) ∧
  fetchInst fetch 0x60064c72 = some (.compact .add 9 0 8) ∧
  fetchInst fetch 0x60064c74 = some (.immediate 8 10 15) ∧
  CopyBlock.Call fetch 0x60064c78 ∧
  fetchInst fetch 0x60064c84 = some (.cshift false 8 16) ∧
  fetchInst fetch 0x60064c86 = some (.equality false false 8 0 0x14e) ∧
  fetchInst fetch 0x60064c8a = some (.compact .add 22 0 27) ∧
  fetchInst fetch 0x60064c8c = some (.compact .add 23 0 20) ∧
  fetchInst fetch 0x60064c8e = some (.alu .add 10 18 9) ∧
  fetchInst fetch 0x60064c92 = none ∧ storeAt fetch 0x60064c92 = none ∧
  stackAt fetch 0x60064c92 = none ∧ loadAt fetch 0x60064c92 = some ⟨10, 10, 15⟩ ∧
  fetchInst fetch 0x60064c96 = some (.compact .add 8 0 9) ∧
  fetchInst fetch 0x60064c98 = none ∧ storeAt fetch 0x60064c98 = none ∧
  stackAt fetch 0x60064c98 = some ⟨false, 27, 112⟩ ∧
  fetchInst fetch 0x60064c9a = none ∧ storeAt fetch 0x60064c9a = none ∧
  stackAt fetch 0x60064c9a = some ⟨false, 20, 108⟩ ∧
  fetchInst fetch 0x60064c9c = some (.compact .add 16 0 25) ∧
  fetchInst fetch 0x60064c9e = some (.jump 0xfffffafe)

private instance (fetch : Fetch) : Decidable (fifth fetch) := by
  unfold fifth
  infer_instance

private instance (fetch : Fetch) : Decidable (sixth fetch) := by
  unfold sixth
  infer_instance

private instance (fetch : Fetch) : Decidable (seventh fetch) := by
  unfold seventh
  infer_instance

def Code (fetch : Fetch) := fifth fetch ∧ sixth fetch ∧ seventh fetch

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 120) = true ∧ wordAllowed allowed (sp + 112) = true ∧
  wordAllowed allowed (sp + 108) = true

def saved (_regs : Reg → UInt32) (data : RV32Memory.Bytes) := data

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let byte := fun off => (data (regs 18 + off)).toUInt32
  if reg = 1 then 0x60064c84
  else if reg = 8 ∨ reg = 9 ∨ reg = 11 then 0
  else if reg = 10 then byte 15
  else if reg = 16 ∨ reg = 25 then byte 13
  else if reg = 26 then byte 14
  else if reg = 20 then RV32Word.load data (regs 2 + 108)
  else if reg = 27 then RV32Word.load data (regs 2 + 112)
  else if reg = 22 then regs 27
  else if reg = 23 then regs 20
  else regs reg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem run {fetch : Fetch} {len : UInt32} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (zero : regs 8 = 0) (size : RV32Word.load data (regs 2 + 120) = len)
    (range14 : regs 23 + 14 < len) (range15 : regs 23 + 15 < len)
    (shift13 : (regs 21 + 13) >>> 16 = 0) (shift14 : (regs 21 + 14) >>> 16 = 0)
    (shift15 : (regs 21 + 15) >>> 16 = 0) (read13 : allowed (regs 18 + 13) = true)
    (read14 : allowed (regs 18 + 14) = true) (read15 : allowed (regs 18 + 15) = true)
    (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 64 ⟨⟨0x60064c32, regs⟩, data⟩ =
      some ⟨⟨0x6006479c, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨fifthCode, sixthCode, seventhCode⟩ := code
  obtain ⟨at4c32, at4c36, at4c38, call4c3c, at4c48, at4c4a, at4c4e, byte13R, byte13S,
    byte13T, byte13, at4c56, at4c58, restore11R, restore11S, restore11, at4c5e⟩ := fifthCode
  obtain ⟨at4aa0, at4aa2, at4aa6, at4aa8, call4aac, at4ab8, at4aba, at4abe, byte14R,
    byte14S, byte14T, byte14, at4ac6, at4ac8, at4aca, restore10R, restore10S, restore10,
    at4ace, at4ad2⟩ := sixthCode
  obtain ⟨at4c6c, at4c6e, at4c72, at4c74, call4c78, at4c84, at4c86, at4c8a, at4c8c, at4c8e,
    byte15R, byte15S, byte15T, byte15, at4c96, restore27R, restore27S, restore27,
    restore20R, restore20S, restore20, at4c9c, at4c9e⟩ := seventhCode
  obtain ⟨slot120, slot112, slot108⟩ := access
  change (regs 21 + 13) >>> UInt32.ofNat (16 : Fin 32).val = 0 at shift13
  change (regs 21 + 14) >>> UInt32.ofNat (16 : Fin 32).val = 0 at shift14
  change (regs 21 + 15) >>> UInt32.ofNat (16 : Fin 32).val = 0 at shift15
  rw [reg_next _ at4c32]
  rw [reg_next _ at4c36]
  rw [reg_next _ at4c38]
  change RV32Memory.run fetch allowed (8 + 53) ⟨⟨0x60064c3c, _⟩, _⟩ = _
  rw [run_append (lift_run (BoxCall.call runtime call4c3c _) allowed _) 53]
  rw [reg_next _ at4c48]
  rw [reg_next _ at4c4a]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, zero, shift13]
  rw [reg_next _ at4c4e]
  rw [load_next _ byte13R byte13S byte13T byte13 (by simpa [Load.address, execute, Op.eval, State.read, State.write] using read13)]
  rw [reg_next _ at4c56]
  rw [reg_next _ at4c58]
  rw [stack_next _ restore11R restore11S restore11 (by exact slot120)]
  rw [reg_next _ at4c5e]
  simp [execute, State.read, State.write, Op.eval, readByte, Load.address, stackExec,
    StackOp.address, size, range14]
  rw [reg_next _ at4aa0]
  rw [reg_next _ at4aa2]
  rw [reg_next _ at4aa6]
  rw [reg_next _ at4aa8]
  change RV32Memory.run fetch allowed (8 + 33) ⟨⟨0x60064aac, _⟩, _⟩ = _
  rw [run_append (lift_run (BoxCall.call runtime call4aac _) allowed _) 33]
  rw [reg_next _ at4ab8]
  rw [reg_next _ at4aba]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, shift14]
  rw [reg_next _ at4abe]
  rw [load_next _ byte14R byte14S byte14T byte14 (by simpa [Load.address, execute, Op.eval, State.read, State.write] using read14)]
  rw [reg_next _ at4ac6]
  rw [reg_next _ at4ac8]
  rw [reg_next _ at4aca]
  rw [stack_next _ restore10R restore10S restore10 (by exact slot120)]
  rw [reg_next _ at4ace]
  simp [execute, State.read, State.write, Op.eval, readByte, Load.address, stackExec,
    StackOp.address, size, range15]
  rw [reg_next _ at4ad2]
  rw [reg_next _ at4c6c]
  rw [reg_next _ at4c6e]
  rw [reg_next _ at4c72]
  rw [reg_next _ at4c74]
  change RV32Memory.run fetch allowed (8 + 11) ⟨⟨0x60064c78, _⟩, _⟩ = _
  rw [run_append (lift_run (BoxCall.call runtime call4c78 _) allowed _) 11]
  rw [reg_next _ at4c84]
  rw [reg_next _ at4c86]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, shift15]
  rw [reg_next _ at4c8a]
  rw [reg_next _ at4c8c]
  rw [reg_next _ at4c8e]
  rw [load_next _ byte15R byte15S byte15T byte15 (by simpa [Load.address, execute, Op.eval, State.read, State.write] using read15)]
  rw [reg_next _ at4c96]
  rw [stack_next _ restore27R restore27S restore27 (by exact slot112)]
  rw [stack_next _ restore20R restore20S restore20 (by exact slot108)]
  rw [reg_next _ at4c9c]
  rw [reg_next _ at4c9e]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, readByte, Load.address,
    stackExec, StackOp.address, saved]
  funext reg
  by_cases r1 : reg = 1
  · subst reg; rfl
  by_cases r8 : reg = 8
  · subst reg; rfl
  by_cases r9 : reg = 9
  · subst reg; rfl
  by_cases r10 : reg = 10
  · subst reg; rfl
  by_cases r11 : reg = 11
  · subst reg; rfl
  by_cases r16 : reg = 16
  · subst reg; rfl
  by_cases r20 : reg = 20
  · subst reg; rfl
  by_cases r22 : reg = 22
  · subst reg; rfl
  by_cases r23 : reg = 23
  · subst reg; rfl
  by_cases r25 : reg = 25
  · subst reg; rfl
  by_cases r26 : reg = 26
  · subst reg; rfl
  by_cases r27 : reg = 27
  · subst reg; rfl
  simp [registers, *]

end LeanKey.Machine.LoopInLast

#print axioms LeanKey.Machine.LoopInLast.run
