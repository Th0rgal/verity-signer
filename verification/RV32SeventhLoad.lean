import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.SeventhLoad

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064418 = some (.compact .add 25 0 26) ∧
  fetchInst fetch 0x6006441a = some (.compact .add 26 0 9) ∧
  fetchInst fetch 0x6006441c = none ∧
  storeAt fetch 0x6006441c = none ∧
  stackAt fetch 0x6006441c = some ⟨false, 9, 20⟩ ∧
  fetchInst fetch 0x6006441e = some (.compact .add 9 9 24) ∧
  CopyBlock.Call fetch 0x60064420 ∧
  fetchInst fetch 0x6006442c = some (.srli 10 9 16) ∧
  fetchInst fetch 0x60064430 = some (.equality false false 10 0 0x9a4) ∧
  fetchInst fetch 0x60064434 = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch 0x60064438 = some (.immediate 10 10 0) ∧
  fetchInst fetch 0x6006443c = some (.compact .add 10 10 9) ∧
  fetchInst fetch 0x6006443e = none ∧
  storeAt fetch 0x6006443e = none ∧
  stackAt fetch 0x6006443e = none ∧
  loadAt fetch 0x6006443e = some ⟨10, 16, 0⟩ ∧
  fetchInst fetch 0x60064442 = some (.compact .add 9 0 26) ∧
  fetchInst fetch 0x60064444 = some (.compact .add 26 0 25) ∧
  fetchInst fetch 0x60064446 = some (.jump 4)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  let addr := Wipe.base + (RV32Word.load data (regs 2 + 20) + regs 24)
  if r = 1 then 0x6006442c else
  if r = 11 then 0 else
  if r = 25 then regs 26 else
  if r = 10 then addr else
  if r = 16 then (data addr).toUInt32 else regs r

set_option maxRecDepth 8192 in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (regs : Reg → UInt32) (data : Bytes) (allowed : Writable)
    (slot : wordAllowed allowed (regs 2 + 20) = true)
    (bound : RV32Word.load data (regs 2 + 20) + regs 24 < 65536)
    (readable : allowed (Wipe.base + (RV32Word.load data (regs 2 + 20) + regs 24)) = true) :
    RV32Memory.run fetch allowed 21 ⟨⟨0x60064418, regs⟩, data⟩ =
      some ⟨⟨0x6006444a, registers regs data⟩, data⟩ := by
  obtain ⟨mv18, mv1a, snr, sns, stack, add, call, shift, branch, base, same, addr, nr, ns, nt, ld, mv42, mv44, jump⟩ := code
  unfold CopyBlock.Call at call
  dsimp only at call
  have high : (RV32Word.load data (regs 2 + 20) + regs 24) >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)
  change (RV32Word.load data (regs 2 + 20) + regs 24) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [reg_next _ mv18, reg_next _ mv1a]
  rw [stack_next ⟨false, 9, 20⟩ snr sns stack (by exact slot), reg_next _ add]
  change RV32Memory.run fetch allowed (8 + 9) ⟨⟨0x60064420, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 9]
  rw [reg_next _ shift, reg_next _ branch]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, stackExec, StackOp.address, high]
  rw [reg_next _ base, reg_next _ same, reg_next _ addr,
    load_next ⟨10, 16, 0⟩ nr ns nt ld (by simpa [execute, State.read, State.write, Op.eval, Load.address] using readable)]
  rw [reg_next _ mv42, reg_next _ mv44, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, readByte, Load.address]
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h2 : r = 2
  · subst r; rfl
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h16 : r = 16
  · subst r; rfl
  by_cases h18 : r = 18
  · subst r; rfl
  by_cases h22 : r = 22
  · subst r; rfl
  by_cases h25 : r = 25
  · subst r; rfl
  by_cases h26 : r = 26
  · subst r; rfl
  by_cases h27 : r = 27
  · subst r; rfl
  simp [registers, *]

end LeanKey.Machine.SeventhLoad

#print axioms LeanKey.Machine.SeventhLoad.run
