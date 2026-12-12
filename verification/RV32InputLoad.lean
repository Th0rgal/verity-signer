import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.InputLoad

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064224 = some (.alu .add 9 27 21) ∧
  CopyBlock.Call fetch 0x60064228 ∧
  fetchInst fetch 0x60064234 = some (.srli 10 9 16) ∧
  fetchInst fetch 0x60064238 = some (.equality false false 10 0 0xb9c) ∧
  fetchInst fetch 0x6006423c = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch 0x60064240 = some (.immediate 10 10 0) ∧
  fetchInst fetch 0x60064244 = some (.compact .add 10 10 9) ∧
  fetchInst fetch 0x60064246 = none ∧ storeAt fetch 0x60064246 = none ∧
  stackAt fetch 0x60064246 = none ∧ loadAt fetch 0x60064246 = some ⟨10, 24, 0⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  let sum := regs 27 + regs 21
  let addr := Wipe.base + sum
  if r = 24 then (data addr).toUInt32 else if r = 10 then addr else
  if r = 11 then 0 else if r = 1 then 0x60064234 else if r = 9 then sum else regs r

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (regs : Reg → UInt32) (data : Bytes) (allowed : Writable)
    (bound : regs 27 + regs 21 < 65536)
    (readable : allowed (Wipe.base + (regs 27 + regs 21)) = true) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x60064224, regs⟩, data⟩ =
      some ⟨⟨0x6006424a, registers regs data⟩, data⟩ := by
  obtain ⟨add, call, shift, branch, base, mv, addr, nr, ns, nt, load⟩ := code
  unfold CopyBlock.Call at call
  dsimp only at call
  have high : (regs 27 + regs 21) >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)
  change (regs 27 + regs 21) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [reg_next _ add]
  change RV32Memory.run fetch allowed (8 + 6) ⟨⟨0x60064228, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 6]
  rw [reg_next _ shift, reg_next _ branch]
  rw [reg_next (.immediate 10 0 Wipe.base) (by
    simpa [execute, State.read, State.write, Wipe.called, Op.eval, high] using base)]
  rw [reg_next _ (by simpa [execute, State.read, State.write, Wipe.called, Op.eval, high] using mv)]
  rw [reg_next _ (by simpa [execute, State.read, State.write, Wipe.called, Op.eval, high] using addr)]
  rw [load_next ⟨10, 24, 0⟩]
  all_goals simp [RV32Memory.run, execute, State.read, State.write, Wipe.called, Op.eval, high,
    nr, ns, nt, load, readByte, Load.address, readable]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  simp [registers, zero]
  split <;> simp_all

end LeanKey.Machine.InputLoad

#print axioms LeanKey.Machine.InputLoad.run
