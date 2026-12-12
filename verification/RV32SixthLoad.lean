import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.SixthLoad

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600643e2 = some (.alu .add 9 19 21) ∧
  CopyBlock.Call fetch 0x600643e6 ∧
  fetchInst fetch 0x600643f2 = some (.srli 10 9 16) ∧
  fetchInst fetch 0x600643f6 = some (.equality false false 10 0 0x9de) ∧
  fetchInst fetch 0x600643fa = some (.compact .add 21 0 24) ∧
  fetchInst fetch 0x600643fc = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch 0x60064400 = some (.immediate 10 10 0) ∧
  fetchInst fetch 0x60064404 = some (.compact .add 10 10 9) ∧
  fetchInst fetch 0x60064406 = none ∧ storeAt fetch 0x60064406 = none ∧
  stackAt fetch 0x60064406 = none ∧ loadAt fetch 0x60064406 = some ⟨10, 9, 0⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  let addr := Wipe.base + (regs 19 + regs 21)
  if r = 9 then (data addr).toUInt32 else if r = 10 then addr else
  if r = 21 then regs 24 else if r = 11 then 0 else if r = 1 then 0x600643f2 else regs r

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (regs : Reg → UInt32) (data : Bytes) (allowed : Writable)
    (bound : regs 19 + regs 21 < 65536)
    (readable : allowed (Wipe.base + (regs 19 + regs 21)) = true) :
    RV32Memory.run fetch allowed 16 ⟨⟨0x600643e2, regs⟩, data⟩ =
      some ⟨⟨0x6006440a, registers regs data⟩, data⟩ := by
  obtain ⟨add, call, shift, branch, copy, base, mv, addr, nr, ns, nt, load⟩ := code
  unfold CopyBlock.Call at call
  dsimp only at call
  have high : (regs 19 + regs 21) >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)
  change (regs 19 + regs 21) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [reg_next _ add]
  change RV32Memory.run fetch allowed (8 + 7) ⟨⟨0x600643e6, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 7]
  rw [reg_next _ shift, reg_next _ branch]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, high]
  rw [reg_next _ copy, reg_next _ base, reg_next _ mv, reg_next _ addr, load_next ⟨10, 9, 0⟩]
  all_goals simp [RV32Memory.run, execute, Op.eval, State.read, State.write, nr, ns, nt, load,
    readByte, Load.address, readable]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  by_cases dst : r = 9 <;> by_cases arg : r = 10 <;> by_cases saved : r = 21 <;>
    simp_all [registers]

end LeanKey.Machine.SixthLoad

#print axioms LeanKey.Machine.SixthLoad.run
