import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.RegionRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) (pc : UInt32) (src tmp out : Reg) (trap : UInt32) : Prop :=
  src ≠ 0 ∧ tmp ≠ 0 ∧ tmp ≠ 1 ∧ tmp ≠ 10 ∧ tmp ≠ 11 ∧ out ≠ 0 ∧
  fetchInst fetch pc = some (.alu .add tmp src 21) ∧ CopyBlock.Call fetch (pc + 4) ∧
  fetchInst fetch (pc + 16) = some (.srli 10 tmp 16) ∧
  fetchInst fetch (pc + 20) = some (.equality false false 10 0 trap) ∧
  fetchInst fetch (pc + 24) = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch (pc + 28) = some (.immediate 10 10 0) ∧
  fetchInst fetch (pc + 32) = some (.compact .add 10 10 tmp) ∧
  fetchInst fetch (pc + 34) = none ∧ storeAt fetch (pc + 34) = none ∧
  stackAt fetch (pc + 34) = none ∧ loadAt fetch (pc + 34) = some ⟨10, out, 0⟩

instance (fetch : Fetch) (pc : UInt32) (src tmp out : Reg) (trap : UInt32) :
    Decidable (Code fetch pc src tmp out trap) := by
  unfold Code
  infer_instance

def Layout (fetch : Fetch) : Prop :=
  Code fetch 0x60064224 27 9 24 0xb9c ∧ Code fetch 0x60064370 18 8 19 0xa50 ∧
  Code fetch 0x6006425a 26 8 10 0xb66 ∧ Code fetch 0x600643a8 18 9 8 0xa18 ∧
  Code fetch 0x60064294 23 9 20 0xb2c

instance (fetch : Fetch) : Decidable (Layout fetch) := by unfold Layout; infer_instance

def registers (regs : Reg → UInt32) (data : Bytes) (pc : UInt32) (src tmp out r : Reg) : UInt32 :=
  let sum := regs src + regs 21
  let addr := Wipe.base + sum
  if r = out then (data addr).toUInt32 else if r = 10 then addr else
  Wipe.called (fun k => if k = tmp then sum else regs k) (pc + 16) r

theorem run {fetch : Fetch} {pc trap : UInt32} {src tmp out : Reg}
    (code : Code fetch pc src tmp out trap)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32) (data : Bytes)
    (allowed : Writable) (bound : regs src + regs 21 < 65536)
    (readable : allowed (Wipe.base + (regs src + regs 21)) = true) :
    RV32Memory.run fetch allowed 15 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 38, registers regs data pc src tmp out⟩, data⟩ := by
  obtain ⟨hs, ht, h1, h10, h11, ho, add, call, shift, branch, base, mv, addr, nr, ns, nt, ld⟩ := code
  unfold CopyBlock.Call at call
  dsimp only at call
  have high : (regs src + regs 21) >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)
  change (regs src + regs 21) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [reg_next _ add]
  change RV32Memory.run fetch allowed (8 + 6) ⟨⟨pc + 4, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 6]
  rw [reg_next _ (by simpa [UInt32.add_assoc] using shift)]
  rw [reg_next _ (by simpa [execute, UInt32.add_assoc] using branch)]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, hs, ht, h1, h10, h11,
    high, UInt32.add_assoc]
  rw [reg_next _ (by simpa using base)]
  rw [reg_next _ (by simpa [execute, UInt32.add_assoc] using mv)]
  rw [reg_next _ (by simpa [execute, UInt32.add_assoc] using addr)]
  rw [load_next ⟨10, out, 0⟩]
  all_goals simp [RV32Memory.run, execute, State.read, State.write, Op.eval,
    ht, h1, h10, h11, UInt32.add_assoc, nr, ns, nt, ld, readByte, Load.address, readable]
  funext r
  by_cases zero : r = 0
  · subst r; simp [registers, Wipe.called, Ne.symm ho, Ne.symm ht]
  by_cases arg : r = 10 <;> simp [registers, Wipe.called, zero, arg]

end LeanKey.Machine.RegionRead

#print axioms LeanKey.Machine.RegionRead.run
