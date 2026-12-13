import verification.RV32CopyBlock

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanKey.Machine.RegionRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Tail (fetch : Fetch) (pc : UInt32) (tmp out : Reg) (trap : UInt32) : Prop :=
  tmp ≠ 0 ∧ tmp ≠ 1 ∧ tmp ≠ 10 ∧ tmp ≠ 11 ∧ out ≠ 0 ∧ CopyBlock.Call fetch pc ∧
  fetchInst fetch (pc + 12) = some (.srli 10 tmp 16) ∧
  fetchInst fetch (pc + 16) = some (.equality false false 10 0 trap) ∧
  fetchInst fetch (pc + 20) = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch (pc + 24) = some (.immediate 10 10 0) ∧
  fetchInst fetch (pc + 28) = some (.compact .add 10 10 tmp) ∧
  fetchInst fetch (pc + 30) = none ∧ storeAt fetch (pc + 30) = none ∧
  stackAt fetch (pc + 30) = none ∧ loadAt fetch (pc + 30) = some ⟨10, out, 0⟩

instance (f p t o d) : Decidable (Tail f p t o d) := by unfold Tail; infer_instance

def Code (fetch : Fetch) (pc : UInt32) (src tmp out : Reg) (trap : UInt32) : Prop :=
  src ≠ 0 ∧ fetchInst fetch pc = some (.alu .add tmp src 21) ∧ Tail fetch (pc + 4) tmp out trap

def Compact (fetch : Fetch) (pc : UInt32) (tmp out : Reg) : Prop :=
  fetchInst fetch pc = some (.compact .add tmp tmp 21) ∧ Tail fetch (pc + 2) tmp out (0x60064dd4 - (pc + 18))

instance (f p t o) : Decidable (Compact f p t o) := by unfold Compact; infer_instance

instance (fetch : Fetch) (pc : UInt32) (src tmp out : Reg) (trap : UInt32) :
    Decidable (Code fetch pc src tmp out trap) := by
  unfold Code
  infer_instance

def Layout (fetch : Fetch) : Prop :=
  Code fetch 0x60064224 27 9 24 0xb9c ∧ Code fetch 0x60064370 18 8 19 0xa50 ∧
  Code fetch 0x6006425a 26 8 10 0xb66 ∧ Code fetch 0x600643a8 18 9 8 0xa18 ∧
  Code fetch 0x60064294 23 9 20 0xb2c

instance (fetch : Fetch) : Decidable (Layout fetch) := by unfold Layout; infer_instance

def result (regs : Reg → UInt32) (data : Bytes) (link : UInt32) (src tmp out r : Reg) : UInt32 :=
  let sum := regs src + regs 21
  let addr := Wipe.base + sum
  if r = out then (data addr).toUInt32 else if r = 10 then addr else
  Wipe.called (fun k => if k = tmp then sum else regs k) link r

def registers (regs : Reg → UInt32) (data : Bytes) (pc : UInt32) (src tmp out : Reg) :=
  result regs data (pc + 16) src tmp out

theorem tailRun {fetch : Fetch} {pc trap : UInt32} {src tmp out : Reg}
    (code : Tail fetch pc tmp out trap) (hs : src ≠ 0)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32) (data : Bytes)
    (allowed : Writable) (bound : regs src + regs 21 < 65536)
    (readable : allowed (Wipe.base + (regs src + regs 21)) = true) :
    RV32Memory.run fetch allowed 14 ⟨⟨pc, (execute ⟨pc, regs⟩ (.alu .add tmp src 21)).regs⟩, data⟩ =
      some ⟨⟨pc + 34, result regs data (pc + 12) src tmp out⟩, data⟩ := by
  obtain ⟨ht, h1, h10, h11, ho, call, shift, branch, base, mv, addr, nr, ns, nt, ld⟩ := code
  unfold CopyBlock.Call at call
  dsimp only at call
  have high : (regs src + regs 21) >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)
  change (regs src + regs 21) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [show 14 = 8 + 6 by decide]
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 6]
  rw [reg_next _ shift]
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
  · subst r; simp [result, Wipe.called, Ne.symm ho, Ne.symm ht]
  by_cases arg : r = 10 <;> simp [result, Wipe.called, zero, arg]

theorem run {fetch : Fetch} {pc trap : UInt32} {src tmp out : Reg}
    (code : Code fetch pc src tmp out trap)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32) (data : Bytes)
    (allowed : Writable) (bound : regs src + regs 21 < 65536)
    (readable : allowed (Wipe.base + (regs src + regs 21)) = true) :
    RV32Memory.run fetch allowed 15 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 38, registers regs data pc src tmp out⟩, data⟩ := by
  obtain ⟨hs, add, tail⟩ := code
  rw [reg_next _ add]
  have ran := tailRun tail hs runtime regs data allowed bound readable
  simp only [UInt32.add_assoc, UInt32.reduceAdd] at ran
  exact ran

theorem compactRun {fetch : Fetch} {pc : UInt32} {tmp out : Reg} (code : Compact fetch pc tmp out)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32) (data : Bytes)
    (allowed : Writable) (bound : regs tmp + regs 21 < 65536)
    (readable : allowed (Wipe.base + (regs tmp + regs 21)) = true) :
    RV32Memory.run fetch allowed 15 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 36, result regs data (pc + 14) tmp tmp out⟩, data⟩ := by
  rw [reg_next _ code.1]
  have ran := tailRun code.2 code.2.1 runtime regs data allowed bound readable
  simp only [UInt32.add_assoc, UInt32.reduceAdd] at ran
  exact ran

end LeanKey.Machine.RegionRead

#print axioms LeanKey.Machine.RegionRead.tailRun
#print axioms LeanKey.Machine.RegionRead.compactRun
#print axioms LeanKey.Machine.RegionRead.run
