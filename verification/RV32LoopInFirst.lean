import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LoopInFirst

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600649e8 = some (.branch false 10 22 0x1c8) ∧
  fetchInst fetch 0x600649ec = some (.alu .add 10 8 21) ∧
  fetchInst fetch 0x600649f0 = some (.compact .add 9 0 8) ∧
  fetchInst fetch 0x600649f2 = some (.immediate 8 10 8) ∧
  CopyBlock.Call fetch 0x600649f6 ∧
  fetchInst fetch 0x60064a02 = some (.cshift false 8 16) ∧
  fetchInst fetch 0x60064a04 = some (.equality false false 8 0 0x3d0) ∧
  fetchInst fetch 0x60064a08 = some (.alu .add 10 18 9) ∧
  fetchInst fetch 0x60064a0c = none ∧ storeAt fetch 0x60064a0c = none ∧
  stackAt fetch 0x60064a0c = none ∧ loadAt fetch 0x60064a0c = some ⟨10, 24, 8⟩ ∧
  fetchInst fetch 0x60064a10 = some (.compact .add 8 0 9) ∧
  fetchInst fetch 0x60064a12 = some (.immediate 10 23 9) ∧
  fetchInst fetch 0x60064a16 = some (.branch true 10 22 0x1a4) ∧
  fetchInst fetch 0x60064bba = some (.alu .add 10 8 21) ∧
  fetchInst fetch 0x60064bbe = some (.compact .add 9 0 8) ∧
  fetchInst fetch 0x60064bc0 = some (.immediate 8 10 9) ∧
  CopyBlock.Call fetch 0x60064bc4 ∧
  fetchInst fetch 0x60064bd0 = some (.cshift false 8 16) ∧
  fetchInst fetch 0x60064bd2 = some (.equality false false 8 0 0x202) ∧
  fetchInst fetch 0x60064bd6 = some (.alu .add 10 18 9) ∧
  fetchInst fetch 0x60064bda = none ∧ storeAt fetch 0x60064bda = none ∧
  stackAt fetch 0x60064bda = none ∧ loadAt fetch 0x60064bda = some ⟨10, 10, 9⟩ ∧
  fetchInst fetch 0x60064bde = none ∧ storeAt fetch 0x60064bde = none ∧
  stackAt fetch 0x60064bde = some ⟨true, 10, 72⟩ ∧
  fetchInst fetch 0x60064be0 = some (.compact .add 8 0 9) ∧
  fetchInst fetch 0x60064be2 = some (.immediate 10 23 10) ∧
  fetchInst fetch 0x60064be6 = some (.branch true 10 22 0xfffffe3e)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (r : Reg) : UInt32 :=
  if r = 24 then (data (regs 18 + 8)).toUInt32 else if r = 10 then regs 23 + 10 else
  if r = 8 ∨ r = 9 ∨ r = 11 then 0 else if r = 1 then 0x60064bd0 else regs r

def saved (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  RV32Word.store data (regs 2 + 72) (data (regs 18 + 9)).toUInt32

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} {len : UInt32} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (zero : regs 8 = 0) (size : regs 22 = len) (start : regs 10 = regs 23 + 8)
    (in8 : regs 23 + 8 < len) (in9 : regs 23 + 9 < len)
    (hi8 : (regs 21 + 8) >>> 16 = 0) (hi9 : (regs 21 + 9) >>> 16 = 0)
    (read8 : allowed (regs 18 + 8) = true) (read9 : allowed (regs 18 + 9) = true)
    (slot : wordAllowed allowed (regs 2 + 72) = true) :
    RV32Memory.run fetch allowed 38 ⟨⟨0x600649e8, regs⟩, data⟩ =
      some ⟨⟨if regs 23 + 10 < len then 0x60064a24 else 0x60064bea, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨entry, sum8, copy8, off8, call8, shift8, trap8, addr8, nr8, ns8, nt8, ld8,
    restore8, inc9, branch9, sum9, copy9, off9, call9, shift9, trap9, addr9, nr9, ns9, nt9, ld9,
    nr, ns, spill, restore9, inc10, branch10⟩ := code
  change (regs 21 + 8) >>> UInt32.ofNat (16 : Fin 32).val = 0 at hi8
  change (regs 21 + 9) >>> UInt32.ofNat (16 : Fin 32).val = 0 at hi9
  rw [reg_next _ entry]
  simp [execute, State.read, start, size, in8]
  rw [reg_next _ sum8, reg_next _ copy8, reg_next _ off8]
  change RV32Memory.run fetch allowed (8 + 26) ⟨⟨0x600649f6, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call8 _) allowed _) 26,
    reg_next _ shift8, reg_next _ trap8]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, zero, hi8]
  rw [reg_next _ addr8, load_next ⟨10, 24, 8⟩ nr8 ns8 nt8 ld8
    (by simpa [Load.address, execute, Op.eval, State.read, State.write] using read8),
    reg_next _ restore8, reg_next _ inc9, reg_next _ branch9]
  simp [execute, State.read, State.write, readByte, Load.address, Op.eval, size, in9]
  rw [reg_next _ sum9, reg_next _ copy9, reg_next _ off9]
  change RV32Memory.run fetch allowed (8 + 8) ⟨⟨0x60064bc4, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call9 _) allowed _) 8,
    reg_next _ shift9, reg_next _ trap9]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, hi9]
  rw [reg_next _ addr9, load_next ⟨10, 10, 9⟩ nr9 ns9 nt9 ld9
    (by simpa [Load.address, execute, Op.eval, State.read, State.write] using read9),
    stack_next ⟨true, 10, 72⟩ nr ns spill (by exact slot),
    reg_next _ restore9, reg_next _ inc10, reg_next _ branch10]
  simp [RV32Memory.run, execute, State.read, State.write, Op.eval, readByte, Load.address,
    stackExec, StackOp.address, size, saved]
  constructor
  · split <;> rfl
  funext r
  by_cases z : r = 0
  · subst r; rfl
  by_cases a : r = 8
  · subst r; rfl
  by_cases b : r = 9
  · subst r; rfl
  by_cases c : r = 10
  · subst r; rfl
  by_cases d : r = 11
  · subst r; rfl
  by_cases e : r = 24
  · subst r; rfl
  by_cases f : r = 1
  · subst r; rfl
  simp [registers, z, a, b, c, d, e, f]

end LeanKey.Machine.LoopInFirst

#print axioms LeanKey.Machine.LoopInFirst.run
