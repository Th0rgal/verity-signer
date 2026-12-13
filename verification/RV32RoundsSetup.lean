import verification.RV32Wipe

set_option autoImplicit false

namespace LeanKey.Machine.RoundsSetup

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006248e = some (.compact .add 19 0 11) ∧
  fetchInst fetch 0x60062490 = some (.immediate 11 0 Wipe.base) ∧
  fetchInst fetch 0x60062494 = some (.immediate 24 11 0) ∧
  fetchInst fetch 0x60062498 = some (.alu .xor 10 10 24) ∧
  fetchInst fetch 0x6006249c = some (.aluImm .sltu 8 10 1) ∧
  fetchInst fetch 0x600624a0 = some (.immediate 10 0 0xccccd000) ∧
  fetchInst fetch 0x600624a4 = some (.immediate 10 10 0xfffffccd) ∧
  fetchInst fetch 0x600624a8 = none ∧
  storeAt fetch 0x600624a8 = none ∧
  stackAt fetch 0x600624a8 = none ∧
  loadAt fetch 0x600624a8 = none ∧
  wordAt fetch 0x600624a8 = some ⟨true, 2, 10, 372⟩ ∧
  fetchInst fetch 0x600624ac = some (.li 10 0x2000) ∧
  fetchInst fetch 0x600624ae = some (.addi 10 0xffffffe7) ∧
  fetchInst fetch 0x600624b0 = none ∧
  storeAt fetch 0x600624b0 = none ∧
  stackAt fetch 0x600624b0 = some ⟨true, 10, 24⟩ ∧
  fetchInst fetch 0x600624b2 = some (.immediate 10 0 0x80008000) ∧
  fetchInst fetch 0x600624b6 = some (.addi 10 8) ∧
  fetchInst fetch 0x600624b8 = none ∧
  storeAt fetch 0x600624b8 = none ∧
  stackAt fetch 0x600624b8 = some ⟨true, 10, 0⟩ ∧
  fetchInst fetch 0x600624ba = some (.immediate 10 0 0x80000000) ∧
  fetchInst fetch 0x600624be = some (.addi 10 1) ∧
  fetchInst fetch 0x600624c0 = none ∧
  storeAt fetch 0x600624c0 = none ∧
  stackAt fetch 0x600624c0 = some ⟨true, 10, 8⟩ ∧
  fetchInst fetch 0x600624c2 = some (.immediate 10 0 0x60074000) ∧
  fetchInst fetch 0x600624c6 = some (.immediate 10 10 0x3ac) ∧
  fetchInst fetch 0x600624ca = none ∧
  storeAt fetch 0x600624ca = none ∧
  stackAt fetch 0x600624ca = some ⟨true, 10, 12⟩ ∧
  fetchInst fetch 0x600624cc = some (.li 10 0x8000) ∧
  fetchInst fetch 0x600624ce = some (.immediate 10 10 0x82) ∧
  fetchInst fetch 0x600624d2 = none ∧
  storeAt fetch 0x600624d2 = none ∧
  stackAt fetch 0x600624d2 = some ⟨true, 10, 4⟩ ∧
  fetchInst fetch 0x600624d4 = some (.immediate 10 0 0x60074000) ∧
  fetchInst fetch 0x600624d8 = some (.immediate 10 10 0x354) ∧
  fetchInst fetch 0x600624dc = none ∧
  storeAt fetch 0x600624dc = none ∧
  stackAt fetch 0x600624dc = some ⟨true, 10, 20⟩ ∧
  fetchInst fetch 0x600624de = none ∧
  storeAt fetch 0x600624de = none ∧
  stackAt fetch 0x600624de = none ∧
  loadAt fetch 0x600624de = none ∧
  wordAt fetch 0x600624de = some ⟨true, 2, 24, 376⟩ ∧
  fetchInst fetch 0x600624e2 = some (.jump 0xac)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (top : UInt32) : Prop :=
  wordAllowed allowed (top + 372) = true ∧
  wordAllowed allowed (top + 24) = true ∧
  wordAllowed allowed (top + 0) = true ∧
  wordAllowed allowed (top + 8) = true ∧
  wordAllowed allowed (top + 12) = true ∧
  wordAllowed allowed (top + 4) = true ∧
  wordAllowed allowed (top + 20) = true ∧
  wordAllowed allowed (top + 376) = true

def saved (top : UInt32) (data : RV32Memory.Bytes) :=
  let data := RV32Word.store data (top + 372) 0xcccccccd
  let data := RV32Word.store data (top + 24) 0x1fe7
  let data := RV32Word.store data (top + 0) 0x80008008
  let data := RV32Word.store data (top + 8) 0x80000001
  let data := RV32Word.store data (top + 12) 0x600743ac
  let data := RV32Word.store data (top + 4) 0x8082
  let data := RV32Word.store data (top + 20) 0x60074354
  RV32Word.store data (top + 376) Wipe.base

def registers (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 19 then 0 else if r = 11 ∨ r = 24 then Wipe.base else
  if r = 8 then 1 else if r = 10 then 0x60074354 else regs r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2))
    (base : regs 10 = Wipe.base) (zero : regs 11 = 0) :
    RV32Memory.run fetch allowed 28 ⟨⟨0x6006248e, regs⟩, data⟩ =
      some ⟨⟨0x6006258e, registers regs⟩, saved (regs 2) data⟩ := by
  obtain ⟨slot372, slot24, slot0, slot8, slot12, slot4, slot20, slot376⟩ := access
  obtain ⟨i8e, i90, i94, i98,
    i9c, ia0, ia4, ia8a, ia8b, ia8c, ia8d, ia8,
    iac, iae, ib0a, ib0b, ib0, ib2,
    ib6, ib8a, ib8b, ib8, iba, ibe,
    ic0a, ic0b, ic0, ic2, ic6, icaa, icab, ica,
    icc, ice, id2a, id2b, id2, id4,
    id8, idca, idcb, idc, idea, ideb, idec, ided, ide, ie2⟩ := code
  rw [reg_next _ i8e,
    reg_next _ i90,
    reg_next _ i94,
    reg_next _ i98]
  simp [execute, Op.eval, State.read, State.write, base, zero, Wipe.base]
  rw [reg_next _ i9c,
    reg_next _ ia0,
    reg_next _ ia4,
    RV32Memory.word_next ⟨true, 2, 10, 372⟩ ia8a ia8b ia8c ia8d ia8 (by exact slot372)]
  simp [execute, Op.eval, State.read, State.write, wordExec, WordOp.address]
  rw [reg_next _ iac,
    reg_next _ iae,
    stack_next ⟨true, 10, 24⟩ ib0a ib0b ib0 (by exact slot24),
    reg_next _ ib2]
  simp [execute, State.read, State.write, stackExec, StackOp.address]
  rw [reg_next _ ib6,
    stack_next ⟨true, 10, 0⟩ ib8a ib8b ib8 (by exact slot0),
    reg_next _ iba,
    reg_next _ ibe]
  simp [execute, State.read, State.write, stackExec, StackOp.address]
  rw [stack_next ⟨true, 10, 8⟩ ic0a ic0b ic0 (by exact slot8),
    reg_next _ ic2,
    reg_next _ ic6,
    stack_next ⟨true, 10, 12⟩ icaa icab ica (by exact slot12)]
  simp [execute, State.read, State.write, stackExec, StackOp.address]
  rw [reg_next _ icc,
    reg_next _ ice,
    stack_next ⟨true, 10, 4⟩ id2a id2b id2 (by exact slot4),
    reg_next _ id4]
  simp [execute, State.read, State.write, stackExec, StackOp.address]
  rw [reg_next _ id8,
    stack_next ⟨true, 10, 20⟩ idca idcb idc (by exact slot20),
    RV32Memory.word_next ⟨true, 2, 24, 376⟩ idea ideb idec ided ide (by exact slot376),
    reg_next _ ie2]
  simp [RV32Memory.run, execute, State.read, State.write, wordExec, WordOp.address, stackExec, StackOp.address, saved, Wipe.base]
  funext r
  by_cases z : r = 0
  · subst r; rfl
  by_cases dst : r = 10
  · subst r; rfl
  by_cases flag : r = 8
  · subst r; rfl
  by_cases arena : r = 24
  · subst r; rfl
  by_cases arg : r = 11
  · subst r; rfl
  simp [registers, z, dst, flag, arena, arg]

end LeanKey.Machine.RoundsSetup

#print axioms LeanKey.Machine.RoundsSetup.run
