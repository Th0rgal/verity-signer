import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LoopInMiddle

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Stack (fetch : Fetch) (pc : UInt32) (src : Reg) (slot : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = some ⟨true, src, slot⟩

instance (fetch : Fetch) (pc : UInt32) (src : Reg) (slot : UInt32) :
    Decidable (Stack fetch pc src slot) := by unfold Stack; infer_instance

def Prefix (fetch : Fetch) (pc delta : UInt32) (dst : Reg) : Prop :=
  fetchInst fetch pc = some (.alu .add 10 8 21) ∧
  fetchInst fetch (pc + 4) = some (.compact .add 9 0 8) ∧
  fetchInst fetch (pc + 6) = some (.immediate 8 10 delta) ∧
  CopyBlock.Call fetch (pc + 10) ∧
  fetchInst fetch (pc + 22) = some (.cshift false 8 16) ∧
  fetchInst fetch (pc + 24) = some (.equality false false 8 0 (0x60064dd4 - (pc + 24))) ∧
  fetchInst fetch (pc + 28) = some (.alu .add 10 18 9) ∧
  fetchInst fetch (pc + 32) = none ∧ storeAt fetch (pc + 32) = none ∧
  stackAt fetch (pc + 32) = none ∧ loadAt fetch (pc + 32) = some ⟨10, dst, delta⟩

instance (fetch : Fetch) (pc delta : UInt32) (dst : Reg) : Decidable (Prefix fetch pc delta dst) := by
  unfold Prefix
  infer_instance

def secondCode (fetch : Fetch) : Prop :=
  Prefix fetch 0x60064a24 10 10 ∧
  Stack fetch 0x60064a48 10 68 ∧
  fetchInst fetch 0x60064a4a = some (.compact .add 8 0 9) ∧
  fetchInst fetch 0x60064a4c = some (.immediate 10 23 11) ∧
  fetchInst fetch 0x60064a50 = some (.branch true 10 22 0x1a4)

instance (fetch : Fetch) : Decidable (secondCode fetch) := by unfold secondCode; infer_instance

def secondRegs (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 10 then regs 23 + 11 else if r = 9 ∨ r = 11 then 0 else
  if r = 1 then 0x60064a3a else regs r

private theorem second {fetch : Fetch} {len : UInt32} (code : secondCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (zero : regs 8 = 0) (limit : regs 22 = len)
    (inside : regs 23 + 11 < len) (high : (regs 21 + 10) >>> 16 = 0)
    (readable : allowed (regs 18 + 10) = true)
    (slot68 : wordAllowed allowed (regs 2 + 68) = true)
    :
    RV32Memory.run fetch allowed 19 ⟨⟨0x60064a24, regs⟩, data⟩ =
      some ⟨⟨0x60064bf4, secondRegs regs⟩,
        RV32Word.store data (regs 2 + 68) (data (regs 18 + 10)).toUInt32⟩ := by
  obtain ⟨head, spill, restore, inc, jump⟩ := code
  obtain ⟨add, copy, off, call, shift, guardPC, addr, nr, ns, nt, load⟩ := head
  simp only [UInt32.reduceAdd] at copy off call shift guardPC addr nr ns nt load
  unfold CopyBlock.Call at call
  dsimp only at call
  change (regs 21 + 10) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [reg_next _ add, reg_next _ copy, reg_next _ off]
  change RV32Memory.run fetch allowed (8 + 8) ⟨⟨0x60064a2e, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 8]
  rw [reg_next _ shift, reg_next _ guardPC]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, zero, high]
  rw [reg_next _ addr, load_next ⟨10, 10, 10⟩ nr ns nt load (by simpa [Load.address, execute,
    State.read, State.write, Op.eval] using readable)]
  rw [stack_next ⟨true, 10, 68⟩ spill.1 spill.2.1 spill.2.2 (by exact slot68),
    reg_next _ restore,
    reg_next _ inc,
    reg_next _ jump]
  simp [RV32Memory.run, stackExec, StackOp.address, readByte, Load.address, execute, Op.eval,
    State.read, State.write, limit, inside]
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h8 : r = 8
  · subst r; simp [secondRegs, zero]
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  simp [secondRegs, *]

def thirdCode (fetch : Fetch) : Prop :=
  Prefix fetch 0x60064bf4 11 25 ∧
  fetchInst fetch 0x60064c18 = some (.compact .add 8 0 9) ∧
  fetchInst fetch 0x60064c1a = some (.immediate 10 23 12) ∧
  Stack fetch 0x60064c1e 25 64 ∧
  fetchInst fetch 0x60064c20 = some (.branch true 10 22 0xfffffe40)

instance (fetch : Fetch) : Decidable (thirdCode fetch) := by unfold thirdCode; infer_instance

def thirdRegs (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 10 then regs 23 + 12 else if r = 9 ∨ r = 11 then 0 else
  if r = 1 then 0x60064c0a else if r = 25 then (data (regs 18 + 11)).toUInt32 else regs r

theorem third {fetch : Fetch} {len : UInt32} (code : thirdCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (zero : regs 8 = 0) (limit : regs 22 = len)
    (high : (regs 21 + 11) >>> 16 = 0)
    (readable : allowed (regs 18 + 11) = true)
    (slot64 : wordAllowed allowed (regs 2 + 64) = true)
    :
    RV32Memory.run fetch allowed 19 ⟨⟨0x60064bf4, regs⟩, data⟩ =
      some ⟨⟨if regs 23 + 12 < len then 0x60064a60 else 0x60064c24, thirdRegs regs data⟩,
        RV32Word.store data (regs 2 + 64) (data (regs 18 + 11)).toUInt32⟩ := by
  obtain ⟨head, restore, inc, spill, jump⟩ := code
  obtain ⟨add, copy, off, call, shift, guardPC, addr, nr, ns, nt, load⟩ := head
  simp only [UInt32.reduceAdd] at copy off call shift guardPC addr nr ns nt load
  unfold CopyBlock.Call at call
  dsimp only at call
  change (regs 21 + 11) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [reg_next _ add, reg_next _ copy, reg_next _ off]
  change RV32Memory.run fetch allowed (8 + 8) ⟨⟨0x60064bfe, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 8]
  rw [reg_next _ shift, reg_next _ guardPC]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, zero, high]
  rw [reg_next _ addr, load_next ⟨10, 25, 11⟩ nr ns nt load (by simpa [Load.address, execute,
    State.read, State.write, Op.eval] using readable)]
  rw [reg_next _ restore,
    reg_next _ inc,
    stack_next ⟨true, 25, 64⟩ spill.1 spill.2.1 spill.2.2 (by exact slot64),
    reg_next _ jump]
  simp [RV32Memory.run, stackExec, StackOp.address, readByte, Load.address, execute, Op.eval,
    State.read, State.write, limit]
  constructor
  · by_cases inside : regs 23 + 12 < len <;> simp [inside]
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h8 : r = 8
  · subst r; simp [thirdRegs, zero]
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h25 : r = 25
  · subst r; rfl
  simp [thirdRegs, *]

def fourthCode (fetch : Fetch) : Prop :=
  Prefix fetch 0x60064a60 12 10 ∧
  Stack fetch 0x60064a84 10 60 ∧
  fetchInst fetch 0x60064a86 = some (.compact .add 8 0 9) ∧
  Stack fetch 0x60064a88 24 56 ∧
  fetchInst fetch 0x60064a8a = some (.compact .add 24 0 26) ∧
  fetchInst fetch 0x60064a8c = some (.immediate 10 23 13) ∧
  fetchInst fetch 0x60064a90 = some (.branch true 10 22 0x1a2)

instance (fetch : Fetch) : Decidable (fourthCode fetch) := by unfold fourthCode; infer_instance

private def fourthRegs (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 10 then regs 23 + 13 else if r = 9 ∨ r = 11 then 0 else
  if r = 1 then 0x60064a76 else if r = 24 then regs 26 else regs r

private theorem fourth {fetch : Fetch} {len : UInt32} (code : fourthCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (zero : regs 8 = 0) (limit : regs 22 = len)
    (inside : regs 23 + 13 < len) (high : (regs 21 + 12) >>> 16 = 0)
    (readable : allowed (regs 18 + 12) = true)
    (slot60 : wordAllowed allowed (regs 2 + 60) = true)
    (slot56 : wordAllowed allowed (regs 2 + 56) = true) :
    RV32Memory.run fetch allowed 21 ⟨⟨0x60064a60, regs⟩, data⟩ =
      some ⟨⟨0x60064c32, fourthRegs regs⟩,
        RV32Word.store (RV32Word.store data (regs 2 + 60) (data (regs 18 + 12)).toUInt32) (regs 2 + 56) (regs 24)⟩ := by
  obtain ⟨head, spill, restore, spill24, mv, inc, jump⟩ := code
  obtain ⟨add, copy, off, call, shift, guardPC, addr, nr, ns, nt, load⟩ := head
  simp only [UInt32.reduceAdd] at copy off call shift guardPC addr nr ns nt load
  unfold CopyBlock.Call at call
  dsimp only at call
  change (regs 21 + 12) >>> UInt32.ofNat (16 : Fin 32).val = 0 at high
  rw [reg_next _ add, reg_next _ copy, reg_next _ off]
  change RV32Memory.run fetch allowed (8 + 10) ⟨⟨0x60064a6a, _⟩, data⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 10]
  rw [reg_next _ shift, reg_next _ guardPC]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, zero, high]
  rw [reg_next _ addr, load_next ⟨10, 10, 12⟩ nr ns nt load (by simpa [Load.address, execute,
    State.read, State.write, Op.eval] using readable)]
  rw [stack_next ⟨true, 10, 60⟩ spill.1 spill.2.1 spill.2.2 (by exact slot60),
    reg_next _ restore,
    stack_next ⟨true, 24, 56⟩ spill24.1 spill24.2.1 spill24.2.2 (by exact slot56),
    reg_next _ mv,
    reg_next _ inc,
    reg_next _ jump]
  simp [RV32Memory.run, stackExec, StackOp.address, readByte, Load.address, execute, Op.eval,
    State.read, State.write, limit, inside]
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h8 : r = 8
  · subst r; simp [fourthRegs, zero]
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h24 : r = 24
  · subst r; rfl
  simp [fourthRegs, *]

def Code (fetch : Fetch) : Prop := secondCode fetch ∧ thirdCode fetch ∧ fourthCode fetch

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 68) = true ∧ wordAllowed allowed (sp + 64) = true ∧
  wordAllowed allowed (sp + 60) = true ∧ wordAllowed allowed (sp + 56) = true

def afterSecond (regs : Reg → UInt32) (data : Bytes) :=
  RV32Word.store data (regs 2 + 68) (data (regs 18 + 10)).toUInt32

def afterThird (regs : Reg → UInt32) (data : Bytes) :=
  let m := afterSecond regs data
  RV32Word.store m (regs 2 + 64) (m (regs 18 + 11)).toUInt32

def saved (regs : Reg → UInt32) (data : Bytes) : Bytes :=
  let m := afterThird regs data
  RV32Word.store (RV32Word.store m (regs 2 + 60) (m (regs 18 + 12)).toUInt32)
    (regs 2 + 56) (regs 24)

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 1 then 0x60064a76 else if r = 9 ∨ r = 11 then 0 else
  if r = 10 then regs 23 + 13 else if r = 24 then regs 26 else
  if r = 25 then (afterSecond regs data (regs 18 + 11)).toUInt32 else regs r

theorem run {fetch : Fetch} {len : UInt32} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (regs : Reg → UInt32) (data : Bytes) (allowed : Writable) (zero : regs 8 = 0)
    (limit : regs 22 = len) (in11 : regs 23 + 11 < len) (in12 : regs 23 + 12 < len)
    (in13 : regs 23 + 13 < len) (hi10 : (regs 21 + 10) >>> 16 = 0)
    (hi11 : (regs 21 + 11) >>> 16 = 0) (hi12 : (regs 21 + 12) >>> 16 = 0)
    (read10 : allowed (regs 18 + 10) = true) (read11 : allowed (regs 18 + 11) = true)
    (read12 : allowed (regs 18 + 12) = true) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 59 ⟨⟨0x60064a24, regs⟩, data⟩ =
      some ⟨⟨0x60064c32, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨s68, s64, s60, s56⟩ := access
  have a := second code.1 runtime regs data allowed zero limit in11 hi10 read10 s68
  have b := third code.2.1 runtime (secondRegs regs) (afterSecond regs data) allowed
    zero limit hi11 read11 s64
  rw [ite_eq_left (show secondRegs regs 23 + 12 < len from in12)] at b
  let mid := thirdRegs (secondRegs regs) (afterSecond regs data)
  have c := fourth code.2.2 runtime mid (afterThird regs data) allowed
    zero limit in13 hi12 read12 s60 s56
  have ab := (RV32Memory.run_append a 19).trans b
  have all := (RV32Memory.run_append ab 21).trans c
  have out : fourthRegs mid = registers regs data := by
    funext r
    by_cases link : r = 1
    · subst r; rfl
    by_cases arg : r = 10
    · subst r; rfl
    by_cases cleared : r = 9 ∨ r = 11
    · rcases cleared with rfl | rfl <;> rfl
    simp [fourthRegs, mid, thirdRegs, secondRegs, registers, link, arg, cleared]
  rw [out] at all
  exact all

def prefixFourRegs (regs : Reg → UInt32) (data : Bytes) :=
  thirdRegs (secondRegs regs) (afterSecond regs data)

theorem prefixFour {fetch : Fetch} (secondSite : secondCode fetch) (thirdSite : thirdCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32) (data : Bytes)
    (allowed : Writable) (zero : regs 8 = 0) (limit : regs 22 = 76) (pos : regs 23 = 64)
    (hi10 : (regs 21 + 10) >>> 16 = 0) (hi11 : (regs 21 + 11) >>> 16 = 0)
    (read10 : allowed (regs 18 + 10) = true) (read11 : allowed (regs 18 + 11) = true)
    (slot68 : wordAllowed allowed (regs 2 + 68) = true) (slot64 : wordAllowed allowed (regs 2 + 64) = true) :
    RV32Memory.run fetch allowed 38 ⟨⟨0x60064a24, regs⟩, data⟩ =
      some ⟨⟨0x60064c24, prefixFourRegs regs data⟩, afterThird regs data⟩ := by
  have a := second secondSite runtime regs data allowed zero limit (by rw [pos]; decide) hi10 read10 slot68
  have b := third thirdSite runtime (secondRegs regs) (afterSecond regs data) allowed
    zero limit hi11 read11 slot64
  have stop : ¬ secondRegs regs 23 + 12 < 76 := by change ¬ regs 23 + 12 < 76; rw [pos]; decide
  rw [ite_eq_right stop] at b
  exact (RV32Memory.run_append a 19).trans b

end LeanKey.Machine.LoopInMiddle

#print axioms LeanKey.Machine.LoopInMiddle.run
#print axioms LeanKey.Machine.LoopInMiddle.third
#print axioms LeanKey.Machine.LoopInMiddle.prefixFour
