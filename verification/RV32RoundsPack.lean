import verification.RV32Wipe

set_option autoImplicit false

namespace LeanKey.Machine.RoundsPack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60062618 = some (.cshift true 19 8) ∧
  fetchInst fetch 0x6006261a = some (.alu .or 10 19 18) ∧
  fetchInst fetch 0x6006261e = some (.cshift true 20 16) ∧
  fetchInst fetch 0x60062620 = some (.cshift true 22 24) ∧
  fetchInst fetch 0x60062622 = some (.alu .or 11 20 22) ∧
  fetchInst fetch 0x60062626 = some (.compact .or 10 10 11) ∧
  fetchInst fetch 0x60062628 = none ∧ storeAt fetch 0x60062628 = none ∧
  stackAt fetch 0x60062628 = none ∧ loadAt fetch 0x60062628 = none ∧
  wordAt fetch 0x60062628 = some ⟨true, 2, 10, 368⟩ ∧
  fetchInst fetch 0x6006262c = none ∧ storeAt fetch 0x6006262c = none ∧
  stackAt fetch 0x6006262c = none ∧ loadAt fetch 0x6006262c = some ⟨24, 10, 7⟩ ∧
  fetchInst fetch 0x60062630 = some (.cshift true 8 8) ∧
  fetchInst fetch 0x60062632 = some (.alu .or 11 21 8) ∧
  fetchInst fetch 0x60062636 = some (.cshift true 9 16) ∧
  fetchInst fetch 0x60062638 = some (.cshift true 10 24) ∧
  fetchInst fetch 0x6006263a = some (.compact .or 10 10 9) ∧
  fetchInst fetch 0x6006263c = some (.compact .or 10 10 11) ∧
  fetchInst fetch 0x6006263e = none ∧ storeAt fetch 0x6006263e = none ∧
  stackAt fetch 0x6006263e = none ∧ loadAt fetch 0x6006263e = none ∧
  wordAt fetch 0x6006263e = some ⟨true, 2, 10, 364⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 368) = true ∧ allowed (Wipe.base + 7) = true ∧
  wordAllowed allowed (sp + 364) = true

def low (regs : Reg → UInt32) :=
  ((regs 19 <<< 8) ||| regs 18) ||| ((regs 20 <<< 16) ||| (regs 22 <<< 24))

def savedLow (regs : Reg → UInt32) (data : Bytes) :=
  RV32Word.store data (regs 2 + 368) (low regs)

def high (regs : Reg → UInt32) (data : Bytes) :=
  let last := (savedLow regs data (Wipe.base + 7)).toUInt32
  ((last <<< 24) ||| (regs 9 <<< 16)) ||| (regs 21 ||| (regs 8 <<< 8))

def saved (regs : Reg → UInt32) (data : Bytes) :=
  RV32Word.store (savedLow regs data) (regs 2 + 364) (high regs data)

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 10 then high regs data else if r = 9 then regs 9 <<< 16 else
  if r = 11 then regs 21 ||| (regs 8 <<< 8) else if r = 8 then regs 8 <<< 8 else
  if r = 22 then regs 22 <<< 24 else if r = 20 then regs 20 <<< 16 else
  if r = 19 then regs 19 <<< 8 else regs r

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : Bytes) (base : regs 24 = Wipe.base) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x60062618, regs⟩, data⟩ =
      some ⟨⟨0x60062642, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨s1, or1, s2, s3, or2, or3, nr, ns, nt, nl, sw,
    lr, ls, lt, lb, s5, or5, s6, s7, or6, or7, nr', ns', nt', nl', sw'⟩ := code
  rw [reg_next _ s1, reg_next _ or1, reg_next _ s2, reg_next _ s3, reg_next _ or2, reg_next _ or3]
  rw [word_next _ nr ns nt nl sw (by exact access.1),
    load_next _ lr ls lt lb (by change allowed (regs 24 + 7) = true; rw [base]; exact access.2.1)]
  rw [reg_next _ s5, reg_next _ or5, reg_next _ s6, reg_next _ s7, reg_next _ or6, reg_next _ or7,
    word_next _ nr' ns' nt' nl' sw' (by exact access.2.2)]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, readByte, Load.address,
    wordExec, WordOp.address, base, saved, savedLow, high, low]
  refine ⟨?_, rfl⟩
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  by_cases dst : r = 10
  · subst r; rfl
  by_cases arg : r = 11
  · subst r; rfl
  simp [registers, zero, dst, arg] <;> rfl

end LeanKey.Machine.RoundsPack

#print axioms LeanKey.Machine.RoundsPack.run
