import verification.RV32IotaSwitch

set_option autoImplicit false

namespace LeanKey.Machine.IotaDefault

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006407c = none ∧ storeAt fetch 0x6006407c = none ∧
  stackAt fetch 0x6006407c = some ⟨false, 11, 8⟩ ∧
  fetchInst fetch 0x6006407e = some (.li 10 22) ∧ IotaSwitch.Reload fetch 0x60064080 9 336 ∧
  fetchInst fetch 0x60064084 = some (.equality false true 19 10 6) ∧
  fetchInst fetch 0x60064088 = none ∧ storeAt fetch 0x60064088 = none ∧
  stackAt fetch 0x60064088 = some ⟨false, 11, 0⟩ ∧
  fetchInst fetch 0x6006408a = some (.immediate 10 19 0xffffffea) ∧
  fetchInst fetch 0x6006408e = some (.alu .sltu 10 0 10) ∧
  fetchInst fetch 0x60064092 = some (.cshift true 10 31) ∧
  IotaSwitch.Reload fetch 0x60064094 20 348 ∧ IotaSwitch.Reload fetch 0x60064098 21 344 ∧
  IotaSwitch.Reload fetch 0x6006409c 22 340 ∧ IotaSwitch.Reload fetch 0x600640a0 23 332 ∧
  fetchInst fetch 0x600640a4 = some (.jal 0 0xffffe448)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (top round : UInt32) : Prop :=
  wordAllowed allowed (top + 8) = true ∧ (round = 23 → wordAllowed allowed top = true) ∧
  wordAllowed allowed (top + 336) = true ∧ wordAllowed allowed (top + 348) = true ∧
  wordAllowed allowed (top + 344) = true ∧ wordAllowed allowed (top + 340) = true ∧
  wordAllowed allowed (top + 332) = true

def steps (round : UInt32) : Nat := if round = 22 then 12 else 13

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (r : Reg) : UInt32 :=
  let word := fun off => RV32Word.load data (regs 2 + off)
  if r = 23 then word 332 else if r = 22 then word 340 else if r = 21 then word 344 else
  if r = 20 then word 348 else if r = 10 then (if regs 19 = 22 then 0 else 0x80000000) else
  if r = 11 then (if regs 19 = 22 then word 8 else RV32Word.load data (regs 2)) else
  if r = 9 then word 336 else regs r

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (last : regs 19 = 22 ∨ regs 19 = 23)
    (access : Access allowed (regs 2) (regs 19)) :
    RV32Memory.run fetch allowed (steps (regs 19)) ⟨⟨0x6006407c, regs⟩, data⟩ =
      some ⟨⟨0x600624ec, registers regs data⟩, data⟩ := by
  obtain ⟨nr, ns, load8, li, ⟨a,b,c,d,e⟩, branch, br, bs, load0, sub, test, shift,
    ⟨f,g,h,i,j⟩, ⟨k,l,m,n,o⟩, ⟨p,q,r,s,t⟩, ⟨u,v,w,x,y⟩, jump⟩ := code
  obtain ⟨a8, a0, a336, a348, a344, a340, a332⟩ := access
  rcases last with last | last <;> rw [last] <;> dsimp [steps]
  all_goals
    rw [stack_next _ nr ns load8 (by exact a8), reg_next _ li, word_next _ a b c d e (by exact a336),
      reg_next _ branch]
    simp [execute, stackExec, StackOp.address, wordExec, WordOp.address, State.read, State.write, last]
  all_goals try
    rw [stack_next _ br bs load0 (by simpa [StackOp.address, State.read] using a0 last)]
    simp [stackExec, StackOp.address, State.read, State.write]
  all_goals
    rw [reg_next _ sub, reg_next _ test, reg_next _ shift, word_next _ f g h i j (by exact a348),
      word_next _ k l m n o (by exact a344), word_next _ p q r s t (by exact a340),
      word_next _ u v w x y (by exact a332), reg_next _ jump]
    simp [RV32Memory.run, execute, Op.eval, wordExec, WordOp.address,
      State.read, State.write, last]
    funext reg
    by_cases z : reg = 0
    · subst reg; rfl
    simp [registers, z, last]
    repeat' first | rfl | (split <;> first | (subst reg; rfl) | skip)

theorem outputs (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (at8 : RV32Word.load data (regs 2 + 8) = 0x80000001)
    (at0 : RV32Word.load data (regs 2) = 0x80008008) :
    let final := registers regs data
    final 10 = (if regs 19 = 22 then 0 else 0x80000000) ∧
    final 11 = (if regs 19 = 22 then 0x80000001 else 0x80008008) ∧
    final 2 = regs 2 ∧ final 19 = regs 19 ∧ final 24 = regs 24 := by
  simp [registers, at8, at0]

end LeanKey.Machine.IotaDefault

#print axioms LeanKey.Machine.IotaDefault.run
#print axioms LeanKey.Machine.IotaDefault.outputs
