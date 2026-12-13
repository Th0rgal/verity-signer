import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.IotaSwitch

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Reload (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
  loadAt fetch pc = none ∧ wordAt fetch pc = some ⟨false, 2, dst, off⟩

instance (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) :
    Decidable (Reload fetch pc dst off) := by unfold Reload; infer_instance

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60063f7c = some (.slli 10 19 2) ∧
  fetchInst fetch 0x60063f80 = none ∧ storeAt fetch 0x60063f80 = none ∧
  stackAt fetch 0x60063f80 = some ⟨false, 11, 12⟩ ∧
  fetchInst fetch 0x60063f82 = some (.compact .add 10 10 11) ∧
  fetchInst fetch 0x60063f84 = none ∧ storeAt fetch 0x60063f84 = none ∧
  stackAt fetch 0x60063f84 = none ∧ loadAt fetch 0x60063f84 = none ∧
  wordAt fetch 0x60063f84 = none ∧ compactAt fetch 0x60063f84 = some ⟨10, 12, 0⟩ ∧
  fetchInst fetch 0x60063f86 = some (.li 10 0) ∧ fetchInst fetch 0x60063f88 = some (.li 11 1) ∧
  Reload fetch 0x60063f8a 20 348 ∧ Reload fetch 0x60063f8e 21 344 ∧
  Reload fetch 0x60063f92 22 340 ∧ Reload fetch 0x60063f96 9 336 ∧
  Reload fetch 0x60063f9a 23 332 ∧ fetchInst fetch 0x60063f9e = some (.jr 12)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def address (round : UInt32) := (round <<< 2) + 0x600743ac

def Access (allowed : Writable) (top : UInt32) : Prop :=
  wordAllowed allowed (top + 12) = true ∧ wordAllowed allowed (top + 348) = true ∧
  wordAllowed allowed (top + 344) = true ∧ wordAllowed allowed (top + 340) = true ∧
  wordAllowed allowed (top + 336) = true ∧ wordAllowed allowed (top + 332) = true

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (target : UInt32) (r : Reg) :=
  let word := fun off => RV32Word.load data (regs 2 + off)
  if r = 23 then word 332 else if r = 9 then word 336 else if r = 22 then word 340 else
  if r = 21 then word 344 else if r = 20 then word 348 else if r = 11 then 1 else
  if r = 10 then 0 else if r = 12 then target else regs r

private def temps (regs : Reg → UInt32) (r : Reg) :=
  if r = 10 then address (regs 19) else if r = 11 then 0x600743ac else regs r

private theorem lookup {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : Access allowed (regs 2))
    (base : RV32Word.load data (regs 2 + 12) = 0x600743ac) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x60063f7c, regs⟩, data⟩ =
      some ⟨⟨0x60063f84, temps regs⟩, data⟩ := by
  obtain ⟨shift, nr, ns, load, add, _⟩ := code
  rw [reg_next _ shift, stack_next _ nr ns load (by exact access.1), reg_next _ add]
  simp [RV32Memory.run, execute, stackExec, StackOp.address, State.read, State.write, base, Op.eval]
  funext r
  by_cases zero : r = 0 <;> by_cases ten : r = 10 <;> by_cases eleven : r = 11 <;>
    simp_all [temps, address]

set_option maxHeartbeats 1000000 in
theorem run {fetch rom : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (target : UInt32)
    (access : Access allowed (regs 2)) (base : RV32Word.load data (regs 2 + 12) = 0x600743ac)
    (read : readOnlyWord rom allowed (address (regs 19)) = some target)
    (aligned : target &&& 0xfffffffe = target) :
    mappedRun fetch rom allowed 12 ⟨⟨0x60063f7c, regs⟩, data⟩ =
      some ⟨⟨target, registers regs data target⟩, data⟩ := by
  have ran := lift_mapped (lookup code allowed regs data access base) rom
  obtain ⟨_, _, _, _, _, nr, ns, nt, nl, nw, compact, zero, one,
    ⟨a,b,c,d,e⟩, ⟨f,g,h,i,j⟩, ⟨k,l,m,n,o⟩, ⟨p,q,r,s,t⟩, ⟨u,v,w,x,y⟩, jr⟩ := code
  obtain ⟨_, a348, a344, a340, a336, a332⟩ := access
  rw [show 12 = 3 + 9 by decide, mapped_append ran,
    compact_next _ target (by simp [RV32Memory.step, RV32Leaf.step, nr, ns, nt, nl, nw])
      compact (by simpa [Load.address, State.read, temps] using read)]
  apply lift_mapped
  rw [reg_next _ zero, reg_next _ one, word_next _ a b c d e (by exact a348),
    word_next _ f g h i j (by exact a344), word_next _ k l m n o (by exact a340),
    word_next _ p q r s t (by exact a336), word_next _ u v w x y (by exact a332), reg_next _ jr]
  simp [RV32Memory.run, execute, wordExec, WordOp.address, State.read, State.write, aligned, temps]
  funext reg
  by_cases z : reg = 0
  · subst reg; rfl
  simp only [registers, z, not_false_eq_true, true_and]
  repeat' first | rfl | (split <;> first | (subst reg; rfl) | skip)

end LeanKey.Machine.IotaSwitch

#print axioms LeanKey.Machine.IotaSwitch.run
