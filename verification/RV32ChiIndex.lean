import verification.RV32XorFrame

set_option autoImplicit false

namespace LeanKey.Machine.ChiIndex

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def StackWord (fetch : Fetch) (pc : UInt32) (saving : Bool) (reg : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
  loadAt fetch pc = none ∧ wordAt fetch pc = some ⟨saving, 2, reg, off⟩

instance (fetch : Fetch) (pc : UInt32) (saving : Bool) (reg : Reg) (off : UInt32) :
    Decidable (StackWord fetch pc saving reg off) := by unfold StackWord; infer_instance

def Code (fetch : Fetch) : Prop :=
  StackWord fetch 0x60063bfc true 13 364 ∧
  StackWord fetch 0x60063c00 true 12 368 ∧
  StackWord fetch 0x60063c04 false 14 372 ∧
  fetchInst fetch 0x60063c08 = some (.alu .mulhu 10 9 14) ∧
  fetchInst fetch 0x60063c0c = some (.srli 11 10 2) ∧
  fetchInst fetch 0x60063c10 = some (.candi 10 0xfffffffc) ∧
  fetchInst fetch 0x60063c12 = some (.compact .add 10 10 11) ∧
  fetchInst fetch 0x60063c14 = some (.alu .mulhu 11 12 14) ∧
  fetchInst fetch 0x60063c18 = some (.srli 12 11 2) ∧
  fetchInst fetch 0x60063c1c = some (.candi 11 0xfffffffc) ∧
  fetchInst fetch 0x60063c1e = some (.compact .add 11 11 12) ∧
  fetchInst fetch 0x60063c20 = some (.alu .sub 11 10 11) ∧
  StackWord fetch 0x60063c24 true 11 352 ∧
  fetchInst fetch 0x60063c28 = some (.alu .mulhu 11 13 14) ∧
  fetchInst fetch 0x60063c2c = some (.srli 12 11 2) ∧
  fetchInst fetch 0x60063c30 = some (.candi 11 0xfffffffc) ∧
  fetchInst fetch 0x60063c32 = some (.compact .add 11 11 12) ∧
  fetchInst fetch 0x60063c34 = some (.alu .sub 25 10 11)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def multiple (value magic : UInt32) : UInt32 :=
  let high := Op.mulhu.eval value magic
  (high &&& (0xfffffffc : UInt32)) + (high >>> 2)

def registers (regs : Reg → UInt32) (magic : UInt32) (r : Reg) :=
  if r = 25 then multiple (regs 9) magic - multiple (regs 13) magic else
  if r = 12 then Op.mulhu.eval (regs 13) magic >>> 2 else
  if r = 11 then multiple (regs 13) magic else
  if r = 10 then multiple (regs 9) magic else
  if r = 14 then magic else regs r

def saved (regs : Reg → UInt32) (data : RV32Memory.Bytes) (magic : UInt32) :=
  let top := regs 2
  let first := RV32Word.store data (top + 364) (regs 13)
  let second := RV32Word.store first (top + 368) (regs 12)
  RV32Word.store second (top + 352) (multiple (regs 9) magic - multiple (regs 12) magic)

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (w364 : wordAllowed allowed (regs 2 + 364) = true)
    (w368 : wordAllowed allowed (regs 2 + 368) = true)
    (r372 : wordAllowed allowed (regs 2 + 372) = true)
    (w352 : wordAllowed allowed (regs 2 + 352) = true) :
    let magic := RV32Word.load data (regs 2 + 372)
    RV32Memory.run fetch allowed 18 ⟨⟨0x60063bfc, regs⟩, data⟩ =
      some ⟨⟨0x60063c38, registers regs magic⟩, saved regs data magic⟩ := by
  obtain ⟨⟨a,b,c,d,e⟩, ⟨f,g,h,i,j⟩, ⟨k,l,m,n,o⟩, mul0, shift0, mask0, add0,
    mul2, shift2, mask2, add2, sub2, ⟨p,q,r,s,t⟩, mul1, shift1, mask1, add1, sub1⟩ := code
  dsimp only
  rw [word_next _ a b c d e (by exact w364), word_next _ f g h i j (by exact w368),
    word_next _ k l m n o (by exact r372)]
  simp only [wordExec, WordOp.address, State.read, State.write, ↓reduceIte,
    XorFrame.load_other _ _ 368 372 _ (by decide), XorFrame.load_other _ _ 364 372 _ (by decide)]
  rw [reg_next _ mul0, reg_next _ shift0, reg_next _ mask0, reg_next _ add0,
    reg_next _ mul2, reg_next _ shift2, reg_next _ mask2, reg_next _ add2, reg_next _ sub2,
    word_next _ p q r s t (by exact w352), reg_next _ mul1, reg_next _ shift1,
    reg_next _ mask1, reg_next _ add1, reg_next _ sub1]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, wordExec, WordOp.address,
    saved, multiple]
  funext reg
  by_cases zero : reg = 0
  · subst reg; rfl
  by_cases a : reg = 25 <;> by_cases b : reg = 12 <;> by_cases c : reg = 11 <;>
    by_cases d : reg = 10 <;> by_cases e : reg = 14 <;>
    simp_all [registers, multiple, Op.eval]

theorem addresses (regs : Reg → UInt32) (data : RV32Memory.Bytes) (i : Fin 24)
    (x9 : regs 9 = (i.val + 1).toUInt32) (x12 : regs 12 = regs 9 + 2)
    (x13 : regs 13 = regs 9 + 1) (x23 : regs 23 = regs 9 + 27) (x24 : regs 24 = Wipe.base)
    (multiplier : RV32Word.load data (regs 2 + 372) = 0xcccccccd) :
    let lane := (i.val + 1).toUInt32
    let magic := RV32Word.load data (regs 2 + 372)
    let final := registers regs magic
    let delta := RV32Word.load (saved regs data magic) (final 2 + 352)
    (((final 23 + final 25) <<< 3) + final 24) - 8 =
        Wipe.base + 8 * (25 + 5 * (lane / 5) + (lane + 1) % 5) ∧
      final 24 + ((delta + final 23) <<< 3) =
        Wipe.base + 8 * (25 + 5 * (lane / 5) + (lane + 2) % 5) := by
  have arithmetic : ∀ k : Fin 24,
      let lane := (k.val + 1).toUInt32
      let row := multiple lane 0xcccccccd
      let first := row - multiple (lane + 1) 0xcccccccd
      let second := row - multiple (lane + 2) 0xcccccccd
      ((((lane + 27 + first) <<< 3) + Wipe.base) - 8 =
        Wipe.base + 8 * (25 + 5 * (lane / 5) + (lane + 1) % 5)) ∧
      Wipe.base + ((second + (lane + 27)) <<< 3) =
        Wipe.base + 8 * (25 + 5 * (lane / 5) + (lane + 2) % 5) := by decide +kernel
  dsimp only
  rw [multiplier]
  change (((regs 23 + (multiple (regs 9) _ - multiple (regs 13) _)) <<< 3) + regs 24) - 8 = _ ∧
    regs 24 + ((RV32Word.load (saved regs data 0xcccccccd) (regs 2 + 352) + regs 23) <<< 3) = _
  rw [saved, RV32Word.load_store, x12, x13, x23, x24, x9]
  exact arithmetic i

end LeanKey.Machine.ChiIndex

#print axioms LeanKey.Machine.ChiIndex.run
#print axioms LeanKey.Machine.ChiIndex.addresses
