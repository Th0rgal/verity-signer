import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.RhoStart

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block

def InitCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60062e5a = some (.li 18 1) ∧
  fetchInst fetch 0x60062e5c = some (.li 23 2) ∧
  fetchInst fetch 0x60062e5e = some (.li 25 5) ∧
  fetchInst fetch 0x60062e60 = some (.li 26 2) ∧
  fetchInst fetch 0x60062e62 = some (.jump 0xd2)

instance (fetch : Fetch) : Decidable (InitCode fetch) := by unfold InitCode; infer_instance

def block : List Assignment := [
  ⟨19, .reloadWord 372⟩, ⟨10, .binary false .mulhu 23 19⟩, ⟨10, .shift false 2⟩,
  ⟨11, .addWord 0 0xffffffd8⟩, ⟨22, .binary false .mul 10 11⟩, ⟨12, .addWord 0 40⟩,
  ⟨20, .binary false .mul 10 12⟩, ⟨10, .binary false .mulhu 25 19⟩, ⟨10, .shift false 2⟩,
  ⟨9, .binary false .mul 10 12⟩, ⟨8, .binary false .mul 10 11⟩]

def BodyCode (fetch : Fetch) := check fetch 0x60062f34 block = true

instance (fetch : Fetch) : Decidable (BodyCode fetch) := by unfold BodyCode; infer_instance

def Code (fetch : Fetch) := InitCode fetch ∧ BodyCode fetch

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def initial (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 26 then 2 else if r = 25 then 5 else if r = 23 then 2 else
  if r = 18 then 1 else regs r

def bodyRegs (regs : Reg → UInt32) (word : UInt32) (r : Reg) : UInt32 :=
  let a := Op.mulhu.eval (regs 23) word >>> 2
  let b := Op.mulhu.eval (regs 25) word >>> 2
  if r = 8 then b * 0xffffffd8 else if r = 9 then b * 40 else if r = 10 then b else
  if r = 20 then a * 40 else if r = 12 then 40 else if r = 22 then a * 0xffffffd8 else
  if r = 11 then 0xffffffd8 else if r = 19 then word else regs r

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  bodyRegs regs (RV32Word.load data (regs 2 + 372))

theorem init {fetch : Fetch} (code : InitCode fetch) (allowed : RV32Memory.Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x60062e5a, regs⟩, data⟩ =
      some ⟨⟨0x60062f34, initial regs⟩, data⟩ := by
  obtain ⟨x18, x23, x25, x26, jump⟩ := code
  rw [RV32Memory.reg_next _ x18, RV32Memory.reg_next _ x23, RV32Memory.reg_next _ x25,
    RV32Memory.reg_next _ x26, RV32Memory.reg_next _ jump]
  simp [RV32Memory.run, execute, State.write]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  simp [initial, zero]

private theorem folded (regs : Reg → UInt32) (word : UInt32 → UInt32) :
    block.foldl (update word) regs = bodyRegs regs (word 372) := by
  funext r
  unfold bodyRegs
  simp only [block, List.foldl_cons, List.foldl_nil]
  by_cases z : r = 0
  · subst r; simp [update]
  by_cases h8 : r = 8
  · subst r; simp [update, RV32Block.value, Op.eval]
  by_cases h9 : r = 9
  · subst r; simp [update, RV32Block.value, Op.eval]
  by_cases h10 : r = 10
  · subst r; simp [update, RV32Block.value, Op.eval]
  by_cases h20 : r = 20
  · subst r; simp [update, RV32Block.value, Op.eval]
  by_cases h12 : r = 12
  · subst r; simp [update, RV32Block.value]
  by_cases h22 : r = 22
  · subst r; simp [update, RV32Block.value, Op.eval]
  by_cases h11 : r = 11
  · subst r; simp [update, RV32Block.value]
  by_cases h19 : r = 19
  · subst r; simp [update, RV32Block.value]
  simp [update, *]

theorem body {fetch : Fetch} (code : BodyCode fetch) (allowed : RV32Memory.Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : RV32Memory.wordAllowed allowed (regs 2 + 372) = true) :
    RV32Memory.run fetch allowed 11 ⟨⟨0x60062f34, regs⟩, data⟩ =
      some ⟨⟨0x60062f5c, registers regs data⟩, data⟩ := by
  have permits : Permits allowed (regs 2) block := by simpa [block, Permits] using access
  have ran := validate (regs := regs) (block := block) (pc := 0x60062f34) code permits data
  rw [show finish 0x60062f34 block = 0x60062f5c by decide +kernel] at ran
  dsimp only at ran
  rw [folded] at ran
  exact ran

theorem run {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : RV32Memory.wordAllowed allowed (regs 2 + 372) = true) :
    RV32Memory.run fetch allowed 16 ⟨⟨0x60062e5a, regs⟩, data⟩ =
      some ⟨⟨0x60062f5c, registers (initial regs) data⟩, data⟩ := by
  exact (RV32Memory.run_append (init code.1 allowed regs data) 11).trans
    (body code.2 allowed (initial regs) data access)

end LeanKey.Machine.RhoStart

#print axioms LeanKey.Machine.RhoStart.init
#print axioms LeanKey.Machine.RhoStart.body
#print axioms LeanKey.Machine.RhoStart.run
