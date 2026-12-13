import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.SpongeReturn

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def reloads : List Assignment := [
  ⟨10, .binary true .add 0 20⟩,
  ⟨1, .reload 76⟩, ⟨8, .reload 72⟩, ⟨9, .reload 68⟩, ⟨18, .reload 64⟩,
  ⟨19, .reload 60⟩, ⟨20, .reload 56⟩, ⟨21, .reload 52⟩, ⟨22, .reload 48⟩,
  ⟨23, .reload 44⟩, ⟨24, .reload 40⟩, ⟨25, .reload 36⟩, ⟨26, .reload 32⟩,
  ⟨27, .reload 28⟩]

def Code (fetch : Fetch) : Prop :=
  check fetch 0x60065954 reloads = true ∧
  fetchInst fetch 0x60065970 = some (.addi 2 80) ∧
  fetchInst fetch 0x60065972 = some (.jr 1)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (sp : UInt32) := Permits allowed sp reloads

def restored (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let slot := fun off => RV32Word.load data (regs 2 + off)
  if reg = 10 then regs 20
  else if reg = 1 then slot 76
  else if reg = 8 then slot 72
  else if reg = 9 then slot 68
  else if reg = 18 then slot 64
  else if reg = 19 then slot 60
  else if reg = 20 then slot 56
  else if reg = 21 then slot 52
  else if reg = 22 then slot 48
  else if reg = 23 then slot 44
  else if reg = 24 then slot 40
  else if reg = 25 then slot 36
  else if reg = 26 then slot 32
  else if reg = 27 then slot 28
  else regs reg

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  if reg = 2 then regs 2 + 80 else restored regs data reg

theorem raw_link (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    registers regs data 1 = RV32Word.load data (regs 2 + 76) := rfl

theorem stack_result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    registers regs data 2 = regs 2 + 80 ∧ registers regs data 10 = regs 20 := ⟨rfl, rfl⟩

private theorem restore_eq (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    reloads.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs =
      restored regs data := by
  funext reg
  by_cases r10 : reg = 10
  · subst reg
    change 0 + regs 20 = regs 20
    exact UInt32.zero_add _
  by_cases r1 : reg = 1
  · subst reg; rfl
  by_cases r8 : reg = 8
  · subst reg; rfl
  by_cases r9 : reg = 9
  · subst reg; rfl
  by_cases r18 : reg = 18
  · subst reg; rfl
  by_cases r19 : reg = 19
  · subst reg; rfl
  by_cases r20 : reg = 20
  · subst reg; rfl
  by_cases r21 : reg = 21
  · subst reg; rfl
  by_cases r22 : reg = 22
  · subst reg; rfl
  by_cases r23 : reg = 23
  · subst reg; rfl
  by_cases r24 : reg = 24
  · subst reg; rfl
  by_cases r25 : reg = 25
  · subst reg; rfl
  by_cases r26 : reg = 26
  · subst reg; rfl
  by_cases r27 : reg = 27
  · subst reg; rfl
  simp [reloads, List.foldl, update, restored, *]

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 16 ⟨⟨0x60065954, regs⟩, data⟩ =
      some ⟨⟨RV32Word.load data (regs 2 + 76) &&& 0xfffffffe, registers regs data⟩, data⟩ := by
  obtain ⟨block, pop, ret⟩ := code
  have ran := validate (regs := regs) block access data
  dsimp only at ran
  rw [restore_eq] at ran
  change RV32Memory.run fetch allowed 14 ⟨⟨0x60065954, regs⟩, data⟩ =
    some ⟨⟨0x60065970, restored regs data⟩, data⟩ at ran
  rw [show 16 = 14 + 2 by decide, run_append ran 2, reg_next _ pop, reg_next _ ret]
  simp [RV32Memory.run, execute, State.read, State.write, restored]
  funext reg
  by_cases sp : reg = 2
  · subst reg; rfl
  · simp [registers, restored, sp]

/-- The word equalities supplied by `SpongeFrame.Intact caller data` at the frame base. -/
def Intact (top : UInt32) (caller : Reg → UInt32) (data : RV32Memory.Bytes) : Prop :=
  let word := fun off => RV32Word.load data (top + off)
  word 76 = caller 1 ∧ word 72 = caller 8 ∧ word 68 = caller 9 ∧
  word 64 = caller 18 ∧ word 60 = caller 19 ∧ word 56 = caller 20 ∧
  word 52 = caller 21 ∧ word 48 = caller 22 ∧ word 44 = caller 23 ∧
  word 40 = caller 24 ∧ word 36 = caller 25 ∧ word 32 = caller 26 ∧
  word 28 = caller 27

def Restored (final caller : Reg → UInt32) : Prop :=
  final 1 = caller 1 ∧ final 8 = caller 8 ∧ final 9 = caller 9 ∧
  final 18 = caller 18 ∧ final 19 = caller 19 ∧ final 20 = caller 20 ∧
  final 21 = caller 21 ∧ final 22 = caller 22 ∧ final 23 = caller 23 ∧
  final 24 = caller 24 ∧ final 25 = caller 25 ∧ final 26 = caller 26 ∧
  final 27 = caller 27

theorem restore {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live caller : Reg → UInt32) (data : RV32Memory.Bytes) (access : Access allowed (live 2))
    (top : live 2 = caller 2 + 0xffffffb0) (intact : Intact (live 2) caller data) :
    ∃ final, RV32Memory.run fetch allowed 16 ⟨⟨0x60065954, live⟩, data⟩ =
        some ⟨⟨caller 1 &&& 0xfffffffe, final⟩, data⟩ ∧
      final 10 = live 20 ∧ final 2 = caller 2 ∧ Restored final caller := by
  have ran := run code allowed live data access
  rw [show RV32Word.load data (live 2 + 76) = caller 1 from intact.1] at ran
  refine ⟨_, ran, rfl, ?_, ?_⟩
  · change live 2 + 80 = caller 2
    rw [top, UInt32.add_assoc, show (0xffffffb0 : UInt32) + 80 = 0 from rfl, UInt32.add_zero]
  · exact intact

end LeanKey.Machine.SpongeReturn

#print axioms LeanKey.Machine.SpongeReturn.Code
#print axioms LeanKey.Machine.SpongeReturn.stack_result
#print axioms LeanKey.Machine.SpongeReturn.run
#print axioms LeanKey.Machine.SpongeReturn.raw_link
#print axioms LeanKey.Machine.SpongeReturn.restore
