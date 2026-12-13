import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.LoopReturn

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def reloads : List Assignment := [
  ⟨8, .reload 44⟩, ⟨10, .binary true .add 0 8⟩,
  ⟨1, .reload 172⟩, ⟨8, .reload 168⟩, ⟨9, .reload 164⟩, ⟨18, .reload 160⟩,
  ⟨19, .reload 156⟩, ⟨20, .reload 152⟩, ⟨21, .reload 148⟩, ⟨22, .reload 144⟩,
  ⟨23, .reload 140⟩, ⟨24, .reload 136⟩, ⟨25, .reload 132⟩, ⟨26, .reload 128⟩,
  ⟨27, .reload 124⟩]

def Code (fetch : Fetch) : Prop :=
  check fetch 0x60064db2 reloads = true ∧
  fetchInst fetch 0x60064dd0 = some (.addi 2 176) ∧
  fetchInst fetch 0x60064dd2 = some (.jr 1)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (sp : UInt32) := Permits allowed sp reloads

def restored (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let slot := fun off => RV32Word.load data (regs 2 + off)
  if reg = 10 then slot 44
  else if reg = 1 then slot 172
  else if reg = 8 then slot 168
  else if reg = 9 then slot 164
  else if reg = 18 then slot 160
  else if reg = 19 then slot 156
  else if reg = 20 then slot 152
  else if reg = 21 then slot 148
  else if reg = 22 then slot 144
  else if reg = 23 then slot 140
  else if reg = 24 then slot 136
  else if reg = 25 then slot 132
  else if reg = 26 then slot 128
  else if reg = 27 then slot 124
  else regs reg

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  if reg = 2 then regs 2 + 176 else restored regs data reg

theorem raw_link (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    registers regs data 1 = RV32Word.load data (regs 2 + 172) := rfl

private theorem restore_eq (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    reloads.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs =
      restored regs data := by
  funext reg
  by_cases r10 : reg = 10
  · subst reg
    change 0 + RV32Word.load data (regs 2 + 44) = RV32Word.load data (regs 2 + 44)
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
    RV32Memory.run fetch allowed 17 ⟨⟨0x60064db2, regs⟩, data⟩ =
      some ⟨⟨RV32Word.load data (regs 2 + 172) &&& 0xfffffffe, registers regs data⟩, data⟩ := by
  obtain ⟨block, pop, ret⟩ := code
  have ran := validate (regs := regs) block access data
  dsimp only at ran
  rw [restore_eq] at ran
  change RV32Memory.run fetch allowed 15 ⟨⟨0x60064db2, regs⟩, data⟩ =
    some ⟨⟨0x60064dd0, restored regs data⟩, data⟩ at ran
  rw [show 17 = 15 + 2 by decide, run_append ran 2, reg_next _ pop, reg_next _ ret]
  simp [RV32Memory.run, execute, State.read, State.write, restored]
  funext reg
  by_cases sp : reg = 2
  · subst reg; rfl
  · simp [registers, restored, sp]

end LeanKey.Machine.LoopReturn

#print axioms LeanKey.Machine.LoopReturn.run
#print axioms LeanKey.Machine.LoopReturn.raw_link
