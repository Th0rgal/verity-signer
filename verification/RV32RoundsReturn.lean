import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.RoundsReturn

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def reloads : List Assignment := [
  ⟨10, .binary true .add 0 24⟩,
  ⟨1, .reloadWord 428⟩, ⟨8, .reloadWord 424⟩, ⟨9, .reloadWord 420⟩, ⟨18, .reloadWord 416⟩,
  ⟨19, .reloadWord 412⟩, ⟨20, .reloadWord 408⟩, ⟨21, .reloadWord 404⟩, ⟨22, .reloadWord 400⟩,
  ⟨23, .reloadWord 396⟩, ⟨24, .reloadWord 392⟩, ⟨25, .reloadWord 388⟩, ⟨26, .reloadWord 384⟩,
  ⟨27, .reloadWord 380⟩]

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006258a = some (.jal 0 0x1b28) ∧
  check fetch 0x600640b2 reloads = true ∧
  fetchInst fetch 0x600640e8 = some (.addi 2 432) ∧
  fetchInst fetch 0x600640ea = some (.jr 1)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (sp : UInt32) := Permits allowed sp reloads

def restored (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let slot := fun off => RV32Word.load data (regs 2 + off)
  if reg = 10 then regs 24
  else if reg = 1 then slot 428
  else if reg = 8 then slot 424
  else if reg = 9 then slot 420
  else if reg = 18 then slot 416
  else if reg = 19 then slot 412
  else if reg = 20 then slot 408
  else if reg = 21 then slot 404
  else if reg = 22 then slot 400
  else if reg = 23 then slot 396
  else if reg = 24 then slot 392
  else if reg = 25 then slot 388
  else if reg = 26 then slot 384
  else if reg = 27 then slot 380
  else regs reg

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  if reg = 2 then regs 2 + 432 else restored regs data reg

theorem raw_link (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    registers regs data 1 = RV32Word.load data (regs 2 + 428) := rfl

theorem stack_result (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    registers regs data 2 = regs 2 + 432 ∧ registers regs data 10 = regs 24 := ⟨rfl, rfl⟩

private theorem restore_eq (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    reloads.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs =
      restored regs data := by
  funext reg
  by_cases r10 : reg = 10
  · subst reg
    change 0 + regs 24 = regs 24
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
    RV32Memory.run fetch allowed 17 ⟨⟨0x6006258a, regs⟩, data⟩ =
      some ⟨⟨RV32Word.load data (regs 2 + 428) &&& 0xfffffffe, registers regs data⟩, data⟩ := by
  obtain ⟨jump, block, pop, ret⟩ := code
  have ran := validate (regs := regs) block access data
  dsimp only at ran
  rw [restore_eq] at ran
  change RV32Memory.run fetch allowed 14 ⟨⟨0x600640b2, regs⟩, data⟩ =
    some ⟨⟨0x600640e8, restored regs data⟩, data⟩ at ran
  rw [reg_next _ jump]
  simp only [execute, State.write, not_and_self, ite_false, UInt32.reduceAdd]
  rw [show 16 = 14 + 2 by decide, run_append ran 2, reg_next _ pop, reg_next _ ret]
  simp [RV32Memory.run, execute, State.read, State.write, restored]
  funext reg
  by_cases sp : reg = 2
  · subst reg; rfl
  · simp [registers, restored, sp]

end LeanKey.Machine.RoundsReturn

#print axioms LeanKey.Machine.RoundsReturn.Code
#print axioms LeanKey.Machine.RoundsReturn.stack_result
#print axioms LeanKey.Machine.RoundsReturn.run
#print axioms LeanKey.Machine.RoundsReturn.raw_link
