import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LoopZero

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600649e8 = some (.branch false 10 22 0x1c8) ∧
  fetchInst fetch 0x60064bb0 = some (.li 24 0) ∧
  fetchInst fetch 0x60064bb2 = some (.immediate 10 23 9) ∧
  fetchInst fetch 0x60064bb6 = some (.branch false 10 22 0xfffffe64) ∧
  fetchInst fetch 0x60064a1a = none ∧ storeAt fetch 0x60064a1a = none ∧
  stackAt fetch 0x60064a1a = some ⟨true, 0, 72⟩ ∧
  fetchInst fetch 0x60064a1c = some (.immediate 10 23 10) ∧
  fetchInst fetch 0x60064a20 = some (.branch false 10 22 0x1ca) ∧
  fetchInst fetch 0x60064bea = none ∧ storeAt fetch 0x60064bea = none ∧
  stackAt fetch 0x60064bea = some ⟨true, 0, 68⟩ ∧
  fetchInst fetch 0x60064bec = some (.immediate 10 23 11) ∧
  fetchInst fetch 0x60064bf0 = some (.branch false 10 22 0xfffffe64) ∧
  fetchInst fetch 0x60064a54 = some (.li 25 0) ∧
  fetchInst fetch 0x60064a56 = some (.immediate 10 23 12) ∧
  fetchInst fetch 0x60064a5a = none ∧ storeAt fetch 0x60064a5a = none ∧
  stackAt fetch 0x60064a5a = some ⟨true, 0, 64⟩ ∧
  fetchInst fetch 0x60064a5c = some (.branch false 10 22 0x1c8) ∧
  fetchInst fetch 0x60064c24 = none ∧ storeAt fetch 0x60064c24 = none ∧
  stackAt fetch 0x60064c24 = some ⟨true, 0, 60⟩ ∧
  fetchInst fetch 0x60064c26 = none ∧ storeAt fetch 0x60064c26 = none ∧
  stackAt fetch 0x60064c26 = some ⟨true, 24, 56⟩ ∧
  fetchInst fetch 0x60064c28 = some (.compact .add 24 0 26) ∧
  fetchInst fetch 0x60064c2a = some (.immediate 10 23 13) ∧
  fetchInst fetch 0x60064c2e = some (.branch false 10 22 0xfffffe66) ∧
  fetchInst fetch 0x60064a94 = some (.li 16 0) ∧
  fetchInst fetch 0x60064a96 = some (.immediate 10 23 14) ∧
  fetchInst fetch 0x60064a9a = none ∧ storeAt fetch 0x60064a9a = none ∧
  stackAt fetch 0x60064a9a = some ⟨false, 11, 120⟩ ∧
  fetchInst fetch 0x60064a9c = some (.branch false 10 11 0x1c6) ∧
  fetchInst fetch 0x60064c62 = some (.li 26 0) ∧
  fetchInst fetch 0x60064c64 = some (.addi 23 15) ∧
  fetchInst fetch 0x60064c66 = none ∧ storeAt fetch 0x60064c66 = none ∧
  stackAt fetch 0x60064c66 = some ⟨false, 10, 120⟩ ∧
  fetchInst fetch 0x60064c68 = some (.branch false 23 10 0xfffffb2a) ∧
  fetchInst fetch 0x60064792 = some (.compact .add 22 0 27) ∧
  fetchInst fetch 0x60064794 = some (.compact .add 23 0 20) ∧
  fetchInst fetch 0x60064796 = some (.li 10 0) ∧
  fetchInst fetch 0x60064798 = none ∧ storeAt fetch 0x60064798 = none ∧
  stackAt fetch 0x60064798 = some ⟨false, 27, 112⟩ ∧
  fetchInst fetch 0x6006479a = none ∧ storeAt fetch 0x6006479a = none ∧
  stackAt fetch 0x6006479a = some ⟨false, 20, 108⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  repeat' apply instDecidableAnd
  all_goals infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 72) = true ∧
  wordAllowed allowed (sp + 68) = true ∧
  wordAllowed allowed (sp + 64) = true ∧
  wordAllowed allowed (sp + 60) = true ∧
  wordAllowed allowed (sp + 56) = true ∧
  wordAllowed allowed (sp + 120) = true ∧
  wordAllowed allowed (sp + 112) = true ∧
  wordAllowed allowed (sp + 108) = true

def saved (regs : Reg → UInt32) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let data := RV32Word.store data (regs 2 + 72) 0
  let data := RV32Word.store data (regs 2 + 68) 0
  let data := RV32Word.store data (regs 2 + 64) 0
  let data := RV32Word.store data (regs 2 + 60) 0
  RV32Word.store data (regs 2 + 56) 0

def OutOfRange (regs : Reg → UInt32) (data : RV32Memory.Bytes) : Prop :=
  let limit := RV32Word.load (saved regs data) (regs 2 + 120)
  (¬ regs 10 < regs 22) ∧
  (¬ (regs 23 + 9) < regs 22) ∧
  (¬ (regs 23 + 10) < regs 22) ∧
  (¬ (regs 23 + 11) < regs 22) ∧
  (¬ (regs 23 + 12) < regs 22) ∧
  (¬ (regs 23 + 13) < regs 22) ∧
  (¬ (regs 23 + 14) < limit) ∧
  (¬ (regs 23 + 15) < limit)

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let slot := fun off => RV32Word.load (saved regs data) (regs 2 + off)
  if reg = 20 then slot 108
  else if reg = 27 then slot 112
  else if reg = 10 then 0
  else if reg = 23 then regs 20
  else if reg = 22 then regs 27
  else if reg = 26 then 0
  else if reg = 11 then slot 120
  else if reg = 16 then 0
  else if reg = 24 then regs 26
  else if reg = 25 then 0
  else regs reg

set_option maxHeartbeats 2000000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : Access allowed (regs 2))
    (outside : OutOfRange regs data) :
    RV32Memory.run fetch allowed 32 ⟨⟨0x600649e8, regs⟩, data⟩ =
      some ⟨⟨0x6006479c, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨gate1,
    ins4bb0, ins4bb2, gate2,
    save72R, save72S, save72, ins4a1c, gate3,
    save68R, save68S, save68, ins4bec, gate4,
    ins4a54, ins4a56, save64R, save64S, save64, gate5,
    save60R, save60S, save60, save56R, save56S, save56, ins4c28, ins4c2a, gate6,
    ins4a94, ins4a96, load120x11R, load120x11S, load120x11, gate7,
    ins4c62, ins4c64, load120x10R, load120x10S, load120x10, gate8,
    ins4792, ins4794, ins4796, load112x27R, load112x27S, load112x27, load108x20R, load108x20S, load108x20⟩ := code
  obtain ⟨slot72, slot68, slot64, slot60, slot56, slot120, slot112, slot108⟩ := access
  unfold OutOfRange saved at outside
  obtain ⟨out8, out9, out10, out11, out12, out13, out14, out15⟩ := outside
  rw [reg_next _ gate1]
  simp [execute, State.read, out8]
  rw [reg_next _ ins4bb0,
    reg_next _ ins4bb2,
    reg_next _ gate2]
  simp [execute, State.read, State.write, out9]
  rw [stack_next _ save72R save72S save72 (by exact slot72),
    reg_next _ ins4a1c,
    reg_next _ gate3]
  simp [execute, State.read, State.write, stackExec, StackOp.address, out10]
  rw [stack_next _ save68R save68S save68 (by exact slot68),
    reg_next _ ins4bec,
    reg_next _ gate4]
  simp [execute, State.read, State.write, stackExec, StackOp.address, out11]
  rw [reg_next _ ins4a54,
    reg_next _ ins4a56,
    stack_next _ save64R save64S save64 (by exact slot64),
    reg_next _ gate5]
  simp [execute, State.read, State.write, stackExec, StackOp.address, out12]
  rw [stack_next _ save60R save60S save60 (by exact slot60),
    stack_next _ save56R save56S save56 (by exact slot56),
    reg_next _ ins4c28,
    reg_next _ ins4c2a,
    reg_next _ gate6]
  simp [execute, Op.eval, State.read, State.write, stackExec, StackOp.address, out13]
  rw [reg_next _ ins4a94,
    reg_next _ ins4a96,
    stack_next _ load120x11R load120x11S load120x11 (by exact slot120),
    reg_next _ gate7]
  simp [execute, State.read, State.write, stackExec, StackOp.address, out14]
  rw [reg_next _ ins4c62,
    reg_next _ ins4c64,
    stack_next _ load120x10R load120x10S load120x10 (by exact slot120),
    reg_next _ gate8]
  simp [execute, State.read, State.write, stackExec, StackOp.address, out15]
  rw [reg_next _ ins4792,
    reg_next _ ins4794,
    reg_next _ ins4796,
    stack_next _ load112x27R load112x27S load112x27 (by exact slot112),
    stack_next _ load108x20R load108x20S load108x20 (by exact slot108)]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write, saved]
  funext reg
  simp only [registers, saved]
  by_cases r20 : reg = 20
  · subst reg; rfl
  by_cases r27 : reg = 27
  · subst reg; rfl
  by_cases r10 : reg = 10
  · subst reg; rfl
  by_cases r23 : reg = 23
  · subst reg; rfl
  by_cases r22 : reg = 22
  · subst reg; rfl
  by_cases r26 : reg = 26
  · subst reg; rfl
  by_cases r11 : reg = 11
  · subst reg; rfl
  by_cases r16 : reg = 16
  · subst reg; rfl
  by_cases r24 : reg = 24
  · subst reg; rfl
  by_cases r25 : reg = 25
  · subst reg; rfl
  simp [*]

end LeanKey.Machine.LoopZero

#print axioms LeanKey.Machine.LoopZero.run
