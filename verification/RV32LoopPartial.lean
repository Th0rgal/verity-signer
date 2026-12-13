import verification.RV32LoopZero
import verification.RV32XorFrame

set_option autoImplicit false

namespace LeanKey.Machine.LoopPartial

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def saved (regs : Reg → UInt32) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let data := RV32Word.store data (regs 2 + 68) 0
  let data := RV32Word.store data (regs 2 + 64) 0
  let data := RV32Word.store data (regs 2 + 60) 0
  RV32Word.store data (regs 2 + 56) (regs 24)

theorem slot72 (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Word.load (saved regs data) (regs 2 + 72) = RV32Word.load data (regs 2 + 72) := by
  simp (disch := decide +kernel) only [saved, XorFrame.load_other]

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let slot := fun off => RV32Word.load (saved regs data) (regs 2 + off)
  if reg = 20 then slot 108
  else if reg = 27 then slot 112
  else if reg = 10 then 0
  else if reg = 23 then regs 20
  else if reg = 22 then regs 27
  else if reg = 26 then 0
  else if reg = 11 then 58
  else if reg = 16 then 0
  else if reg = 24 then regs 26
  else if reg = 25 then 0
  else regs reg

set_option maxHeartbeats 2000000 in
theorem run {fetch : Fetch} (code : LoopZero.Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : LoopZero.Access allowed (regs 2))
    (index : regs 23 = 48) (limit : regs 22 = 58)
    (size : RV32Word.load data (regs 2 + 120) = 58) :
    RV32Memory.run fetch allowed 25 ⟨⟨0x60064bea, regs⟩, data⟩ =
      some ⟨⟨0x6006479c, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _,
    save68R, save68S, save68, ins4bec, gate4,
    ins4a54, ins4a56, save64R, save64S, save64, gate5,
    save60R, save60S, save60, save56R, save56S, save56, ins4c28, ins4c2a, gate6,
    ins4a94, ins4a96, load120x11R, load120x11S, load120x11, gate7,
    ins4c62, ins4c64, load120x10R, load120x10S, load120x10, gate8,
    ins4792, ins4794, ins4796, load112x27R, load112x27S, load112x27, load108x20R, load108x20S, load108x20⟩ := code
  obtain ⟨slot72, slot68, slot64, slot60, slot56, slot120, slot112, slot108⟩ := access
  have reload : RV32Word.load (saved regs data) (regs 2 + 120) = 58 := by
    simpa (disch := decide +kernel) only [saved, XorFrame.load_other] using size
  unfold saved at reload
  rw [stack_next _ save68R save68S save68 (by exact slot68),
    reg_next _ ins4bec,
    reg_next _ gate4]
  simp [execute, State.read, State.write, stackExec, StackOp.address, index, limit]
  rw [reg_next _ ins4a54,
    reg_next _ ins4a56,
    stack_next _ save64R save64S save64 (by exact slot64),
    reg_next _ gate5]
  simp [execute, State.read, State.write, stackExec, StackOp.address, index, limit]
  rw [stack_next _ save60R save60S save60 (by exact slot60),
    stack_next _ save56R save56S save56 (by exact slot56),
    reg_next _ ins4c28,
    reg_next _ ins4c2a,
    reg_next _ gate6]
  simp [execute, Op.eval, State.read, State.write, stackExec, StackOp.address, index, limit]
  rw [reg_next _ ins4a94,
    reg_next _ ins4a96,
    stack_next _ load120x11R load120x11S load120x11 (by exact slot120),
    reg_next _ gate7]
  simp [execute, State.read, State.write, stackExec, StackOp.address, index, reload]
  rw [reg_next _ ins4c62,
    reg_next _ ins4c64,
    stack_next _ load120x10R load120x10S load120x10 (by exact slot120),
    reg_next _ gate8]
  simp [execute, State.read, State.write, stackExec, StackOp.address, index, reload]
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

end LeanKey.Machine.LoopPartial

#print axioms LeanKey.Machine.LoopPartial.slot72
#print axioms LeanKey.Machine.LoopPartial.run
