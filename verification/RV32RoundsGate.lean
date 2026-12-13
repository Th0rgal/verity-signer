import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.RoundsGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006258e = none ∧ storeAt fetch 0x6006258e = none ∧
  stackAt fetch 0x6006258e = some ⟨true, 19, 16⟩ ∧
  CopyBlock.Call fetch 0x60062590 ∧ fetchInst fetch 0x6006259c = some (.candi 8 1) ∧
  fetchInst fetch 0x6006259e = some (.equality true false 8 0 6) ∧
  fetchInst fetch 0x600625a4 = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch 0x600625a8 = none ∧ storeAt fetch 0x600625a8 = none ∧
  stackAt fetch 0x600625a8 = none ∧ loadAt fetch 0x600625a8 = some ⟨10, 18, 0⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def saved (regs : Reg → UInt32) (data : RV32Memory.Bytes) :=
  RV32Word.store data (regs 2 + 16) (regs 19)

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  if reg = 18 then (saved regs data Wipe.base).toUInt32
  else if reg = 10 then Wipe.base
  else Wipe.called regs 0x6006259c reg

theorem beforeGuard {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : wordAllowed allowed (regs 2 + 16) = true) :
    RV32Memory.run fetch allowed 9 ⟨⟨0x6006258e, regs⟩, data⟩ =
      some ⟨⟨0x6006259c, Wipe.called regs 0x6006259c⟩, saved regs data⟩ := by
  obtain ⟨nr, ns, store, call, _⟩ := code
  rw [stack_next _ nr ns store (by exact access)]
  exact lift_run (BoxCall.call runtime call regs) allowed _

theorem afterGuard {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (tag : regs 8 = 1)
    (read : allowed Wipe.base = true) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x6006259e, Wipe.called regs 0x6006259c⟩, saved regs data⟩ =
      some ⟨⟨0x600625ac, registers regs data⟩, saved regs data⟩ := by
  obtain ⟨_, _, _, _, _, branch, base, nr, ns, nt, load⟩ := code
  rw [reg_next _ branch]
  simp [execute, State.read, Wipe.called, tag]
  rw [reg_next _ base, load_next _ nr ns nt load (by simpa [Load.address, execute, State.read,
    State.write] using read)]
  simp [RV32Memory.run, readByte, Load.address, execute, State.read, State.write]
  funext reg
  by_cases dst : reg = 18
  · subst reg; rfl
  by_cases ptr : reg = 10
  · subst reg; rfl
  simp [registers, Wipe.called, dst, ptr]

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes) (tag : regs 8 = 1)
    (access : wordAllowed allowed (regs 2 + 16) = true) (read : allowed Wipe.base = true) :
    RV32Memory.run fetch allowed 13 ⟨⟨0x6006258e, regs⟩, data⟩ =
      some ⟨⟨0x600625ac, registers regs data⟩, saved regs data⟩ := by
  rw [show 13 = 9 + 4 by decide, run_append (beforeGuard code runtime allowed regs data access) 4,
    reg_next (.candi 8 1) code.2.2.2.2.1]
  have masked : execute ⟨0x6006259c, Wipe.called regs 0x6006259c⟩ (.candi 8 1) =
      ⟨0x6006259e, Wipe.called regs 0x6006259c⟩ := by
    simp [execute, State.read, State.write, Wipe.called, tag]
    funext reg
    by_cases same : reg = 8
    · subst reg; simp [Wipe.called, tag]
    · simp [Wipe.called, same]
  rw [masked]
  exact afterGuard code allowed regs data tag read

end LeanKey.Machine.RoundsGate

#print axioms LeanKey.Machine.RoundsGate.beforeGuard
#print axioms LeanKey.Machine.RoundsGate.afterGuard
#print axioms LeanKey.Machine.RoundsGate.run
