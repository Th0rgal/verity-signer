import verification.RV32RoundsRead

set_option autoImplicit false

namespace LeanKey.Machine.RoundsByte

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) (pc off slot : UInt32) (short : Bool) : Prop :=
  RoundsRead.Site fetch pc 10 off ∧ fetchInst fetch (pc + 16) = none ∧
  storeAt fetch (pc + 16) = none ∧
  if short then stackAt fetch (pc + 16) = some ⟨true, 10, slot⟩
  else stackAt fetch (pc + 16) = none ∧ loadAt fetch (pc + 16) = none ∧
    wordAt fetch (pc + 16) = some ⟨true, 2, 10, slot⟩

instance (fetch : Fetch) (pc off slot : UInt32) (short : Bool) :
    Decidable (Code fetch pc off slot short) := by
  unfold Code
  cases short <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance

theorem run {fetch : Fetch} {pc off slot : UInt32} {short : Bool}
    (code : Code fetch pc off slot short) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (base : regs 24 = Wipe.base) (access : wordAllowed allowed (regs 2 + slot) = true)
    (readable : allowed (Wipe.base + off) = true) :
    RV32Memory.run fetch allowed 10 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + (if short then 18 else 20), RoundsRead.readRegs regs data pc 10 off⟩,
        RV32Word.store data (regs 2 + slot) (data (Wipe.base + off)).toUInt32⟩ := by
  obtain ⟨site, nr, ns, store⟩ := code
  rw [RV32Memory.run_append (RoundsRead.one site runtime allowed regs data base readable) 1]
  cases short with
  | false =>
    obtain ⟨nt, nl, sw⟩ := store
    rw [word_next (state := ⟨⟨pc + 16, _⟩, data⟩) (fuel := 0)
      ⟨true, 2, 10, slot⟩ nr ns nt nl sw (by exact access)]
    simp [RV32Memory.run, wordExec, WordOp.address, State.read, UInt32.add_assoc, RoundsRead.readRegs,
      Wipe.called]
  | true =>
    rw [stack_next (state := ⟨⟨pc + 16, _⟩, data⟩) (fuel := 0)
      ⟨true, 10, slot⟩ nr ns store (by exact access)]
    simp [RV32Memory.run, stackExec, StackOp.address, State.read, UInt32.add_assoc, RoundsRead.readRegs,
      Wipe.called]

end LeanKey.Machine.RoundsByte

#print axioms LeanKey.Machine.RoundsByte.run
