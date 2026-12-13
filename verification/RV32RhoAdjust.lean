import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.RhoAdjust

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

inductive Kind where
  | minus9 | plus8 | minus20 | plus27
  deriving DecidableEq, Repr

def Code (fetch : Fetch) (kind : Kind) (pc : UInt32) : Prop :=
  match kind with
  | .minus9 => fetchInst fetch pc = some (.alu .add 10 21 24) ∧
      fetchInst fetch (pc + 4) = some (.alu .sub 9 10 9)
  | .plus8 => fetchInst fetch pc = some (.compact .add 8 8 27)
  | .minus20 => fetchInst fetch pc = some (.alu .add 10 21 24) ∧
      fetchInst fetch (pc + 4) = some (.alu .sub 9 10 20)
  | .plus27 => fetchInst fetch pc = some (.compact .add 27 27 22)

instance (fetch : Fetch) (kind : Kind) (pc : UInt32) : Decidable (Code fetch kind pc) := by
  cases kind <;> unfold Code <;> infer_instance

def regs (kind : Kind) (live : Reg → UInt32) (r : Reg) : UInt32 :=
  let sum := live 21 + live 24
  match kind with
  | .minus9 => if r = 9 then sum - live 9 else if r = 10 then sum else live r
  | .plus8 => if r = 8 then live 8 + live 27 else live r
  | .minus20 => if r = 9 then sum - live 20 else if r = 10 then sum else live r
  | .plus27 => if r = 27 then live 27 + live 22 else live r

def steps : Kind → Nat
  | .minus9 | .minus20 => 2
  | .plus8 | .plus27 => 1

def width : Kind → UInt32
  | .minus9 | .minus20 => 8
  | .plus8 | .plus27 => 2

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} {kind : Kind} {pc : UInt32} (code : Code fetch kind pc)
    (allowed : Writable) (live : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed (steps kind) ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨pc + width kind, regs kind live⟩, data⟩ := by
  cases kind <;> unfold steps width
  case minus9 | minus20 =>
    obtain ⟨add, sub⟩ := code
    rw [reg_next _ add, reg_next _ sub]
    simp [RV32Memory.run, execute, State.read, State.write, Op.eval, UInt32.add_assoc]
    funext r
    by_cases zero : r = 0 <;> simp [regs, zero]
  case plus8 | plus27 =>
    unfold Code at code
    rw [reg_next _ code]
    simp [RV32Memory.run, execute, State.read, State.write, Op.eval]
    funext r
    by_cases zero : r = 0 <;> simp [regs, zero]

end LeanKey.Machine.RhoAdjust

#print axioms LeanKey.Machine.RhoAdjust.run
