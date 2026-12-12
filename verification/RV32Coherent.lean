import verification.RV32Preserved
import LeanKey.Fast.Journal
import Init.Data.UInt.Bitwise

set_option autoImplicit false

namespace LeanKey.Machine.Coherent

open LeanNative.RV32Leaf LeanKey.Fast.Journal

def entry : UInt32 := 0x60074160

def image : List UInt8 := [
  0xb7, 0x34, 0x05, 0x00, 0x93, 0x84, 0x04, 0x02, 0x2a, 0x84,
  0x63, 0xef, 0xd4, 0x00, 0x63, 0xed, 0xe4, 0x00, 0x33, 0xe5,
  0xe6, 0x00, 0x25, 0xc9, 0x13, 0x85, 0x16, 0x00, 0x63, 0x05,
  0xe5, 0x06, 0x13, 0x05, 0x17, 0x00, 0x63, 0x01, 0xd5, 0x06]

def cost (left right : UInt32) : Nat :=
  (if standardLimit < left then 0 else
    (if standardLimit < right then 0 else
      (if left ||| right = 0 then 0 else
        (if left + 1 = right then 0 else 2) + 2) + 2) + 1) + 4

def exitState (regs : Reg → UInt32) (final : State) : Prop :=
  final.pc = (if coherent (regs 13) (regs 14) then 0x600741e6 else 0x60074188) ∧
    final.regs 8 = regs 10 ∧ final.regs 11 = regs 11 ∧ final.regs 12 = regs 12 ∧
    final.regs 13 = regs 13 ∧ final.regs 14 = regs 14 ∧ final.regs 15 = regs 15 ∧
    final.regs 16 = regs 16 ∧ Preserved regs final.regs

local macro "bytesAtPC " pc:num " using " bytes:ident : tactic =>
  `(tactic| (simp [execute, entry]
             change fetchInst _ $pc = _
             simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl))

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (apply advance $inst; · bytesAtPC $pc using $bytes))

local macro "finishGate" : tactic =>
  `(tactic| (refine ⟨_, rfl, ?_, UInt32.zero_add _, rfl, rfl, rfl, rfl, rfl, rfl, by provePreserved⟩
             simp [execute, entry, coherent, ← UInt32.not_lt, ← UInt32.or_eq_zero_iff, *]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem refines (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch entry image) :
    Reaches fetch (cost (regs 13) (regs 14)) ⟨entry, regs⟩ (exitState regs) := by
  simp only [image, entry, Loaded, UInt32.reduceAdd] at loaded
  unfold cost
  consume 0x60074160 (.immediate 9 0 0x53000) using loaded
  consume 0x60074164 (.immediate 9 9 32) using loaded
  consume 0x60074168 (.compact .add 8 0 10) using loaded
  by_cases left : standardLimit < regs 13
  · rw [ite_eq_left left]
    apply branch_step true 9 13 30 true
    · bytesAtPC 0x6007416a using loaded
    · simp [execute, State.read, State.write, standardLimit] at left ⊢; assumption
    finishGate
  rw [ite_eq_right left]
  apply branch_step true 9 13 30 false
  · bytesAtPC 0x6007416a using loaded
  · simp [execute, State.read, State.write, standardLimit] at left ⊢; assumption
  by_cases right : standardLimit < regs 14
  · rw [ite_eq_left right]
    apply branch_step true 9 14 26 true
    · bytesAtPC 0x6007416e using loaded
    · simp [execute, State.read, State.write, standardLimit] at right ⊢; assumption
    finishGate
  rw [ite_eq_right right]
  apply branch_step true 9 14 26 false
  · bytesAtPC 0x6007416e using loaded
  · simp [execute, State.read, State.write, standardLimit] at right ⊢; assumption
  consume 0x60074172 (.alu .or 10 13 14) using loaded
  by_cases zero : regs 13 ||| regs 14 = 0
  · rw [ite_eq_left zero]
    apply equality_step true true 10 0 112 true
    · bytesAtPC 0x60074176 using loaded
    · exact decide_eq_true zero
    finishGate
  rw [ite_eq_right zero]
  apply equality_step true true 10 0 112 false
  · bytesAtPC 0x60074176 using loaded
  · exact decide_eq_false zero
  consume 0x60074178 (.immediate 10 13 1) using loaded
  by_cases successor : regs 13 + 1 = regs 14
  · rw [ite_eq_left successor]
    apply equality_step false true 10 14 106 true
    · bytesAtPC 0x6007417c using loaded
    · exact decide_eq_true successor
    finishGate
  rw [ite_eq_right successor]
  apply equality_step false true 10 14 106 false
  · bytesAtPC 0x6007417c using loaded
  · exact decide_eq_false successor
  consume 0x60074180 (.immediate 10 14 1) using loaded
  by_cases predecessor : regs 14 + 1 = regs 13
  · apply equality_step false true 10 13 98 true
    · bytesAtPC 0x60074184 using loaded
    · exact decide_eq_true predecessor
    finishGate
  · apply equality_step false true 10 13 98 false
    · bytesAtPC 0x60074184 using loaded
    · exact decide_eq_false predecessor
    finishGate

end LeanKey.Machine.Coherent

#print axioms LeanKey.Machine.Coherent.refines
