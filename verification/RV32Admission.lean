import verification.RV32Preserved
import LeanKey.Fast.Demo

set_option autoImplicit false

namespace LeanKey.Machine.Admission

open LeanNative.RV32Leaf LeanKey.Fast

def entry : UInt32 := 0x60073aa8
def image : List UInt8 := [
  0x93, 0x07, 0x40, 0x02, 0x2a, 0x84, 0x63, 0x9c, 0xf5, 0x46,
  0x05, 0x45, 0x63, 0x19, 0xa6, 0x46, 0x37, 0x35, 0x05, 0x00,
  0x7d, 0x05, 0x63, 0x64, 0xd5, 0x46]

def cost (length pressed : UInt32) : Nat :=
  (if length = 36 then (if pressed = 1 then 3 else 0) + 2 else 0) + 3

def nextPC (length pressed charged : UInt32) : UInt32 :=
  if length = 36 ∧ pressed = 1 ∧ charged < 340000 then 0x60073ac2 else 0x60073f26

def exitState (regs : Reg → UInt32) (final : State) : Prop :=
  final.pc = nextPC (regs 11) (regs 12) (regs 13) ∧ final.regs 8 = regs 10 ∧
    final.regs 11 = regs 11 ∧ final.regs 12 = regs 12 ∧ final.regs 13 = regs 13 ∧
    final.regs 14 = regs 14 ∧ Preserved regs final.regs

local macro "bytesAtPC " pc:num " using " bytes:ident : tactic =>
  `(tactic| (simp [execute, entry]
             change fetchInst _ $pc = _
             simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl))

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (apply advance $inst; · bytesAtPC $pc using $bytes))

local macro "finishGate" : tactic =>
  `(tactic| (refine ⟨_, rfl, ?_, UInt32.zero_add _, rfl, rfl, rfl, rfl, by provePreserved⟩
             simp [execute, entry, nextPC, *]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem refines (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch entry image) :
    Reaches fetch (cost (regs 11) (regs 12)) ⟨entry, regs⟩ (exitState regs) := by
  simp only [image, entry, Loaded, UInt32.reduceAdd] at loaded
  unfold cost
  consume 0x60073aa8 (.immediate 15 0 36) using loaded
  consume 0x60073aac (.compact .add 8 0 10) using loaded
  by_cases length : regs 11 = 36
  case neg =>
    rw [ite_eq_right length]
    apply equality_step false false 11 15 1144 false
    · bytesAtPC 0x60073aae using loaded
    · exact decide_eq_false length
    finishGate
  rw [ite_eq_left length]
  apply equality_step false false 11 15 1144 true
  · bytesAtPC 0x60073aae using loaded
  · exact decide_eq_true length
  consume 0x60073ab2 (.li 10 1) using loaded
  by_cases pressed : regs 12 = 1
  case neg =>
    rw [ite_eq_right pressed]
    apply equality_step false false 12 10 1138 false
    · bytesAtPC 0x60073ab4 using loaded
    · exact decide_eq_false pressed
    finishGate
  rw [ite_eq_left pressed]
  apply equality_step false false 12 10 1138 true
  · bytesAtPC 0x60073ab4 using loaded
  · exact decide_eq_true pressed
  consume 0x60073ab8 (.immediate 10 0 0x53000) using loaded
  consume 0x60073abc (.addi 10 31) using loaded
  by_cases room : regs 13 < 340000
  · apply branch_step true 10 13 1128 false
    · bytesAtPC 0x60073abe using loaded
    · simp [execute, State.read, State.write, UInt32.lt_iff_toNat_lt] at room ⊢; omega
    finishGate
  · apply branch_step true 10 13 1128 true
    · bytesAtPC 0x60073abe using loaded
    · simp [execute, State.read, State.write, UInt32.lt_iff_toNat_lt] at room ⊢; omega
    finishGate

theorem refusal (buf : Buf) (length pressed charged persisted : UInt32)
    (failed : nextPC length pressed charged = 0x60073f26) :
    finishDemo buf length pressed charged persisted = refuseDemo buf := by
  unfold nextPC at failed
  split at failed
  · contradiction
  · rename_i denied
    simp [finishDemo, demoTicket, denied]

theorem cutoff_mutant : nextPC 36 1 339999 = 0x60073ac2 ∧
    nextPC 36 1 340000 ≠ (if (340000 : UInt32) ≤ 340000 then 0x60073ac2 else 0x60073f26) := by
  decide +kernel

end LeanKey.Machine.Admission

#print axioms LeanKey.Machine.Admission.refines
#print axioms LeanKey.Machine.Admission.refusal
#print axioms LeanKey.Machine.Admission.cutoff_mutant
