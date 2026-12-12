import verification.RV32Acknowledge
import verification.UpstreamDevice

set_option autoImplicit false

namespace LeanKey.Machine

open LeanNative.RV32Leaf LeanKey.Fast LeanKey.Fast.Journal LeanKey.Upstream
open OracleComp OracleSpec leanSphincs.Model _root_.Spec.Fast _root_.Spec.Fast.Journal

theorem admission (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch entry bodyBytes)
    (limit : regs 10 = standardLimit) (input : Buf) (length pressed : UInt32) :
    let before := (regs 11, regs 12)
    let after := (regs 13, regs 14)
    let ticket := prepareDemo input length pressed before.1 before.2
    Reaches fetch (steps regs) ⟨entry, regs⟩ (fun final =>
      (ticket ≠ 0 ∧ final.read 10 = ticket) ↔
        Authorized (bytesAt input 500 36) length pressed before after) := by
  intro before after ticket
  obtain ⟨final, ran, _, value, _⟩ := acknowledge_refines fetch regs loaded
  refine ⟨final, ran, ?_⟩
  rw [limit] at value
  simpa only [enters, decide_eq_true_eq, value] using enters_iff input length pressed before after

def Conforms (oracle : QueryImpl RandomPermutationOracles Id) (input : Buf)
    (length pressed : UInt32) (before after : Slots) (output : Buf) : Prop :=
  let message := bytesAt input 500 36
  let keys := simulateQ oracle (leanSphincs.Spec.keygen (bytesAt input 400 32) 10)
  let signature := simulateQ oracle (leanSphincs.Spec.sign keys.2 message)
  ∀ pos, pos < arena →
    (Authorized message length pressed before after → at_ output pos = visibleByte signature pos) ∧
    (¬ Authorized message length pressed before after → at_ output pos = visibleByte none pos)

private theorem conforms_complete (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    (input : Buf) (length pressed : UInt32) (before after : Slots) :
    Conforms oracle input length pressed before after
      (completeDemo input length pressed before.1 before.2 after.1 after.2) := by
  exact fun pos inside => entire_arena oracle forward input length pressed before after pos inside

theorem hybrid_output (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch inlineEntry inlineBytes)
    (input : Buf) (valid : coherent (regs 13) (regs 14) = true) :
    Reaches fetch 18 ⟨inlineEntry, regs⟩ (fun final =>
      Conforms oracle input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)
        (finishDemo input (final.read 11) (final.read 12) (final.read 13) (final.read 14))) := by
  obtain ⟨final, ran, _, _, length, pressed, charged, value⟩ := inline_refines fetch regs loaded
  have same : finishDemo input (final.read 11) (final.read 12) (final.read 13) (final.read 14) =
      completeDemo input (regs 11) (regs 12) (regs 13) (regs 14) (regs 15) (regs 16) := by
    rw [length, pressed, charged, value, completeDemo, ite_eq_left valid]
  refine ⟨final, ran, ?_⟩
  dsimp only
  rw [same]
  exact conforms_complete oracle forward input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)

end LeanKey.Machine

#print axioms LeanKey.Machine.admission
#print axioms LeanKey.Machine.hybrid_output
