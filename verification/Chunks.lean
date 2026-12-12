import verification.Oracle
import verification.ChunkStep
import Spec.Correct.Lists

set_option autoImplicit false

namespace LeanKey.Upstream

private theorem empty_chunks (width : Nat) (positive : 0 < width) : chunks [] width = [] := by
  simp only [chunks, Nat.ne_of_gt positive, ↓reduceIte, List.length_nil, Nat.zero_add]
  rw [Nat.div_eq_of_lt (by omega)]
  rfl

theorem chunks_eq (width : Nat) (positive : 0 < width) (data : Bytes) :
    leanSphincs.Spec.chunks data width = chunks data width := by
  unfold leanSphincs.Spec.chunks
  match data with
  | [] => rw [empty_chunks width positive]; cases width <;> rfl
  | byte :: rest =>
    rw [chunk_step width positive]
    by_cases full : width ≤ (byte :: rest).length
    · have step := Spec.Correct.chunks_append (a := (byte :: rest).take width)
        (rest := (byte :: rest).drop width) (Nat.ne_of_gt positive)
        (by rw [List.length_take, Nat.min_eq_left full])
      rw [List.take_append_drop] at step
      rw [step]
      exact congrArg (List.cons _) (chunks_eq width positive ((byte :: rest).drop width))
    · have count : ((byte :: rest).length + width - 1) / width = 1 := by
        apply Nat.div_eq_of_lt_le <;> simp only [List.length_cons, Nat.succ_mul] at * <;> omega
      rw [List.drop_eq_nil_of_le (by omega), chunks, ite_eq_right (Nat.ne_of_gt positive), count]
      cases width with
      | zero => contradiction
      | succ width => simp [List.toChunks]
termination_by data.length
decreasing_by rw [List.length_drop]; simp only [List.length_cons]; omega

theorem reject_zero_width : leanSphincs.Spec.chunks [1] 0 ≠ chunks [1] 0 := by decide

open OracleComp OracleSpec leanSphincs.Model

theorem simulate_secrets (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    (seed secret : Bytes) (count : Nat) (addr : Bytes) :
    simulateQ oracle (leanSphincs.Spec.secrets seed secret count addr) =
      LeanKey.secrets seed secret count addr := by
  rw [leanSphincs.Spec.secrets, simulateQ_map, simulate_shake oracle forward]
  exact chunks_eq N (by decide) _

end LeanKey.Upstream

#print axioms LeanKey.Upstream.simulate_secrets
#print axioms LeanKey.Upstream.reject_zero_width
