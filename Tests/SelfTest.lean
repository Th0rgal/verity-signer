import LeanKey.SelfTest

/-!
# The power-on self-test

Every check of `LeanKey.SelfTest` passes on the host, and the flag drops to `0` when any one of
them fails.
-/

namespace LeanKey.Tests.SelfTest

open LeanKey.SelfTest

#guard checks.length = 5
#guard checks.all id
#guard selfTest = 1

/-- The flag of `checks` with the check at `i` failing. -/
def flagWithFailure (i : Nat) : UInt32 := flagOf (checks.set i false)

#guard (List.range checks.length).all fun i => flagWithFailure i = 0

-- A one-byte change in each known answer is caught.
#guard decide (keccak256 [] ≠ keccakEmpty.set 0 0)
#guard decide (keccak256 [0x61, 0x62, 0x63] ≠ keccakAbc.set 31 0)
#guard decide (shake256 [] LeanKey.N ≠ shakeEmpty18.set 17 0)

private theorem all_false : ∀ (cs : List Bool), false ∈ cs → cs.all id = false
  | [], h => nomatch h
  | c :: cs, h => by
      cases c with
      | false => rfl
      | true =>
          have h' : false ∈ cs := by
            cases h with
            | tail _ h' => exact h'
          exact all_false cs h'

theorem flagOf_fail (cs : List Bool) (h : false ∈ cs) : flagOf cs = 0 := by
  unfold flagOf
  rw [all_false cs h]
  rfl

theorem flagOf_pass (cs : List Bool) (h : cs.all id = true) : flagOf cs = 1 := by
  simp [flagOf, h]

end LeanKey.Tests.SelfTest
