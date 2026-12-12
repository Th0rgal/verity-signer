import LeanNative.Semantics.RV32Leaf
import Spec.Fast.Journal

set_option autoImplicit false

namespace LeanKey.Machine

open LeanNative.RV32Leaf
open LeanKey.Fast.Journal

theorem target_refines (code : Code) (decoded : Valid code .sltu 11 10)
    (fetch : Fetch) (state : State) (aligned : state.pc.toNat % 2 = 0)
    (loaded : Loaded fetch state.pc code.bytes) :
    Returns fetch 2 state (target (state.read 10) (state.read 11)) := by
  have equivalent (left right : UInt32) : Op.sltu.eval right left = target left right := by
    simp only [Op.eval, target, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
    split <;> split <;> first | rfl | omega
  rw [← equivalent]
  exact validate decoded fetch state aligned loaded

theorem update_high (code : Code) (decoded : Valid code .sltu 11 10)
    (fetch : Fetch) (state final : State) (aligned : state.pc.toNat % 2 = 0)
    (loaded : Loaded fetch state.pc code.bytes) (executed : run fetch 2 state = some final)
    (ticket : UInt32) :
    let slots := (state.read 10, state.read 11)
    let updated := if final.read 10 = 0 then (ticket, slots.2) else (slots.1, ticket)
    Spec.Fast.Journal.high updated = max (Spec.Fast.Journal.high slots) ticket.toNat := by
  obtain ⟨actual, steps, _, value, _⟩ := target_refines code decoded fetch state aligned loaded
  have same := Option.some.inj (steps.symm.trans executed)
  dsimp only
  rw [← same, value]
  exact Spec.Fast.Journal.written (state.read 10, state.read 11) ticket

end LeanKey.Machine
