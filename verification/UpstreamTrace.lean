import verification.UpstreamDevice

set_option autoImplicit false

namespace LeanKey.Upstream.Trace

open OracleComp OracleSpec leanSphincs.Model LeanKey.Fast _root_.Spec.Fast _root_.Spec.Fast.Journal

abbrev Snapshot := Fin arena → UInt8

def observe : Slots → List Visit → List (Option Snapshot)
  | _, [] => []
  | before, visit :: rest =>
    let response := visit.invoked.map fun loaded =>
      let output := completeDemo loaded visit.length visit.pressed before.1 before.2 visit.after.1 visit.after.2
      fun index : Fin arena => at_ output index.val
    response :: observe visit.after rest

def Provisioned (seed : Bytes) (visits : List Visit) : Prop :=
  ∀ visit ∈ visits, ∀ loaded, visit.invoked = some loaded →
    bytesAt loaded 400 32 = seed ∧ bytesAt loaded 500 36 = bytesAt visit.packet 500 36

private instance authorizedDec (message : Bytes) (length pressed : UInt32) (before after : Slots) :
    Decidable (Authorized message length pressed before after) := by
  unfold Authorized Valid
  infer_instance

variable (oracle : QueryImpl RandomPermutationOracles Id)

def disclose (seed : Bytes) : Slots → List Visit → List (Option (Option Bytes))
  | _, [] => []
  | before, visit :: rest =>
    let message := bytesAt visit.packet 500 36
    let response := visit.invoked.map fun _ =>
      if Authorized message visit.length visit.pressed before visit.after then
        let keys := simulateQ oracle (leanSphincs.Spec.keygen seed 10)
        simulateQ oracle (leanSphincs.Spec.sign keys.2 message)
      else none
    response :: disclose seed visit.after rest

def render (event : Option (Option Bytes)) : Option Snapshot :=
  event.map fun signature index => visibleByte signature index.val

variable (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulation {seed : Bytes} {before : Slots} {visits : List Visit}
    (key : Provisioned seed visits) :
    observe before visits = (disclose oracle seed before visits).map render := by
  induction visits generalizing before with
  | nil => rfl
  | cons visit rest later =>
    have tail : Provisioned seed rest := fun item member => key item (List.mem_cons_of_mem _ member)
    rw [observe, disclose, List.map_cons, later (before := visit.after) tail]
    congr 1
    cases called : visit.invoked with
    | none => rfl
    | some loaded =>
      obtain ⟨secret, message⟩ := key visit (by simp) loaded called
      simp only [render, Option.map_some]
      apply congrArg some
      funext index
      have point := entire_arena oracle forward loaded visit.length visit.pressed before visit.after
        index.val index.isLt
      dsimp only at point
      rw [secret, message] at point
      split
      · exact point.1 (by assumption)
      · exact point.2 (by assumption)

theorem noninterference {seed other : Bytes} {before start : Slots} {visits alternate : List Visit}
    (key : Provisioned seed visits) (otherKey : Provisioned other alternate)
    (same : disclose oracle seed before visits = disclose oracle other start alternate) :
    observe before visits = observe start alternate := by
  rw [simulation oracle forward key, simulation oracle forward otherKey, same]

theorem confined_budget {seed : Bytes} {initial before : Slots} {attempts : Nat} {visits : List Visit}
    (prior : History initial before attempts) (key : Provisioned seed visits) (run : Serialized before visits) :
    observe before visits = (disclose oracle seed before visits).map render ∧
      high initial + attempts + entries before visits ≤ 340000 :=
  ⟨simulation oracle forward key, execution_bound prior run⟩

omit forward in
theorem cut_then_refusal (packet : Buf) (before : Slots) (seed : Bytes) :
    let cut : Visit := ⟨packet, 36, 1, before, none⟩
    let malformed : Visit := ⟨packet, 35, 1, before, some packet⟩
    disclose oracle seed before [cut, malformed] = [none, some none] := by
  have denied : ¬ Authorized (bytesAt packet 500 36) 35 1 before before := by
    intro auth
    exact (by decide : (35 : UInt32).toNat ≠ 36) auth.2.1
  simp only [disclose, Option.map_none, Option.map_some, denied, ite_false]

omit forward in
theorem residue_mutant (snapshot : Snapshot) (leak : snapshot ⟨400, by decide⟩ ≠ 0) :
    ∀ event, render event ≠ some snapshot := by
  rintro (_ | signature) same
  · contradiction
  have equal := Option.some.inj same
  apply leak
  rw [← equal]
  cases signature <;> rfl

end LeanKey.Upstream.Trace

#print axioms LeanKey.Upstream.Trace.simulation
#print axioms LeanKey.Upstream.Trace.noninterference
#print axioms LeanKey.Upstream.Trace.confined_budget
#print axioms LeanKey.Upstream.Trace.cut_then_refusal
#print axioms LeanKey.Upstream.Trace.residue_mutant
