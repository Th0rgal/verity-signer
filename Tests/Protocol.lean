import Spec.Protocol

namespace LeanKey.Protocol.Tests

def message : Bytes := List.replicate 36 42
def approved : List Event := [.host message, .confirm message, .execute]

theorem last_ticket : run ⟨339999, .idle⟩ (approved ++ approved) =
    (⟨340000, .idle⟩, [⟨340000, message⟩]) := by decide

theorem interrupted : run ⟨0, .idle⟩
    ([.host message, .confirm message, .reset, .execute] ++ approved) =
    (⟨2, .idle⟩, [⟨2, message⟩]) := by decide

theorem cancel_blocks_replay : run ⟨0, .idle⟩
    [.host message, .cancel, .confirm message, .execute] = (⟨0, .idle⟩, []) := by decide

theorem replacement_invalidates : run ⟨0, .idle⟩
    [.host message, .confirm message, .host [], .execute] = (⟨1, .idle⟩, []) := by decide

theorem mismatched_display : run ⟨0, .idle⟩
    [.host message, .confirm (List.replicate 36 43), .execute] = (⟨0, .idle⟩, []) := by decide

def offByOne (state : State) (event : Event) : State × Option Call :=
  match event, state.phase with
  | .confirm displayed, .shown packet =>
    if displayed = packet ∧ state.charged ≤ Profile.standard.limit then
      (⟨state.charged + 1, .reserved packet⟩, none)
    else (⟨state.charged, .idle⟩, none)
  | _, _ => advance state event

theorem rejects_extra_ticket : ¬ WithinLimit offByOne := by
  intro safe
  have bad := safe ⟨340000, .shown message⟩ (.confirm message) ⟨by decide, by decide⟩
  exact (by decide : ¬ 340001 ≤ 340000) bad

def MonotoneCharge (step : State → Event → State × Option Call) : Prop :=
  ∀ state event, Valid state → state.charged ≤ (step state event).1.charged

theorem charge_preserved : MonotoneCharge advance :=
  fun state event valid => (step_accounted state event valid).2.1

def rollback (state : State) (event : Event) : State × Option Call :=
  if event = .reset then (⟨0, .idle⟩, none) else advance state event

theorem rejects_rollback : ¬ MonotoneCharge rollback := by
  intro safe
  have bad := safe ⟨340000, .idle⟩ .reset ⟨by decide, trivial⟩
  exact (by decide : ¬ 340000 ≤ 0) bad

def SingleUse (step : State → Event → State × Option Call) : Prop :=
  ∀ state event, Valid state →
    floorTicket state + (step state event).2.toList.length ≤ floorTicket (step state event).1

theorem one_use : SingleUse advance :=
  fun state event valid => (step_accounted state event valid).2.2.1

def retry (state : State) (event : Event) : State × Option Call :=
  if event = .execute then (state, (advance state event).2) else advance state event

theorem rejects_retry : ¬ SingleUse retry := by
  intro safe
  have bad := safe ⟨1, .reserved message⟩ .execute ⟨by decide, by decide, by decide⟩
  exact (by decide : ¬ 0 + 1 ≤ 0) bad

def autoApprove (state : State) (event : Event) : State × Option Call :=
  match event with
  | .host packet => (state, some ⟨state.charged, packet⟩)
  | _ => advance state event

theorem rejects_host_approval : ¬ SingleUse autoApprove := by
  intro safe
  have bad := safe ⟨0, .idle⟩ (.host message) ⟨by decide, trivial⟩
  exact (by decide : ¬ 0 + 1 ≤ 0) bad

def chargedAutoApprove (state : State) (event : Event) : State × Option Call :=
  match event with
  | .host packet =>
    if state.charged < 340000 ∧ packet.length = 36 then
      (⟨state.charged + 1, .idle⟩, some ⟨state.charged + 1, packet⟩)
    else advance state event
  | _ => advance state event

theorem rejects_charged_auto_approval : ¬ ConfirmedOnly chargedAutoApprove := by
  intro safe
  have bad := safe 0 [] (.host message) ⟨1, message⟩ (by decide)
  cases bad.1

def testSeed : Seed := ⟨List.replicate 32 0, by decide⟩

def statusLeak (seed : Seed) (state : State) (events : List Event) : List (Option Bytes) :=
  some [seed.val.headD 0 % 2] :: wire seed state events

theorem rejects_status_leak : ¬ ExactSlots statusLeak := by
  intro safe
  have bad := (safe testSeed ⟨0, .idle⟩ []).1
  simp [statusLeak, wire] at bad

/-- A cancel reply replaces silence without adding a slot. -/
def cancelStatus (seed : Seed) (state : State) (events : List Event) : List (Option Bytes) :=
  match events with
  | .cancel :: rest => some [seed.val.headD 0 % 2] :: wire seed (advance state .cancel).1 rest
  | _ => wire seed state events

theorem rejects_cancel_status : ¬ ExactSlots cancelStatus := by
  intro safe
  have bad := (safe testSeed ⟨0, .idle⟩ [.cancel]).2 [] .cancel [] rfl
  cases bad

/-- E5: an unarmed execute flushes a signature-sized buffer containing SK.prf. -/
def stalePrf (seed : Seed) (state : State) (events : List Event) : List (Option Bytes) :=
  match events, state.phase with
  | .execute :: rest, .idle =>
    let prf := (keygen seed.val Profile.standard.b).2.prf
    some (prf ++ List.replicate (SIG - 32) 0) :: wire seed state rest
  | _, _ => wire seed state events

theorem rejects_stale_prf : ¬ ExactSlots stalePrf := by
  intro safe
  have bad := (safe testSeed ⟨0, .idle⟩ [.execute]).2 [] .execute [] rfl
  cases bad

end LeanKey.Protocol.Tests
