import LeanKey.Protocol
import Spec.Correct
import Spec.Framing

namespace LeanKey.Protocol

def floorTicket (state : State) : Nat :=
  match state.phase with
  | .reserved _ => state.charged - 1
  | _ => state.charged

def Valid (state : State) : Prop :=
  state.charged ≤ 340000 ∧ match state.phase with
    | .idle => True
    | .shown message => message.length = 36
    | .reserved message => message.length = 36 ∧ 0 < state.charged

theorem step_accounted (state : State) (event : Event) (valid : Valid state) :
    let (next, call) := advance state event
    Valid next ∧ state.charged ≤ next.charged ∧
    floorTicket state + call.toList.length ≤ floorTicket next ∧
    ∀ record ∈ call.toList, floorTicket state < record.ticket ∧
      record.ticket ≤ floorTicket next ∧ record.message.length = 36 := by
  rcases state with ⟨count, phase⟩
  cases event with
  | host packet =>
    by_cases size : packet.length = 36 <;> cases phase <;>
      simp_all [advance, parseRequest, MSG_LEN, Valid, floorTicket] <;> omega
  | confirm displayed =>
    cases phase with
    | shown message =>
      simp [Valid] at valid
      by_cases accept : displayed = message ∧ count < 340000 <;>
        simp [advance, Profile.limit, accept, Valid, floorTicket] <;> (try apply And.intro) <;> omega
    | _ => simp_all [advance, Valid, floorTicket] <;> omega
  | _ => cases phase <;> simp_all [advance, Valid, floorTicket] <;> (try apply And.intro) <;> omega

private theorem components {α β : Type} (pair : α × β) : ∃ left right, pair = (left, right) :=
  ⟨pair.1, pair.2, rfl⟩

theorem life_accounted (state : State) (events : List Event) (valid : Valid state) :
    let (last, calls) := run state events
    Valid last ∧ state.charged ≤ last.charged ∧
    floorTicket state + calls.length ≤ floorTicket last ∧
    (∀ record ∈ calls, floorTicket state < record.ticket ∧ record.ticket ≤ last.charged ∧
      record.message.length = 36) ∧ calls.Pairwise (fun left right => left.ticket < right.ticket) := by
  induction events generalizing state with
  | nil => simp [run, valid]
  | cons event rest ih =>
    obtain ⟨next, call, step⟩ := components (advance state event)
    have one := step_accounted state event valid
    rw [step] at one
    obtain ⟨preserved, mono, credit, ticket⟩ := one
    obtain ⟨last, calls, tailEq⟩ := components (run next rest)
    have tail := ih next preserved
    rw [tailEq] at tail
    obtain ⟨ok, growth, bound, range, sorted⟩ := tail
    have below : floorTicket next ≤ next.charged := by unfold floorTicket; split <;> omega
    simp only [run, step, tailEq, List.length_append, List.mem_append, List.pairwise_append]
    refine ⟨ok, by omega, by omega, ?_, ?_, sorted, ?_⟩
    · intro record member
      rcases member with head | later
      · obtain ⟨lower, upper, size⟩ := ticket record head
        exact ⟨lower, by omega, size⟩
      · obtain ⟨lower, upper, size⟩ := range record later
        exact ⟨by omega, upper, size⟩
    · cases call <;> simp
    · intro first head second later
      exact Nat.lt_of_le_of_lt (ticket first head).2.1 (range second later).1

theorem authorized_only (state : State) (events : List Event) (first second : Seed)
    (agree : ∀ record ∈ (run state events).2, answer first record = answer second record) :
    wire first state events = wire second state events := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih =>
    cases step : advance state event with
    | mk next call =>
      cases call <;> simp [run, wire, step] at agree ⊢
      · exact ih next agree
      · exact ⟨agree.1, ih next agree.2⟩

def History (past : List Event) (phase : Phase) : Prop :=
  match phase with
  | .idle => True
  | .shown message => ∃ before, past = before ++ [.host message]
  | .reserved message => ∃ before, past = before ++ [.host message, .confirm message]

theorem history_step (past : List Event) (state : State) (event : Event)
    (prior : History past state.phase) :
    History (past ++ [event]) (advance state event).1.phase := by
  rcases state with ⟨count, phase⟩
  cases event with
  | host packet =>
    by_cases size : packet.length = MSG_LEN <;> simp [advance, parseRequest, size, History]
  | confirm displayed =>
    cases phase with
    | shown message =>
      by_cases accept : displayed = message ∧ count < Profile.standard.limit
      · obtain ⟨before, eq⟩ := prior
        simp [advance, accept, History, eq]
      · simp [advance, accept, History]
    | _ => trivial
  | _ => cases phase <;> trivial

abbrev Transition := State → Event → State × Option Call

def WithinLimit (step : Transition) : Prop :=
  ∀ state event, Valid state → (step state event).1.charged ≤ 340000

theorem within_limit : WithinLimit advance :=
  fun state event valid => (step_accounted state event valid).1.1

def afterEvents (step : Transition) (start : State) (events : List Event) : State :=
  events.foldl (fun state event => (step state event).1) start

def ConfirmedOnly (step : Transition) : Prop :=
  ∀ charged past event record,
    (step (afterEvents step ⟨charged, .idle⟩ past) event).2 = some record →
    event = .execute ∧ ∃ before, past = before ++ [.host record.message, .confirm record.message]

theorem history_after (state : State) (past events : List Event) (prior : History past state.phase) :
    History (past ++ events) (afterEvents advance state events).phase := by
  induction events generalizing state past with
  | nil => simpa [afterEvents] using prior
  | cons event rest ih =>
    simpa [afterEvents] using ih (advance state event).1 (past ++ [event])
      (history_step past state event prior)

theorem confirmed_only : ConfirmedOnly advance := by
  intro charged past event record issued
  have history : History past (afterEvents advance ⟨charged, .idle⟩ past).phase := by
    exact history_after ⟨charged, .idle⟩ [] past (by trivial)
  generalize afterEvents advance ⟨charged, .idle⟩ past = current at history issued
  rcases current with ⟨count, phase⟩
  cases event <;> cases phase <;> simp [advance] at issued
  all_goals try split at issued <;> simp_all
  subst record
  exact ⟨rfl, history⟩

theorem call_history (past events : List Event) (state : State) (prior : History past state.phase)
    (record : Call) (member : record ∈ (run state events).2) :
    ∃ before after, past ++ events = before ++
      [.host record.message, .confirm record.message, .execute] ++ after := by
  induction events generalizing state past with
  | nil => simp [run] at member
  | cons event rest ih =>
    simp only [run, List.mem_append, Option.mem_toList] at member
    rcases member with head | later
    · rcases state with ⟨count, phase⟩
      cases event <;> cases phase <;> simp [advance] at head
      all_goals try split at head <;> simp_all
      obtain ⟨before, eq⟩ := prior
      subst record
      exact ⟨before, rest, by simp [eq]⟩
    · simpa using ih (past ++ [event]) (advance state event).1
        (history_step past state event prior) later

theorem releases (seed : Seed) (state : State) (events : List Event) (sig : Bytes) :
    some sig ∈ wire seed state events ↔
      ∃ record ∈ (run state events).2, answer seed record = some sig := by
  induction events generalizing state with
  | nil => simp [wire, run]
  | cons event rest ih =>
    cases step : advance state event with
    | mk next call =>
      cases call <;> simp [run, wire, step, ih, or_and_right, exists_or, eq_comm]

theorem signed_only (seed : Seed) (charged : Nat) (events : List Event) (sig : Bytes)
    (emitted : some sig ∈ wire seed ⟨charged, .idle⟩ events) :
    sig.length = 5646 ∧ ∃ before message after,
      events = before ++ [.host message, .confirm message, .execute] ++ after ∧
      sign (keygen seed.val 10).2 message = some sig ∧
      verify (keygen seed.val 10).1 message sig = true := by
  obtain ⟨record, member, output⟩ := (releases ..).mp emitted
  obtain ⟨before, after, history⟩ := call_history [] events ⟨charged, .idle⟩ (by trivial) record member
  unfold answer at output
  obtain ⟨bytes, signed, framed⟩ := Option.bind_eq_some_iff.mp output
  obtain ⟨size, rfl⟩ := (Spec.signature_exact bytes sig).mp framed
  exact ⟨size, before, record.message, after, history, signed,
    Spec.Correct.verify_sign seed.val 10 (by decide) _ _ signed⟩

theorem exact_replies (seed : Seed) (state : State) (events : List Event) :
    (wire seed state events).filterMap id = (run state events).2.filterMap (answer seed) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih =>
    cases step : advance state event with
    | mk next call =>
      cases call with
      | none => simp [wire, run, step, ih]
      | some record => cases result : answer seed record <;> simp [wire, run, step, result, ih]

theorem lifetime_limit (charged : Nat) (bound : charged ≤ 340000) (events : List Event) :
    let (last, calls) := run ⟨charged, .idle⟩ events
    charged + calls.length ≤ last.charged ∧ last.charged ≤ 340000 ∧
    calls.Pairwise (fun left right => left.ticket < right.ticket) := by
  have life := life_accounted ⟨charged, .idle⟩ events ⟨bound, trivial⟩
  obtain ⟨last, calls, eq⟩ := components (run ⟨charged, .idle⟩ events)
  rw [eq] at life ⊢
  obtain ⟨ok, _, credit, _, order⟩ := life
  have below : floorTicket last ≤ last.charged := by unfold floorTicket; split <;> omega
  exact ⟨Nat.le_trans credit below, ok.1, order⟩

def ExactSlots (send : Seed → State → List Event → List (Option Bytes)) : Prop :=
  ∀ seed state events, (send seed state events).length = events.length ∧
    ∀ past event rest, events = past ++ event :: rest →
      (send seed state events)[past.length]? =
        some ((advance (afterEvents advance state past) event).2.bind (answer seed))

theorem exact_slots : ExactSlots wire := by
  intro seed state events
  constructor
  · induction events generalizing state with
    | nil => rfl
    | cons event rest ih => simp [wire, ih]
  · intro past event rest eq
    subst events
    induction past generalizing state with
    | nil => simp [wire, afterEvents]
    | cons first past ih =>
      simp only [List.cons_append, List.length_cons, wire, List.getElem?_cons_succ]
      exact ih (advance state first).1

end LeanKey.Protocol
