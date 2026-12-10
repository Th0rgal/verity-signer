/-
  Spec.Lifecycle: the wallet over a whole life of provisioning, requests and resets.

  A reset can strike after the durable reservation and before the signature leaves: the
  reservation stays consumed. The durable store is assumed to return the last value written (no
  rollback of the flash to an older image); that assumption is part of the trusted base.
-/

import Spec.Wallet

namespace LeanKey.Spec

open LeanKey

/-- What can happen to the device. -/
inductive Event where
  /-- Provision a key under a profile. Refused once a key is provisioned. -/
  | provision (p : Profile)
  /-- A request that runs to its end. -/
  | request (req : Request)
  /-- A request cut by a reset after phase one: no answer leaves the device. -/
  | reset (req : Request)
  deriving DecidableEq

/-- The wallet a provisioning sets up: a fresh budget under the chosen profile. -/
def provisioned (p : Profile) : Wallet := { provisioned := true, profile := p, used := 0, reserved := 0 }

/-- One event. Only a request that runs to its end answers. -/
def eventStep (signer : Nat → Bytes → Option Bytes) (w : Wallet) : Event → Wallet × Option Outcome
  | .provision p => if w.provisioned then (w, none) else (provisioned p, none)
  | .request req => let (w', out) := walletStep w req signer; (w', some out)
  | .reset req => ((reserve w req).1, none)

/-- A life: the final state and the answers, in order. -/
def life (signer : Nat → Bytes → Option Bytes) : Wallet → List Event → Wallet × List Outcome
  | w, [] => (w, [])
  | w, e :: es =>
      let (w₁, out) := eventStep signer w e
      let (w₂, outs) := life signer w₁ es
      (w₂, out.toList ++ outs)

/-- Two outcomes are ordered when two signatures carry increasing counter values. -/
def CounterOrder (o₁ o₂ : Outcome) : Prop :=
  ∀ c₁ s₁ c₂ s₂, o₁ = .signed c₁ s₁ → o₂ = .signed c₂ s₂ → c₁ < c₂

/-- Phase one alone keeps the profile and the flag, and adds at most one reservation inside the
    limit. -/
theorem reserve_frame (w : Wallet) (req : Request) (hb : w.budget ≤ w.profile.limit) :
    (reserve w req).1.profile = w.profile ∧ (reserve w req).1.provisioned = w.provisioned ∧
    (reserve w req).1.used = w.used ∧ w.reserved ≤ (reserve w req).1.reserved ∧
    (reserve w req).1.budget ≤ w.profile.limit := by
  unfold reserve
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _, hb⟩
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _, hb⟩
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _, hb⟩
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _, hb⟩
  · rename_i h
    refine ⟨rfl, rfl, rfl, Nat.le_succ _, ?_⟩
    simp only [Wallet.budget] at h hb ⊢
    omega

/-- The invariant of a life of a provisioned wallet: the profile and the key never change, the
    budget never decreases and never passes the limit, every signature carries a counter value
    above the starting budget and inside the final one, and the counter values increase. -/
def LifeSpec (w w' : Wallet) (outs : List Outcome) : Prop :=
  w'.profile = w.profile ∧ w'.provisioned = true ∧ w.budget ≤ w'.budget ∧
  w'.budget ≤ w'.profile.limit ∧
  (∀ out ∈ outs, ∀ c s, out = .signed c s → w.budget < c ∧ c ≤ w'.budget) ∧
  List.Pairwise CounterOrder outs

/-- One event of a provisioned wallet inside its budget. -/
theorem eventStep_frame (signer : Nat → Bytes → Option Bytes) (w : Wallet) (e : Event)
    (hp : w.provisioned = true) (hb : w.budget ≤ w.profile.limit) :
    let (w', out) := eventStep signer w e
    w'.profile = w.profile ∧ w'.provisioned = true ∧ w.budget ≤ w'.budget ∧
    w'.budget ≤ w'.profile.limit ∧
    (∀ c s, out = some (.signed c s) → c = w.budget + 1 ∧ c ≤ w'.budget) := by
  cases e with
  | provision p =>
    have h : eventStep signer w (.provision p) = (w, none) := by
      simp only [eventStep]; split
      · rfl
      · rename_i h; exact absurd hp h
    rw [h]
    exact ⟨rfl, hp, Nat.le_refl _, hb, fun _ _ h => nomatch h⟩
  | request req =>
    have hf := walletStep_frame signer w req hb
    have hs := walletStep_spec signer w req hb
    simp only [eventStep]
    cases h : walletStep w req signer with
    | mk w' out =>
      simp only [h] at hf hs
      rcases hf with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2.trans hp, h3, h1 ▸ h4, ?_⟩
      intro c s hcs
      obtain ⟨-, -, -, -, hc, rfl, -⟩ := hs.1 c s (Option.some.inj hcs)
      refine ⟨hc, ?_⟩
      simp only [Wallet.budget] at hc ⊢
      omega
  | reset req =>
    have hr := reserve_frame w req hb
    rcases hr with ⟨h1, h2, h3, h4, h5⟩
    simp only [eventStep]
    refine ⟨h1, h2.trans hp, ?_, h1 ▸ h5, fun _ _ h => nomatch h⟩
    simp only [Wallet.budget, h3]
    omega

theorem life_spec (signer : Nat → Bytes → Option Bytes) :
    ∀ (es : List Event) (w : Wallet), w.provisioned = true → w.budget ≤ w.profile.limit →
      LifeSpec w (life signer w es).1 (life signer w es).2
  | [], w, hp, hb => by
      show LifeSpec w w []
      exact ⟨rfl, hp, Nat.le_refl _, hb, (fun _ h => nomatch h), List.Pairwise.nil⟩
  | e :: es, w, hp, hb => by
      have hs := eventStep_frame signer w e hp hb
      cases hstep : eventStep signer w e with
      | mk w₁ out =>
        simp only [hstep] at hs
        rcases hs with ⟨hprof, hprov, hmono, hbound, hsigned⟩
        have ih := life_spec signer es w₁ hprov hbound
        simp only [life, hstep]
        rcases ih with ⟨hprof', hprov', hmono', hbound', hmem', hpair'⟩
        refine ⟨hprof'.trans hprof, hprov', Nat.le_trans hmono hmono', hbound', ?_, ?_⟩
        · intro o ho c s hcs
          rcases List.mem_append.mp ho with ho | ho
          · cases out with
            | none => nomatch ho
            | some o' =>
              simp only [Option.toList_some, List.mem_singleton] at ho
              subst ho
              obtain ⟨h1, h2⟩ := hsigned c s (by rw [hcs])
              exact ⟨by omega, by omega⟩
          · obtain ⟨h1, h2⟩ := hmem' o ho c s hcs
            exact ⟨by omega, by omega⟩
        · refine List.pairwise_append.mpr ⟨?_, hpair', ?_⟩
          · cases out
            · exact List.Pairwise.nil
            · exact List.pairwise_singleton _ _
          · intro o₁ h₁ o₂ h₂ c₁ s₁ c₂ s₂ e₁ e₂
            cases out with
            | none => nomatch h₁
            | some o' =>
              simp only [Option.toList_some, List.mem_singleton] at h₁
              subst h₁
              obtain ⟨-, h1⟩ := hsigned c₁ s₁ (by rw [e₁])
              obtain ⟨h3, -⟩ := hmem' o₂ h₂ c₂ s₂ e₂
              exact Nat.lt_of_le_of_lt h1 h3

/-- What a reset and a provisioning must do: a reset after an admitted reservation consumes the
    reserved counter value and answers nothing; provisioning sets up a fresh budget exactly once. -/
def LifecycleSpec
    (ev : (Nat → Bytes → Option Bytes) → Wallet → Event → Wallet × Option Outcome) : Prop :=
  (∀ signer w req c, (reserve w req).2 = .reserved c →
    (ev signer w (.reset req)).1 = { w with reserved := w.reserved + 1 } ∧
      (ev signer w (.reset req)).2 = none) ∧
  (∀ signer w p, w.provisioned = true → ev signer w (.provision p) = (w, none)) ∧
  (∀ signer w p, w.provisioned = false → ev signer w (.provision p) = (provisioned p, none))

theorem reserve_reserved {w : Wallet} {req : Request} {c : Nat}
    (hr : (reserve w req).2 = .reserved c) : (reserve w req).1 = { w with reserved := w.reserved + 1 } := by
  unfold reserve at hr ⊢
  split at hr
  · nomatch hr
  rename_i h1
  split at hr
  · nomatch hr
  rename_i h2
  split at hr
  · nomatch hr
  rename_i h3
  split at hr
  · nomatch hr
  rename_i h4
  rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2),
    ite_eq_right_iff.mpr (fun h => absurd h h3), ite_eq_right_iff.mpr (fun h => absurd h h4)]

theorem lifecycle_spec : LifecycleSpec eventStep :=
  ⟨fun _ _ _ _ hr => ⟨reserve_reserved hr, rfl⟩,
   fun _ w _ hp => by simp [eventStep, hp],
   fun _ w _ hp => by simp [eventStep, hp]⟩

end LeanKey.Spec
