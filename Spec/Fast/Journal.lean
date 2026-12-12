import LeanKey.Fast.Journal
import LeanKey.Params

namespace Spec.Fast.Journal

open LeanKey.Fast.Journal

theorem standard_limit : standardLimit.toNat = LeanKey.Profile.standard.limit := by decide

abbrev Slots := UInt32 × UInt32

def high (slots : Slots) := max slots.1.toNat slots.2.toNat

theorem recovery (slots : Slots) : (recover slots.1 slots.2).toNat = high slots := by
  unfold recover high
  simp only [UInt32.lt_iff_toNat_lt]
  split <;> omega

theorem decision (limit : UInt32) (slots : Slots) :
    (propose limit slots.1 slots.2).toNat =
      if high slots < limit.toNat then high slots + 1 else 0 := by
  simp only [propose, UInt32.lt_iff_toNat_lt, recovery]
  split
  · rw [UInt32.toNat_add, recovery]
    have := limit.toNat_lt
    simp at *
    omega
  · rfl

def writeSlot (slots : Slots) (ticket : UInt32) : Slots :=
  if target slots.1 slots.2 = 0 then (ticket, slots.2) else (slots.1, ticket)

theorem written (slots : Slots) (ticket : UInt32) :
    high (writeSlot slots ticket) = max (high slots) ticket.toNat := by
  simp only [writeSlot, target, UInt32.le_iff_toNat_le, high]
  split <;> simp <;> omega

def Atomic (limit : UInt32) (before after : Slots) : Prop :=
  after = before ∨ (propose limit before.1 before.2 ≠ 0 ∧
    after = writeSlot before (propose limit before.1 before.2))

def ack (limit : UInt32) (before after : Slots) :=
  acknowledge limit before.1 before.2 after.1 after.2

theorem exact_readback (limit : UInt32) (before after : Slots) :
    ack limit before after = if after = writeSlot before (propose limit before.1 before.2)
      then propose limit before.1 before.2 else 0 := by
  rcases after with ⟨left, right⟩
  simp only [ack, acknowledge, writeSlot]
  split <;> simp [Prod.mk.injEq]

theorem interrupted (limit : UInt32) (before after : Slots)
    (step : Atomic limit before after) :
    (after = before ∧ ack limit before after = 0) ∨
    (high after = high before + 1 ∧ high after ≤ limit.toNat ∧
      (ack limit before after).toNat = high after) := by
  have next := decision limit before
  rw [exact_readback]
  rcases step with rfl | ⟨nonzero, rfl⟩
  · left
    refine ⟨rfl, ?_⟩
    split
    · rename_i same
      have eq := congrArg high same
      rw [written] at eq
      apply UInt32.toNat_inj.mp
      simp only [UInt32.reduceToNat]
      split at next <;> omega
    · rfl
  · right
    rw [written]
    have positive : (propose limit before.1 before.2).toNat ≠ 0 :=
      fun eq => nonzero (UInt32.toNat_inj.mp eq)
    rw [ite_eq_left rfl]
    refine ⟨?_, ?_, ?_⟩ <;> split at next <;> omega

inductive NoRollback (limit : UInt32) (start : Slots) : Slots → Prop where
  | now : NoRollback limit start start
  | later {current next} : NoRollback limit start current → Atomic limit current next →
      NoRollback limit start next

theorem monotone {limit : UInt32} {start last : Slots} (trace : NoRollback limit start last) :
    high start ≤ high last := by
  induction trace with
  | now => exact Nat.le_refl _
  | later _ step prior =>
    rcases interrupted _ _ _ step with ⟨rfl, _⟩ | ⟨inc, _⟩ <;> omega

def NoReuse (next : UInt32 → UInt32 → UInt32 → UInt32) : Prop :=
  ∀ (limit : UInt32) (before committed later : Slots), Atomic limit before committed →
    ack limit before committed ≠ 0 → NoRollback limit committed later →
    next limit later.1 later.2 ≠ 0 →
    (ack limit before committed).toNat < (next limit later.1 later.2).toNat

theorem no_reuse : NoReuse propose := by
  intro limit before committed later step accepted trace issued
  have lower := monotone trace
  have next := decision limit later
  have nonzero : (propose limit later.1 later.2).toNat ≠ 0 :=
    fun eq => issued (UInt32.toNat_inj.mp eq)
  rcases interrupted _ _ _ step with ⟨_, rejected⟩ | ⟨_, _, saved⟩
  · contradiction
  · split at next <;> omega

theorem acknowledged_strict {limit : UInt32} {before committed later final : Slots}
    (first : Atomic limit before committed) (accepted : ack limit before committed ≠ 0)
    (trace : NoRollback limit committed later) (second : Atomic limit later final)
    (again : ack limit later final ≠ 0) :
    (ack limit before committed).toNat < (ack limit later final).toNat := by
  rcases interrupted _ _ _ first with ⟨_, rejected⟩ | ⟨_, _, saved⟩
  · contradiction
  rcases interrupted _ _ _ second with ⟨_, rejected⟩ | ⟨inc, _, issued⟩
  · contradiction
  have := monotone trace
  omega

end Spec.Fast.Journal
