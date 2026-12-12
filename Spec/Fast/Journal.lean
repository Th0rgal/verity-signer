import LeanKey.Fast.Journal
import LeanKey.Params

namespace Spec.Fast.Journal

open LeanKey.Fast.Journal

theorem standard_limit : standardLimit.toNat = LeanKey.Profile.standard.limit := by decide

theorem decode_exact (slot header limit key0 key1 key2 key3 ticket check value : UInt32) :
    (decodeDemo slot header limit key0 key1 key2 key3 ticket check = value ∧ value ≤ 340000) ↔
    (slot < 2 ∧ value ≤ 340000 ∧ header = 0x4c4b1a00 + slot ∧ limit = 340000 ∧
      key0 = 0xe32e9144 ∧ key1 = 0xb13743d2 ∧ key2 = 0x724a6a5f ∧ key3 = 0x0a66a7f5 ∧
      ticket = value ∧ check = value ^^^ 0xffffffff) := by
  unfold decodeDemo
  split
  · rename_i valid
    constructor
    · rintro ⟨rfl, _⟩
      obtain ⟨small, bound, tag, budget, first, second, third, fourth, inverse⟩ := valid
      exact ⟨small, bound, tag, budget, first, second, third, fourth, rfl, inverse⟩
    · rintro ⟨_, bound, _, _, _, _, _, _, same, _⟩; exact ⟨same, bound⟩
  · rename_i invalid
    constructor
    · rintro ⟨rfl, bound⟩; contradiction
    · rintro ⟨small, bound, tag, budget, first, second, third, fourth, rfl, inverse⟩
      exact False.elim (invalid ⟨small, bound, tag, budget, first, second, third, fourth, inverse⟩)

theorem demo_roundtrip (slot ticket : UInt32) (small : slot < 2) (bound : ticket ≤ standardLimit) :
    let word := demoWord slot ticket
    decodeDemo slot (word 0) (word 1) (word 2) (word 3) (word 4) (word 5) (word 6) (word 7) = ticket := by
  exact ((decode_exact ..).mpr ⟨small, bound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1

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

def Valid (slots : Slots) : Prop :=
  high slots ≤ 340000 ∧ ((slots.1.toNat = 0 ∧ slots.2.toNat = 0) ∨
    slots.1.toNat + 1 = slots.2.toNat ∨ slots.2.toNat + 1 = slots.1.toNat)

theorem coherent_iff (slots : Slots) : coherent slots.1 slots.2 = true ↔ Valid slots := by
  simp only [coherent, Valid, high, standardLimit, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, UInt32.le_iff_toNat_le, ← UInt32.toNat_inj,
    UInt32.toNat_add, UInt32.reduceToNat]
  constructor
  · rintro ⟨⟨low, high⟩, cases⟩
    rw [Nat.mod_eq_of_lt (by omega : slots.1.toNat + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : slots.2.toNat + 1 < 2 ^ 32)] at cases
    exact ⟨by omega, or_assoc.mp cases⟩
  · rintro ⟨bound, cases⟩
    rw [Nat.mod_eq_of_lt (by omega : slots.1.toNat + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : slots.2.toNat + 1 < 2 ^ 32)]
    exact ⟨by constructor <;> omega, or_assoc.mpr cases⟩

def PeerIntact (before after : Slots) : Prop :=
  if target before.1 before.2 = 0 then after.2 = before.2 else after.1 = before.1

theorem torn_write {before after : Slots} (start : Valid before) (room : high before < 340000)
    (peer : PeerIntact before after) (accepted : coherent after.1 after.2 = true) :
    Atomic standardLimit before after := by
  have finish := (coherent_iff after).mp accepted
  have next := decision standardLimit before
  rw [ite_eq_left (show high before < standardLimit.toNat from room)] at next
  simp only [Valid, high] at start finish next
  by_cases order : before.1.toNat ≤ before.2.toNat <;>
    simp [PeerIntact, Atomic, writeSlot, target, UInt32.le_iff_toNat_le, order,
      Prod.ext_iff, ← UInt32.toNat_inj] at peer ⊢
  · by_cases same : after.1.toNat = before.1.toNat
    · exact .inl ⟨same, peer⟩
    · exact .inr ⟨by omega, by omega, peer⟩
  · by_cases same : after.2.toNat = before.2.toNat
    · exact .inl ⟨peer, same⟩
    · exact .inr ⟨by omega, peer, by omega⟩

theorem valid_commit {before : Slots} (room : high before < 340000) :
    Valid (writeSlot before (propose standardLimit before.1 before.2)) := by
  have next := decision standardLimit before
  rw [ite_eq_left (show high before < standardLimit.toNat from room)] at next
  simp only [Valid, writeSlot, target, UInt32.le_iff_toNat_le, high] at room next ⊢
  split <;> simp <;> refine ⟨by omega, .inr ?_⟩
  · right; omega
  · left; omega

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
