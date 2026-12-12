import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.SealRange

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Bytes Writable put)

abbrev Regs := Reg → UInt32

def Kept (before after : Regs) : Prop :=
  ∀ reg : Reg, reg = 2 ∨ reg = 3 ∨ reg = 4 ∨ 21 ≤ reg ∧ reg ≤ 27 → after reg = before reg

theorem Kept.trans {before middle last : Regs} (first : Kept before middle) (second : Kept middle last) :
    Kept before last := fun reg member => (second reg member).trans (first reg member)

def addr (index : Nat) := Wipe.base + UInt32.ofNat index

theorem absolute (index : Nat) (bound : index ≤ 65536) : (addr index).toNat = 1627389952 + index := by
  rw [addr, UInt32.toNat_add, UInt32.toNat_ofNat']
  change (1627389952 + index % 4294967296) % 4294967296 = _
  rw [Nat.mod_eq_of_lt (by omega : index < 4294967296), Nat.mod_eq_of_lt (by omega)]

theorem permitted {allowed : Writable} (permits : Wipe.Permits allowed) {index : Nat}
    (inside : index < 65536) : allowed (addr index) = true := by
  apply permits
  · rw [UInt32.le_iff_toNat_le, absolute index (by omega)]
    exact Nat.le_add_right _ _
  · rw [UInt32.lt_iff_toNat_lt, absolute index (by omega)]
    change 1627389952 + index < 1627455488; omega

def erase (data : Bytes) (start stop : Nat) : Bytes := fun pos =>
  if 1627389952 + start ≤ pos.toNat ∧ pos.toNat < 1627389952 + stop then 0 else data pos

theorem prepend (data : Bytes) {index stop : Nat} (inside : index < stop) (bound : stop ≤ 65536) :
    erase (put data (addr index) 0) (index + 1) stop = erase data index stop := by
  funext pos
  simp only [erase, put, ← UInt32.toNat_inj, absolute index (by omega)]
  by_cases same : pos.toNat = 1627389952 + index
  · rw [ite_eq_right (fun h => Nat.not_succ_le_self _ (same ▸ h.1)), ite_eq_left same,
      ite_eq_left ⟨Nat.le_of_eq same.symm, same.symm ▸ Nat.add_lt_add_left inside 1627389952⟩]
  have equivalent : (1627389952 + (index + 1) ≤ pos.toNat ∧ pos.toNat < 1627389952 + stop) ↔
      (1627389952 + index ≤ pos.toNat ∧ pos.toNat < 1627389952 + stop) :=
    and_congr_left' ⟨fun h => Nat.le_of_succ_le h, fun h => Nat.lt_of_le_of_ne h (Ne.symm same)⟩
  simp only [equivalent, same, ↓reduceIte]

def Iteration (fetch : Fetch) (allowed : Writable) (pc exit : UInt32) (cost stop : Nat)
    (inv : Nat → Regs → Prop) : Prop :=
  ∀ index regs data, index < stop → inv index regs →
    ∃ next, RV32Memory.run fetch allowed cost ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if index + 1 = stop then exit else pc, next⟩, put data (addr index) 0⟩ ∧
      inv (index + 1) next ∧ Kept regs next

theorem loop {fetch : Fetch} {allowed : Writable} {pc exit : UInt32} {cost stop : Nat}
    {inv : Nat → Regs → Prop} (step : Iteration fetch allowed pc exit cost stop inv)
    (bound : stop ≤ 65536) (remaining index : Nat) (distance : index + (remaining + 1) = stop)
    (regs : Regs) (data : Bytes) (ready : inv index regs) :
    ∃ final, RV32Memory.run fetch allowed (cost * (remaining + 1)) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨exit, final⟩, erase data index stop⟩ ∧ inv stop final ∧ Kept regs final := by
  induction remaining generalizing index regs data
  all_goals
    have inside : index < stop := by omega
    obtain ⟨next, ran, updated, kept⟩ := step index regs data inside ready
    rw [← prepend data inside bound]
  case zero =>
    have last : index + 1 = stop := distance
    rw [ite_eq_left last] at ran
    rw [last] at updated
    have empty (memory : Bytes) : erase memory stop stop = memory := by
      funext pos; unfold erase; rw [ite_eq_right (fun h => Nat.not_lt_of_ge h.1 h.2)]
    rw [last, empty, Nat.mul_one]
    exact ⟨next, ran, updated, kept⟩
  case succ count ih =>
    rw [ite_eq_right (by omega : index + 1 ≠ stop)] at ran
    obtain ⟨final, tail, done, stable⟩ := ih (index + 1) (by omega) next (put data (addr index) 0) updated
    rw [Nat.mul_succ cost (count + 1), Nat.add_comm]
    exact ⟨final, (RV32Memory.run_append ran _).trans tail, done, kept.trans stable⟩

end LeanKey.Machine.SealRange

#print axioms LeanKey.Machine.SealRange.loop
#print axioms LeanKey.Machine.SealRange.prepend
#print axioms LeanKey.Machine.SealRange.permitted
