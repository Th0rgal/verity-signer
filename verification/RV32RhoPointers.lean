import verification.RV32RhoLayout

set_option autoImplicit false

namespace LeanKey.Machine.RhoPointers

open LeanNative LeanNative.RV32Leaf RhoLayout

abbrev Lane := Fin 24

def lane (index : Lane) := (index.val + 1).toUInt32
def stride (index : Lane) := 8 * (lane index - 1)
def left (index : Lane) := ((lane index + 4) / 5) * 40
def right (index : Lane) := ((lane index + 1) / 5) * 40
def base (index : Lane) := Wipe.base + stride index
def prior (index : Lane) := base index - left index
def next (index : Lane) := base index - right index

def Live (index : Lane) (top : UInt32) (n : Nat) (live : Reg → UInt32) : Prop :=
  live 2 = top ∧ live 18 = lane index ∧ live 21 = stride index ∧ live 24 = Wipe.base ∧
  live 27 = (if 64 < n then next index else base index) ∧
  (n ≤ 48 → live 20 = right index) ∧ (n ≤ 87 → live 22 = -right index) ∧
  (n ≤ 49 → live 8 = if 23 < n then prior index else -left index) ∧
  (n ≤ 86 → live 9 = if 48 < n then next index else if 8 < n then prior index else left index)

def pointer (index : Lane) (n : Nat) :=
  if n < 8 then base index else if n < 48 then prior index else next index

def offset (index : Lane) (n : Nat) : UInt32 :=
  if n < 8 then 8 * lane index + n.toUInt32 else
  let column := if n < 48 then (lane index + 4) % 5 else (lane index + 1) % 5
  let row := if n < 48 then (n - 8) / 8 else (n - 48) / 8
  8 * (column + 5 * row.toUInt32) + (n % 8).toUInt32

set_option maxHeartbeats 8000000 in
theorem addresses : ∀ index : Lane, ∀ i : Fin 87, let n := i.val + 1
    pointer index n + off n = Wipe.base + offset index n ∧ offset index n < 200 := by
  decide +kernel

theorem top_eq (n : Nat) (live : Reg → UInt32) : before n live 2 = live 2 := by
  unfold before
  cases adjust n with
  | none => rfl
  | some kind => cases kind <;> rfl

private theorem ordinary {n : Nat} (a : n ≠ 8) (b : n ≠ 23) (c : n ≠ 48) (d : n ≠ 64) :
    adjust n = none := by unfold adjust; split <;> simp_all

theorem source {index : Lane} {top : UInt32} {n : Nat} {live : Reg → UInt32}
    (known : Live index top n live) (bound : n ≤ 87) :
    (State.mk (loadPC n) (before n live)).read (src n) = pointer index n := by
  obtain ⟨_, _, step, arena, ptr, twenty, twentyTwo, eight, nine⟩ := known
  by_cases a : n = 8
  · subst n; simp [before, adjust, src, pointer, State.read, prepared, RhoAdjust.regs, Wipe.called,
      step, arena, nine (by decide), prior, base, UInt32.add_comm]
  by_cases b : n = 23
  · subst n; simp [before, adjust, src, pointer, State.read, prepared, RhoAdjust.regs, Wipe.called,
      ptr, eight (by decide), prior, UInt32.sub_eq_add_neg, UInt32.add_comm]
  by_cases c : n = 48
  · subst n; simp [before, adjust, src, pointer, State.read, prepared, RhoAdjust.regs, Wipe.called,
      step, arena, twenty (by decide), next, base, UInt32.add_comm]
  by_cases d : n = 64
  · subst n; simp [before, adjust, src, pointer, State.read, prepared, RhoAdjust.regs, Wipe.called,
      ptr, twentyTwo (by decide), next, UInt32.sub_eq_add_neg]
  rw [before, ordinary a b c d]
  unfold src pointer
  split
  · simp [prepared, State.read, Wipe.called, ptr]
    repeat' first | rfl | split | omega
  split
  · have eq : n = 24 := by omega
    subst n; simp [prepared, State.read, Wipe.called, eight (by decide)]
  simp [prepared, State.read, Wipe.called, nine (by omega)]
  repeat' first | rfl | split | omega

private theorem stableTest {k n : Nat} (diff : n ≠ k) : (k < n + 1) = (k < n) := by
  apply propext
  constructor <;> intro bound <;> omega

theorem advance {index : Lane} {top : UInt32} {n : Nat} {live : Reg → UInt32}
    (known : Live index top n live) (value : UInt32) :
    Live index top (n + 1) (RhoFetch.regs (before n live) (dst n) value) := by
  obtain ⟨stack, current, step, arena, ptr, twenty, twentyTwo, eight, nine⟩ := known
  by_cases a : n = 8
  · subst n; simp [Live, before, adjust, dst, RhoFetch.regs, prepared, RhoAdjust.regs, Wipe.called,
      step, arena, nine (by decide), prior, base, UInt32.add_comm, stack, current, ptr,
      twenty (by decide), twentyTwo (by decide), eight (by decide)]
  by_cases b : n = 23
  · subst n; simp [Live, before, adjust, dst, RhoFetch.regs, prepared, RhoAdjust.regs, Wipe.called,
      step, arena, nine (by decide), prior, UInt32.sub_eq_add_neg, UInt32.add_comm, stack, current, ptr,
      twenty (by decide), twentyTwo (by decide), eight (by decide)]
  by_cases c : n = 48
  · subst n; simp [Live, before, adjust, dst, RhoFetch.regs, prepared, RhoAdjust.regs, Wipe.called,
      step, arena, next, base, UInt32.add_comm, stack, current, ptr, twenty (by decide),
      twentyTwo (by decide), eight (by decide)]
  by_cases d : n = 64
  · subst n; simp [Live, before, adjust, dst, RhoFetch.regs, prepared, RhoAdjust.regs, Wipe.called,
      step, arena, nine (by decide), next, UInt32.sub_eq_add_neg, stack, current, ptr, twentyTwo (by decide)]
  rw [before, ordinary a b c d]
  have stable : ∀ r : Reg, r = 2 ∨ r = 18 ∨ r = 21 ∨ r = 24 ∨ r = 27 → r ≠ dst n := by
    intro r valid
    unfold dst; split <;> rcases valid with rfl | rfl | rfl | rfl | rfl <;> decide
  have unchanged (r : Reg) (diff : r ≠ dst n) :
      RhoFetch.regs (prepared none (Wipe.called live (pc n + 12))) (dst n) value r =
        Wipe.called live (pc n + 12) r := by simp [RhoFetch.regs, diff, prepared]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [unchanged 2 (stable 2 (by decide))]; exact stack
  · rw [unchanged 18 (stable 18 (by decide))]; exact current
  · rw [unchanged 21 (stable 21 (by decide))]; exact step
  · rw [unchanged 24 (stable 24 (by decide))]; exact arena
  · rw [unchanged 27 (stable 27 (by decide))]
    simpa [Wipe.called, stableTest d] using ptr
  · intro small
    rw [unchanged 20 (by unfold dst; split <;> first | decide | omega)]
    exact twenty (by omega)
  · intro small
    rw [unchanged 22 (by unfold dst; split <;> first | decide | omega)]
    exact twentyTwo (by omega)
  · intro small
    rw [unchanged 8 (by unfold dst; split <;> first | decide | omega)]
    simpa [Wipe.called, stableTest b] using eight (by omega)
  · intro small
    rw [unchanged 9 (by unfold dst; split <;> first | decide | omega)]
    simpa [Wipe.called, stableTest c, stableTest a] using nine (by omega)

end LeanKey.Machine.RhoPointers

#print axioms LeanKey.Machine.RhoPointers.addresses
#print axioms LeanKey.Machine.RhoPointers.top_eq
#print axioms LeanKey.Machine.RhoPointers.source
#print axioms LeanKey.Machine.RhoPointers.advance
