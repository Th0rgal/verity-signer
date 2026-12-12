import verification.RV32SealRange

set_option autoImplicit false

namespace LeanKey.Machine.Memset

open LeanNative LeanNative.RV32Leaf SealRange
open RV32Memory (Writable)

def entry : UInt32 := 0x6007423a

def image : List UInt8 := [
  0xb7, 0x06, 0x00, 0x61, 0x93, 0x86, 0x06, 0x00, 0xb3, 0x06, 0xd5, 0x40,
  0x41, 0x67, 0x63, 0x6d, 0xd7, 0x00, 0x15, 0x8f, 0x63, 0x6a, 0xc7, 0x00,
  0xaa, 0x86, 0x11, 0xc6, 0x23, 0x80, 0xb6, 0x00, 0x7d, 0x16, 0x85, 0x06,
  0x65, 0xfe, 0x82, 0x80, 0x00, 0x00]

def Unchanged (before after : Regs) : Prop :=
  ∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → after r = before r

private def Inv (initial : Regs) (i : Nat) (regs : Regs) : Prop :=
  regs 12 = UInt32.ofNat (200 - i) ∧ regs 13 = addr i ∧ Unchanged initial regs

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| rw [RV32Memory.reg_next $inst (by
    change fetchInst _ $pc = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)])

private theorem setup {fetch : Fetch} (loaded : Loaded fetch entry image) (allowed : Writable)
    (regs : Regs) (data : RV32Memory.Bytes) (base : regs 10 = Wipe.base) (length : regs 12 = 200) :
    ∃ next, RV32Memory.run fetch allowed 9 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60074256, next⟩, data⟩ ∧ Inv regs 0 next := by
  simp only [Loaded, entry, image, UInt32.reduceAdd] at loaded
  consume 0x6007423a (.immediate 13 0 0x61000000) using loaded
  consume 0x6007423e (.immediate 13 13 0) using loaded
  consume 0x60074242 (.alu .sub 13 10 13) using loaded
  consume 0x60074246 (.li 14 65536) using loaded
  consume 0x60074248 (.branch true 14 13 26) using loaded
  simp [execute, State.read, State.write, Op.eval, base, Wipe.base, entry]
  consume 0x6007424c (.compact .sub 14 14 13) using loaded
  consume 0x6007424e (.branch true 14 12 20) using loaded
  simp [execute, State.read, State.write, Op.eval, length]
  consume 0x60074252 (.compact .add 13 0 10) using loaded
  consume 0x60074254 (.equality true true 12 0 12) using loaded
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, length, base, Inv, addr]
  intro r h₁ h₂ h₃
  simp [h₂, h₃]

private theorem iteration {fetch : Fetch} (loaded : Loaded fetch entry image) (allowed : Writable)
    (permits : Wipe.Permits allowed) (initial : Regs) (zero : initial 11 = 0) :
    Iteration fetch allowed 0x60074256 0x60074260 4 200 (Inv initial) := by
  intro i regs data inside ready
  obtain ⟨count, cursor, stable⟩ := ready
  have fill := (stable 11 (by decide) (by decide) (by decide)).trans zero
  have dec : regs 12 + 0xffffffff = UInt32.ofNat (200 - (i + 1)) := by
    have split : 200 - i = (200 - (i + 1)) + 1 := by omega
    rw [count, split, UInt32.ofNat_add, UInt32.add_assoc]
    simp
  have last : UInt32.ofNat (200 - (i + 1)) = 0 ↔ i + 1 = 200 := by
    rw [← UInt32.toNat_inj, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    change 200 - (i + 1) = 0 ↔ _
    rw [Nat.sub_eq_zero_iff_le]
    exact ⟨fun h => Nat.le_antisymm inside h, fun h => Nat.le_of_eq h.symm⟩
  have inc : regs 13 + 1 = addr (i + 1) := by
    rw [cursor, addr, addr, UInt32.ofNat_add, UInt32.add_assoc]; rfl
  simp only [Loaded, entry, image, UInt32.reduceAdd] at loaded
  rw [RV32Memory.store_next ⟨13, 11, 0⟩]
  case notReg =>
    change fetchInst _ 0x60074256 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl
  case decoded =>
    change RV32Memory.storeAt _ 0x60074256 = _
    simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, loaded]; rfl
  case permitted =>
    simpa [RV32Memory.Store.address, State.read, cursor] using permitted permits (by omega : i < 65536)
  consume 0x6007425a (.addi 12 0xffffffff) using loaded
  consume 0x6007425c (.addi 13 1) using loaded
  consume 0x6007425e (.equality true false 12 0 0xfffffff8) using loaded
  let next : Regs := fun r => if r = 13 then addr (i + 1) else
    if r = 12 then UInt32.ofNat (200 - (i + 1)) else regs r
  refine ⟨next, ?_, ⟨by simp [next], by simp [next], ?_⟩, ?_⟩
  · simp [RV32Memory.run, execute, State.write, State.read, RV32Memory.write,
      RV32Memory.Store.address, fill, dec, cursor, next]
    constructor
    · simp at last
      by_cases end_ : i = 199
      · simp [end_]
      · rw [ite_eq_right (mt last.mp end_), ite_eq_right end_]; rfl
    · funext r
      by_cases a : r = 13
      · subst r
        simpa [cursor] using inc
      · by_cases b : r = 12 <;> simp [a, b]
  · intro r a b c
    simpa [next, a, b] using stable r a b c
  · intro r member
    have a : r ≠ 12 := by intro h; subst r; revert member; decide
    have b : r ≠ 13 := by intro h; subst r; revert member; decide
    simp [next, a, b]

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image) (allowed : Writable)
    (permits : Wipe.Permits allowed) (regs : Regs) (data : RV32Memory.Bytes)
    (base : regs 10 = Wipe.base) (zero : regs 11 = 0) (length : regs 12 = 200) :
    ∃ final, RV32Memory.run fetch allowed 810 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, final⟩, erase data 0 200⟩ ∧ Unchanged regs final := by
  obtain ⟨first, started, ready⟩ := setup loaded allowed regs data base length
  obtain ⟨final, ran, done_, _⟩ := loop (iteration loaded allowed permits regs zero)
    (by decide) 199 0 rfl first data ready
  obtain ⟨_, _, stable⟩ := done_
  have prefixRun := (RV32Memory.run_append started 800).trans ran
  refine ⟨final, ?_, stable⟩
  rw [RV32Memory.run_append prefixRun 1]
  simp only [Loaded, entry, image, UInt32.reduceAdd] at loaded
  consume 0x60074260 (.jr 1) using loaded
  simp [RV32Memory.run, execute, State.read, stable 1 (by decide) (by decide) (by decide)]

end LeanKey.Machine.Memset

#print axioms LeanKey.Machine.Memset.run
