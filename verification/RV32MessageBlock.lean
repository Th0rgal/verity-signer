import verification.RV32BoxCall
import verification.RV32Admission
import verification.RV32FinishFrame
import verification.RV32Ticket

set_option autoImplicit false

namespace LeanKey.Machine.Message

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x60073ac2
def header : List UInt8 := [0xb6, 0x89, 0x3a, 0x89, 0x37, 0x05, 0x00, 0x61, 0x93, 0x04, 0x05, 0x00]
def reject : UInt32 := 0x60073f40

def start (index : Nat) : UInt32 :=
  if index = 36 then 0x60073ebe else
  if index = 0 then 0x60073ace else
  0x60073aea + UInt32.ofNat ((index - 1) / 2 * 56 + (index - 1) % 2 * 32)

def upper (index : Nat) : UInt32 := if index < 14 then 0xfffef000 else 0xfffee000
def lower (index : Nat) := Wipe.boxPC - (start index + 4 + upper index)
def loadPC (index : Nat) := start (index + 1) - 12
def source (index : Nat) : Reg := if index = 0 then 9 else if index = 35 then 10 else 8
def expected (index : Nat) := (UInt8.ofNat (160 + index)).toUInt32
def offset (index : Nat) := UInt32.ofNat (500 + index)

def Prep (fetch : Fetch) (index : Nat) (pc target : UInt32) : Prop :=
  if index = 0 then
    fetchInst fetch pc = some (.equality false false 8 9 1124) ∧ pc + 4 = target
  else if index = 35 then
    fetchInst fetch pc = some (.immediate 10 0 Wipe.base) ∧ pc + 4 = target
  else if index % 2 = 1 then
    fetchInst fetch pc = some (.immediate 10 0 Wipe.base) ∧
    fetchInst fetch (pc + 4) = some (.immediate 8 10 0) ∧ pc + 4 + 4 = target
  else pc = target

instance (fetch : Fetch) (index : Nat) (pc target : UInt32) : Decidable (Prep fetch index pc target) := by
  unfold Prep; infer_instance

def Code (fetch : Fetch) (index : Nat) : Prop :=
  BoxCall.Code fetch (start index) (upper index) (lower index) ∧
  Prep fetch index (start index + 12) (loadPC index) ∧
  fetchInst fetch (loadPC index) = none ∧ RV32Memory.storeAt fetch (loadPC index) = none ∧
  RV32Memory.stackAt fetch (loadPC index) = none ∧
  RV32Memory.loadAt fetch (loadPC index) = some ⟨source index, 10, offset index⟩ ∧
  fetchInst fetch (loadPC index + 4) = some (.immediate 11 0 (expected index)) ∧
  fetchInst fetch (loadPC index + 4 + 4) = some (.equality false false 10 11 (reject - (loadPC index + 4 + 4)))

instance (fetch : Fetch) (index : Nat) : Decidable (Code fetch index) := by
  unfold Code; infer_instance

structure Layout (fetch : Fetch) : Prop where
  frame : Frame.Layout fetch
  push : Loaded fetch Frame.finishPC FinishFrame.header
  scalar : Loaded fetch Admission.entry Admission.image
  setup : Loaded fetch entry header
  comparisons : ∀ index : Fin 36, Code fetch index.val
  ticket : Loaded fetch Ticket.entry Ticket.image

abbrev Regs := Reg → UInt32

def Kept (before after : Regs) : Prop :=
  ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 20 ≤ reg ∧ reg ≤ 27 → after reg = before reg

theorem Kept.trans {a b c : Regs} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  fun reg h => (bc reg h).trans (ab reg h)

theorem kept_of_cases (before after : Regs)
    (same : ∀ reg ∈ ([3, 4, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
      after reg = before reg) : Kept before after := by
  intro reg h
  apply same
  simp only [List.mem_cons, List.not_mem_nil]
  simp only [Fin.ext_iff, Fin.le_def] at h ⊢
  omega

macro "proveKept" : tactic =>
  `(tactic| (apply kept_of_cases
             intro reg h
             simp only [List.mem_cons, List.not_mem_nil] at h
             repeat' first | apply Or.elim h <;> clear h <;> intro h
             all_goals first | subst reg; rfl | contradiction))

def Ready (regs : Regs) (stack charged ticket : UInt32) : Prop :=
  regs 8 = Wipe.base ∧ regs 9 = Wipe.base ∧ regs 2 = stack ∧ regs 19 = charged ∧ regs 18 = ticket

theorem enter {fetch : Fetch} (loaded : Loaded fetch entry header) (regs : Regs) (ptr : regs 8 = Wipe.base) :
    ∃ final, run fetch 4 ⟨entry, regs⟩ = some ⟨start 0, final⟩ ∧ Ready final (regs 2) (regs 13) (regs 14) ∧ Kept regs final := by
  simp only [Loaded, entry, header, UInt32.reduceAdd] at loaded
  unfold entry
  rw [run_next (inst := .compact .add 19 0 13) (by
    change fetchInst fetch 0x60073ac2 = _; simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [run_next (inst := .compact .add 18 0 14) (by
    change fetchInst fetch 0x60073ac4 = _; simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [run_next (inst := .immediate 10 0 Wipe.base) (by
    change fetchInst fetch 0x60073ac6 = _; simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [run_next (inst := .immediate 9 10 0) (by
    change fetchInst fetch 0x60073aca = _; simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  refine ⟨_, rfl, ?_, by proveKept⟩
  simp [Ready, execute, State.read, State.write, Op.eval, ptr]

theorem prepare {fetch : Fetch} {index : Nat} {pc target stack charged ticket : UInt32}
    (code : Prep fetch index pc target) (regs : Regs) (ready : Ready regs stack charged ticket) :
    ∃ steps final, run fetch steps ⟨pc, regs⟩ = some ⟨target, final⟩ ∧
      Ready final stack charged ticket ∧ (State.mk target final).read (source index) = Wipe.base ∧
      Kept regs final := by
  obtain ⟨ptr, base, sp, high, ack⟩ := ready
  unfold Prep at code
  split at code
  · rename_i first
    obtain ⟨branch, rfl⟩ := code
    refine ⟨1, regs, ?_, ⟨ptr, base, sp, high, ack⟩, ?_, by proveKept⟩
    · rw [run_next branch]; simp [run, execute, State.read, ptr, base]
    · simp [source, first, State.read, base]
  rename_i later
  split at code
  · rename_i last
    obtain ⟨load, rfl⟩ := code
    refine ⟨1, ?_⟩
    rw [run_next load]
    refine ⟨_, rfl, ?_, ?_, by proveKept⟩
    all_goals simp [Ready, source, last, State.read, State.write, ptr, base, sp, high, ack]
  rename_i earlier
  split at code
  · obtain ⟨load, move, rfl⟩ := code
    refine ⟨2, ?_⟩
    rw [run_next load, run_next move]
    refine ⟨_, rfl, ?_, ?_, by proveKept⟩
    all_goals simp [Ready, source, later, earlier, execute, State.read, State.write, base, sp, high, ack]
  · subst target
    exact ⟨0, regs, rfl, ⟨ptr, base, sp, high, ack⟩, by simp [source, later, earlier, State.read, ptr], by proveKept⟩

end LeanKey.Machine.Message

#print axioms LeanKey.Machine.Message.enter
#print axioms LeanKey.Machine.Message.prepare
