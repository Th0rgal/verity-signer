import verification.RV32MessageBlock
import verification.RV32Complete
import Spec.Fast.Demo

set_option autoImplicit false

namespace LeanKey.Machine.Message

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable Load readByte)

def EqualAt (data : RV32Memory.Bytes) (index : Nat) : Prop :=
  data (Wipe.base + offset index) = UInt8.ofNat (160 + index)

instance (data : RV32Memory.Bytes) (index : Nat) : Decidable (EqualAt data index) := by
  unfold EqualAt; infer_instance

private theorem compareByte {fetch : Fetch} {index : Nat} {stack charged ticket pc : UInt32}
    (middle : Regs) (stable : Ready middle stack charged ticket)
    (data : RV32Memory.Bytes) (allowed : Writable) (permitted : allowed (Wipe.base + offset index) = true)
    (base : (State.mk pc middle).read (source index) = Wipe.base)
    (notReg : fetchInst fetch pc = none) (notStore : RV32Memory.storeAt fetch pc = none)
    (notStack : RV32Memory.stackAt fetch pc = none)
    (decoded : RV32Memory.loadAt fetch pc = some ⟨source index, 10, offset index⟩)
    (imm : fetchInst fetch (pc + 4) = some (.immediate 11 0 (expected index)))
    (branch : fetchInst fetch (pc + 4 + 4) = some (.equality false false 10 11 (reject - (pc + 4 + 4)))) :
    ∃ final, RV32Memory.run fetch allowed 3 ⟨⟨pc, middle⟩, data⟩ =
      some ⟨⟨if EqualAt data index then pc + 12 else reject, final⟩, data⟩ ∧
      Ready final stack charged ticket ∧ Kept middle final := by
  have access : allowed ((Load.mk (source index) 10 (offset index)).address ⟨pc, middle⟩) = true := by
    rw [Load.address, base]; exact permitted
  rw [RV32Memory.load_next ⟨source index, 10, offset index⟩]
  case notReg => exact notReg
  case notByte => exact notStore
  case notStack => exact notStack
  case decoded => exact decoded
  case permitted => exact access
  rw [RV32Memory.reg_next (.immediate 11 0 (expected index))]
  swap; · exact imm
  rw [RV32Memory.reg_next (.equality false false 10 11 (reject - (pc + 4 + 4)))]
  swap; · exact branch
  simp only [RV32Memory.run, readByte, Load.address, base, execute, Option.some.injEq,
    RV32Memory.Machine.mk.injEq, State.mk.injEq]
  obtain ⟨ptr, saved, sp, high, ack⟩ := stable
  have equal : (data (Wipe.base + offset index)).toUInt32 = expected index ↔ EqualAt data index :=
    UInt8.toUInt32_inj
  simp [State.read, State.write, Ready, equal, ptr, saved, sp, high, ack]
  split
  · simp only [UInt32.add_assoc, UInt32.reduceAdd, true_and, eq_self]
    proveKept
  · rw [UInt32.add_comm, UInt32.sub_add_cancel]
    exact ⟨rfl, by proveKept⟩

theorem block {fetch : Fetch} {index : Nat} {stack charged ticket : UInt32}
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (code : Code fetch index)
    (regs : Regs) (ready : Ready regs stack charged ticket) (data : RV32Memory.Bytes) (allowed : Writable)
    (permitted : allowed (Wipe.base + offset index) = true) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨start index, regs⟩, data⟩ =
      some ⟨⟨if EqualAt data index then start (index + 1) else reject, final⟩, data⟩ ∧
      Ready final stack charged ticket ∧ Kept regs final := by
  obtain ⟨call, prep, notReg, notStore, notStack, decoded, imm, branch⟩ := code
  have ran := BoxCall.call runtime call regs
  obtain ⟨count, middle, prepared, stable, base, prepKept⟩ :=
    prepare prep (Wipe.called regs (start index + 12))
      (show Ready _ stack charged ticket from ready)
  refine ⟨8 + (count + 3), ?_⟩
  rw [RV32Memory.run_append (RV32Memory.lift_run ran allowed data),
      RV32Memory.run_append (RV32Memory.lift_run prepared allowed data)]
  obtain ⟨final, compared, readyFinal, compareKept⟩ :=
    compareByte middle stable data allowed permitted base notReg notStore notStack decoded imm branch
  refine ⟨final, ?_, readyFinal, (Kept.trans (by proveKept) prepKept).trans compareKept⟩
  simpa only [loadPC, UInt32.sub_add_cancel] using compared

def Suffix (data : RV32Memory.Bytes) (index : Nat) : Prop :=
  ∀ pos, index ≤ pos → pos < 36 → EqualAt data pos

theorem skipped_last_mutant : ∃ data : RV32Memory.Bytes,
    (∀ pos, pos < 35 → EqualAt data pos) ∧ ¬ Suffix data 0 := by
  refine ⟨fun addr => UInt8.ofNat (160 + (addr - Wipe.base - 500).toNat) ^^^
    (if addr = Wipe.base + offset 35 then 1 else 0), ?_, ?_⟩
  · intro pos small
    have index : (Wipe.base + offset pos - Wipe.base - 500).toNat = pos := by
      rw [UInt32.add_comm, UInt32.add_sub_cancel, offset, UInt32.ofNat_add, UInt32.add_comm,
        show UInt32.ofNat 500 = 500 from rfl, UInt32.add_sub_cancel, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have other : Wipe.base + offset pos ≠ Wipe.base + offset 35 := by
      intro same
      rw [same] at index
      change 35 = pos at index
      omega
    simp [EqualAt, other, index]
  · intro all
    have last := all 35 (by decide) (by decide)
    revert last
    decide +kernel

theorem matches_iff (data : RV32Memory.Bytes) (buf : Fast.Buf) (represented : Frame.Represents data buf) :
    Suffix data 0 ↔ Fast.matchesDemo buf 0 = true := by
  rw [_root_.Spec.Fast.matchesDemo_iff]
  constructor
  · intro all pos lo hi
    have same := all pos lo hi
    rw [EqualAt, offset, represented _ (by unfold Fast.arena; omega)] at same
    exact same
  · intro all pos lo hi
    rw [EqualAt, offset, represented _ (by unfold Fast.arena; omega)]
    exact all pos lo hi

theorem scan {fetch : Fetch} (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (code : ∀ index : Fin 36, Code fetch index.val) (data : RV32Memory.Bytes)
    (allowed : Writable) (permits : Wipe.Permits allowed) (stack charged ticket : UInt32)
    (remaining index : Nat) (size : index + remaining = 36) (regs : Regs)
    (ready : Ready regs stack charged ticket) :
    ∃ steps pc final, RV32Memory.run fetch allowed steps ⟨⟨start index, regs⟩, data⟩ =
      some ⟨⟨pc, final⟩, data⟩ ∧ Ready final stack charged ticket ∧
      ((pc = start 36 ∧ Suffix data index) ∨ (pc = reject ∧ ¬ Suffix data index)) ∧ Kept regs final := by
  induction remaining generalizing index regs with
  | zero =>
    have last : index = 36 := by omega
    subst index
    exact ⟨0, start 36, regs, rfl, ready, .inl ⟨rfl, fun _ lo hi => by omega⟩, by proveKept⟩
  | succ remaining ih =>
    have small : index < 36 := by omega
    have access : allowed (Wipe.base + offset index) = true := by
      apply permits
      · rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, offset, UInt32.toNat_ofNat']
        change 1627389952 ≤ (1627389952 + (500 + index) % 4294967296) % 4294967296
        omega
      · exact Frame.arena_bound (500 + index) (by unfold Fast.arena; omega)
    obtain ⟨steps, next, ran, stable, blockKept⟩ := block runtime (code ⟨index, small⟩) regs ready data allowed access
    by_cases same : EqualAt data index
    · rw [ite_eq_left same] at ran
      obtain ⟨more, pc, final, tail, kept, exit, tailKept⟩ := ih (index + 1) (by omega) next stable
      refine ⟨steps + more, pc, final, (RV32Memory.run_append ran more).trans tail, kept, ?_, blockKept.trans tailKept⟩
      rcases exit with ⟨ok, rest⟩ | ⟨failed, mismatch⟩
      · refine .inl ⟨ok, ?_⟩
        intro pos lo hi
        by_cases here : pos = index
        · subst pos; exact same
        · exact rest pos (by omega) hi
      · exact .inr ⟨failed, fun all => mismatch (fun pos lo hi => all pos (by omega) hi)⟩
    · rw [ite_eq_right same] at ran
      exact ⟨steps, reject, next, ran, stable, .inr ⟨rfl, fun all => same (all index (by omega) small)⟩, blockKept⟩

end LeanKey.Machine.Message

#print axioms LeanKey.Machine.Message.block
#print axioms LeanKey.Machine.Message.matches_iff
#print axioms LeanKey.Machine.Message.scan
#print axioms LeanKey.Machine.Message.skipped_last_mutant
