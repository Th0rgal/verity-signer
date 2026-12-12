import verification.RV32Wipe
import LeanKey.Fast.Demo

set_option autoImplicit false

namespace LeanKey.Machine.Ticket

open LeanNative.RV32Leaf
open LeanNative

set_option maxRecDepth 4096

def entry : UInt32 := 0x60073ebe
def image : List UInt8 := [0x85, 0x09, 0x63, 0x91, 0x29, 0x0f]

def nextPC (charged persisted : UInt32) : UInt32 :=
  if charged + 1 = persisted then 0x60073ec4 else 0x60073fa2

def updated (regs : Reg → UInt32) : Reg → UInt32 :=
  fun reg => if reg = 19 then regs 19 + 1 else regs reg

theorem refines {fetch : Fetch} (loaded : Loaded fetch entry image)
    (regs : Reg → UInt32) :
    run fetch 2 ⟨entry, regs⟩ =
      some ⟨nextPC (regs 19) (regs 18), updated regs⟩ := by
  simp only [Loaded, entry, image, UInt32.reduceAdd] at loaded
  rw [run_next (inst := .addi 19 1) (by
    change fetchInst fetch 0x60073ebe = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [run_next (inst := .equality false false 19 18 226) (by
    change fetchInst fetch 0x60073ec0 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  simp [run, execute, State.read, State.write, entry, nextPC]
  split <;> simp_all
  all_goals
    funext reg
    by_cases same : reg = 19 <;> simp_all [updated]

theorem frame (regs : Reg → UInt32) :
    updated regs 19 = regs 19 + 1 ∧
    ∀ reg, reg ≠ 19 → updated regs reg = regs reg := by
  refine ⟨rfl, ?_⟩
  intro reg different
  simp [updated, different]

theorem saved (regs : Reg → UInt32) :
    updated regs 2 = regs 2 ∧ updated regs 8 = regs 8 ∧
    updated regs 18 = regs 18 := by
  simp [updated]

theorem memory {fetch : Fetch} (loaded : Loaded fetch entry image)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (allowed : RV32Memory.Writable) :
    RV32Memory.run fetch allowed 2 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨nextPC (regs 19) (regs 18), updated regs⟩, data⟩ :=
  RV32Memory.lift_run (refines loaded regs) allowed data

theorem source_connection (buf : LeanKey.Fast.Buf) (length pressed charged persisted : UInt32)
    (size : length = 36) (button : pressed = 1) (room : charged < 340000)
    (matched : LeanKey.Fast.matchesDemo buf 0 = true) :
    (nextPC charged persisted = 0x60073ec4 ↔
      persisted ≠ 0 ∧ persisted = LeanKey.Fast.demoTicket buf length pressed charged) := by
  have ticket : LeanKey.Fast.demoTicket buf length pressed charged = charged + 1 := by
    simp [LeanKey.Fast.demoTicket, size, button, room, matched]
  have nonzero : charged + 1 ≠ 0 := by
    intro zero
    have bound := UInt32.lt_iff_toNat_lt.mp room
    have value := congrArg UInt32.toNat zero
    rw [UInt32.toNat_add] at value
    simp at value bound
    omega
  rw [ticket]
  unfold nextPC
  split
  · rename_i same
    simp [← same, nonzero]
  · rename_i different
    constructor
    · intro impossible; contradiction
    · intro accepted
      exact (different accepted.2.symm).elim

theorem source_run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (regs : Reg → UInt32) (buf : LeanKey.Fast.Buf)
    (room : regs 19 < 340000) (matched : LeanKey.Fast.matchesDemo buf 0 = true) :
    run fetch 2 ⟨entry, regs⟩ = some
      ⟨if regs 18 ≠ 0 ∧ regs 18 = LeanKey.Fast.demoTicket buf 36 1 (regs 19)
        then 0x60073ec4 else 0x60073fa2, updated regs⟩ := by
  rw [refines loaded regs]
  have connected := source_connection buf 36 1 (regs 19) (regs 18) rfl rfl room matched
  by_cases same : regs 19 + 1 = regs 18
  · have accepted := connected.mp (by simp [nextPC, same])
    rw [ite_eq_left accepted]
    simp [nextPC, same]
  · have rejected : ¬ (regs 18 ≠ 0 ∧
        regs 18 = LeanKey.Fast.demoTicket buf 36 1 (regs 19)) := by
      intro accepted
      have bad := connected.mpr accepted
      simp [nextPC, same] at bad
    simp [nextPC, same, rejected]

def boundaryMutant (charged persisted : UInt32) : UInt32 :=
  if charged = persisted then 0x60073ec4 else 0x60073fa2

theorem boundary_mutant :
    nextPC 339999 340000 = 0x60073ec4 ∧
    boundaryMutant 339999 340000 = 0x60073fa2 ∧
    nextPC 339999 339999 = 0x60073fa2 ∧
    boundaryMutant 339999 339999 = 0x60073ec4 := by decide +kernel

end LeanKey.Machine.Ticket

#print axioms LeanKey.Machine.Ticket.refines
#print axioms LeanKey.Machine.Ticket.frame
#print axioms LeanKey.Machine.Ticket.saved
#print axioms LeanKey.Machine.Ticket.memory
#print axioms LeanKey.Machine.Ticket.source_connection
#print axioms LeanKey.Machine.Ticket.source_run
#print axioms LeanKey.Machine.Ticket.boundary_mutant
