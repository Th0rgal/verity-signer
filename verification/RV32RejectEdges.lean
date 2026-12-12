import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.Reject

open LeanNative.RV32Leaf
open LeanNative
open LeanNative.RV32Memory (Machine Bytes Writable put)


def scalarBytes : List UInt8 := [
  0x37, 0x05, 0x00, 0x61, 0x13, 0x05, 0x05, 0x00, 0x63, 0x09, 0xa4, 0x00]

def suffixBytes : List UInt8 := [
  0x37, 0x05, 0x00, 0x61, 0x85, 0x45, 0x23, 0x03, 0xb5, 0x28,
  0x37, 0x05, 0x00, 0x61, 0x13, 0x05, 0x05, 0x00]

structure Edges (fetch : Fetch) : Prop where
  scalarCall : BoxCall.Code fetch 0x60073f26 0xfffee000 0x51a
  scalarTail : Loaded fetch 0x60073f32 scalarBytes
  messageCall : BoxCall.Code fetch 0x60073f40 0xfffee000 0x500
  ticketCall : BoxCall.Code fetch 0x60073fa2 0xfffee000 0x49e
  suffixCall : BoxCall.Code fetch 0x60073f76 0xfffee000 0x4ca
  suffixTail : Loaded fetch 0x60073f82 suffixBytes

private theorem called_preserved (regs : Reg → UInt32) (ret : UInt32) :
    Preserved regs (Wipe.called regs ret) := by provePreserved

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [run_next (inst := $inst) (by
               try simp [execute, State.read, State.write]
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

set_option maxRecDepth 4096

theorem scalar {fetch : Fetch} (edges : Edges fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (pointer : regs 8 = Wipe.base) :
    ∃ final, run fetch 11 ⟨0x60073f26, regs⟩ = some ⟨0x60073f4c, final⟩ ∧
      Preserved regs final := by
  rw [run_append (BoxCall.call runtime edges.scalarCall regs) 3]
  have bytes := edges.scalarTail
  simp only [Loaded, scalarBytes, UInt32.reduceAdd] at bytes
  consume 0x60073f32 (.immediate 10 0 0x61000000) using bytes
  consume 0x60073f36 (.immediate 10 10 0) using bytes
  consume 0x60073f3a (.equality false true 8 10 18) using bytes
  simp [run, execute, State.read, State.write, Wipe.called, pointer, Wipe.base]
  provePreserved

theorem message {fetch : Fetch} (edges : Edges fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32) :
    ∃ final, run fetch 8 ⟨0x60073f40, regs⟩ = some ⟨0x60073f4c, final⟩ ∧
      Preserved regs final :=
  ⟨Wipe.called regs 0x60073f4c, BoxCall.call runtime edges.messageCall regs,
    called_preserved regs _⟩

theorem ticket {fetch : Fetch} (edges : Edges fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32) :
    ∃ final, run fetch 8 ⟨0x60073fa2, regs⟩ = some ⟨0x60073fae, final⟩ ∧
      Preserved regs final :=
  ⟨Wipe.called regs 0x60073fae, BoxCall.call runtime edges.ticketCall regs,
    called_preserved regs _⟩

theorem scalar_memory {fetch : Fetch} (edges : Edges fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (pointer : regs 8 = Wipe.base) (allowed : Writable) (data : Bytes) :
    ∃ final, RV32Memory.run fetch allowed 11 ⟨⟨0x60073f26, regs⟩, data⟩ =
      some (⟨⟨0x60073f4c, final⟩, data⟩ : Machine) ∧ Preserved regs final := by
  obtain ⟨final, ran, kept⟩ := scalar edges runtime regs pointer
  exact ⟨final, RV32Memory.lift_run ran allowed data, kept⟩

theorem message_memory {fetch : Fetch} (edges : Edges fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (allowed : Writable) (data : Bytes) :
    ∃ final, RV32Memory.run fetch allowed 8 ⟨⟨0x60073f40, regs⟩, data⟩ =
      some (⟨⟨0x60073f4c, final⟩, data⟩ : Machine) ∧ Preserved regs final := by
  obtain ⟨final, ran, kept⟩ := message edges runtime regs
  exact ⟨final, RV32Memory.lift_run ran allowed data, kept⟩

theorem ticket_memory {fetch : Fetch} (edges : Edges fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (allowed : Writable) (data : Bytes) :
    ∃ final, RV32Memory.run fetch allowed 8 ⟨⟨0x60073fa2, regs⟩, data⟩ =
      some (⟨⟨0x60073fae, final⟩, data⟩ : Machine) ∧ Preserved regs final := by
  obtain ⟨final, ran, kept⟩ := ticket edges runtime regs
  exact ⟨final, RV32Memory.lift_run ran allowed data, kept⟩

local macro "regAtPC " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [RV32Memory.reg_next $inst (by
               try simp [execute, RV32Memory.write]
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

theorem suffix {fetch : Fetch} (edges : Edges fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (permits : Wipe.Permits allowed) (regs : Reg → UInt32) (data : Bytes) :
    ∃ final, RV32Memory.run fetch allowed 13 ⟨⟨0x60073f76, regs⟩, data⟩ =
      some (⟨⟨0x60073f94, final⟩, put data (Wipe.base + 646) 1⟩ : Machine) ∧
      final 10 = Wipe.base ∧ Preserved regs final := by
  rw [RV32Memory.run_append
    (RV32Memory.lift_run (BoxCall.call runtime edges.suffixCall regs) allowed data) 5]
  have bytes := edges.suffixTail
  simp only [Loaded, suffixBytes, UInt32.reduceAdd] at bytes
  regAtPC 0x60073f82 (.immediate 10 0 0x61000000) using bytes
  regAtPC 0x60073f86 (.li 11 1) using bytes
  rw [RV32Memory.store_next ⟨10, 11, 646⟩]
  case notReg =>
    change fetchInst _ 0x60073f88 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, bytes]; rfl
  case decoded =>
    change RV32Memory.storeAt _ 0x60073f88 = _
    simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, bytes]; rfl
  case permitted =>
    simp [RV32Memory.Store.address, execute, State.read, State.write]
    exact permits (Wipe.base + 646) (by decide) (by decide)
  regAtPC 0x60073f8c (.immediate 10 0 0x61000000) using bytes
  regAtPC 0x60073f90 (.immediate 10 10 0) using bytes
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute,
    State.read, State.write, Wipe.base]
  provePreserved

end LeanKey.Machine.Reject

#print axioms LeanKey.Machine.Reject.scalar
#print axioms LeanKey.Machine.Reject.message
#print axioms LeanKey.Machine.Reject.ticket
#print axioms LeanKey.Machine.Reject.scalar_memory
#print axioms LeanKey.Machine.Reject.message_memory
#print axioms LeanKey.Machine.Reject.ticket_memory
#print axioms LeanKey.Machine.Reject.suffix
