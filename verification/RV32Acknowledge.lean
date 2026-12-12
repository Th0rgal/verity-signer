import verification.RV32Preserved
import verification.AcknowledgeValue
import verification.RV32Target
import Spec.Fast.Journal

set_option autoImplicit false

namespace LeanKey.Machine

open LeanNative.RV32Leaf LeanKey.AcknowledgeValue Spec.Fast.Journal

def entry : UInt32 := 0x60074058

def bodyBytes : List UInt8 := [
  0xae, 0x87, 0x63, 0x63, 0xb6, 0x00, 0xb2, 0x87, 0x33, 0xb5, 0xa7, 0x00,
  0x85, 0x07, 0x33, 0x05, 0xa0, 0x40, 0x7d, 0x8d, 0x63, 0x7a, 0xb6, 0x00,
  0xb5, 0x8d, 0x29, 0x8f, 0xd9, 0x8d, 0xb3, 0x35, 0xb0, 0x00, 0xfd, 0x15,
  0x6d, 0x8d, 0x82, 0x80, 0xa9, 0x8e, 0x39, 0x8e, 0x55, 0x8e, 0xb3, 0x35,
  0xc0, 0x00, 0xfd, 0x15, 0x6d, 0x8d, 0x82, 0x80]

def steps (regs : Reg → UInt32) : Nat := if regs 12 < regs 11 then 14 else 15

def result (regs : Reg → UInt32) (value : UInt32) (final : State) : Prop :=
  final.pc = regs 1 &&& 0xfffffffe ∧ final.read 10 = value ∧
    ∀ reg, reg ∉ ([10, 11, 12, 13, 14, 15] : List Reg) → final.read reg = State.read ⟨entry, regs⟩ reg

def inlineEntry : UInt32 := 0x600741e6

local macro "fromBytes " pc:num " using " bytes:ident : tactic =>
  `(tactic| (simp [execute, entry, inlineEntry]
             change fetchInst _ $pc = _
             simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl))

local macro "nextAt " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (apply advance $inst; · fromBytes $pc using $bytes))

local macro "ticketAt " bytes:ident : tactic =>
  `(tactic| (nextAt 0x60074060 (.alu .sltu 10 15 10) using $bytes
             nextAt 0x60074064 (.addi 15 1) using $bytes
             nextAt 0x60074066 (.alu .sub 10 0 10) using $bytes
             nextAt 0x6007406a (.compact .and 10 10 15) using $bytes))

local macro "finishAck" : tactic =>
  `(tactic| (refine ⟨_, rfl, rfl, rfl, ?_⟩
             intro reg untouched
             simp only [List.mem_cons, List.not_mem_nil, not_or] at untouched
             obtain ⟨ha, hb, hc, hd, he, hf, _⟩ := untouched
             simp only [execute, State.read, State.write, ha, hb, hc, hd, he, hf,
               and_false, Bool.false_eq_true, ite_false]))

set_option maxHeartbeats 2000000 in
theorem acknowledge_refines (fetch : Fetch) (regs : Reg → UInt32)
    (loaded : Loaded fetch entry bodyBytes) :
    Reaches fetch (steps regs) ⟨entry, regs⟩
      (result regs (ack (regs 10) (regs 11, regs 12) (regs 13, regs 14))) := by
  simp only [bodyBytes, entry, Loaded, UInt32.reduceAdd] at loaded
  simp only [ack, ← masks_eq, steps, masks]
  by_cases less : regs 12 < regs 11
  · simp only [less, ↓reduceIte]
    nextAt 0x60074058 (.compact .add 15 0 11) using loaded
    apply branch_step true 12 11 6 true
    · fromBytes 0x6007405a using loaded
    · exact decide_eq_true less
    ticketAt loaded
    apply branch_step false 12 11 20 true
    · fromBytes 0x6007406c using loaded
    · exact decide_eq_true less
    nextAt 0x60074070 (.compact .xor 11 11 13) using loaded
    nextAt 0x60074072 (.compact .xor 14 14 10) using loaded
    nextAt 0x60074074 (.compact .or 11 11 14) using loaded
    nextAt 0x60074076 (.alu .sltu 11 0 11) using loaded
    nextAt 0x6007407a (.addi 11 0xffffffff) using loaded
    nextAt 0x6007407c (.compact .and 10 10 11) using loaded
    nextAt 0x6007407e (.jr 1) using loaded
    finishAck
  · simp only [less, ↓reduceIte]
    nextAt 0x60074058 (.compact .add 15 0 11) using loaded
    apply branch_step true 12 11 6 false
    · fromBytes 0x6007405a using loaded
    · exact decide_eq_false less
    nextAt 0x6007405e (.compact .add 15 0 12) using loaded
    ticketAt loaded
    apply branch_step false 12 11 20 false
    · fromBytes 0x6007406c using loaded
    · exact decide_eq_false less
    nextAt 0x60074080 (.compact .xor 13 13 10) using loaded
    nextAt 0x60074082 (.compact .xor 12 12 14) using loaded
    nextAt 0x60074084 (.compact .or 12 12 13) using loaded
    nextAt 0x60074086 (.alu .sltu 11 0 12) using loaded
    nextAt 0x6007408a (.addi 11 0xffffffff) using loaded
    nextAt 0x6007408c (.compact .and 10 10 11) using loaded
    nextAt 0x6007408e (.jr 1) using loaded
    finishAck

theorem exact_result (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch entry bodyBytes) :
    let before := (regs 11, regs 12)
    let after := (regs 13, regs 14)
    let ticket := Fast.Journal.propose (regs 10) before.1 before.2
    Reaches fetch (steps regs) ⟨entry, regs⟩
      (result regs (if after = writeSlot before ticket then ticket else 0)) := by
  simpa only [exact_readback] using acknowledge_refines fetch regs loaded

theorem interrupted_result (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch entry bodyBytes)
    (atomic : Atomic (regs 10) (regs 11, regs 12) (regs 13, regs 14)) :
    let before := (regs 11, regs 12)
    let after := (regs 13, regs 14)
    Reaches fetch (steps regs) ⟨entry, regs⟩ (fun final =>
      (after = before ∧ final.read 10 = 0) ∨
      (high after = high before + 1 ∧ high after ≤ (regs 10).toNat ∧
        (final.read 10).toNat = high after)) := by
  obtain ⟨final, ran, _, value, _⟩ := acknowledge_refines fetch regs loaded
  refine ⟨final, ran, ?_⟩
  simp only [value]
  exact interrupted _ _ _ atomic

theorem selected_torn_result (fetch : Fetch) (selector : State) (code : Code)
    (decoded : LeanNative.RV32Leaf.Valid code .sltu 11 10)
    (aligned : selector.pc.toNat % 2 = 0) (first : Loaded fetch selector.pc code.bytes)
    (second : Loaded fetch entry bodyBytes) (damaged : UInt32) (regs : Reg → UInt32)
    (limit : regs 10 = Fast.Journal.standardLimit)
    (left : regs 11 = selector.read 10) (right : regs 12 = selector.read 11)
    (start : Spec.Fast.Journal.Valid (regs 11, regs 12)) (room : high (regs 11, regs 12) < 340000)
    (accepted : Fast.Journal.coherent (regs 13) (regs 14) = true) :
    let before := (regs 11, regs 12)
    let after := (regs 13, regs 14)
    Reaches fetch 2 selector (fun selected =>
      after = (if selected.read 10 = 0 then (damaged, before.2) else (before.1, damaged)) →
      Reaches fetch (steps regs) ⟨entry, regs⟩ (fun final =>
        (after = before ∧ final.read 10 = 0) ∨
        (high after = high before + 1 ∧ high after ≤ 340000 ∧ (final.read 10).toNat = high after))) := by
  intro before after
  obtain ⟨selected, ran, _, value, _⟩ := target_refines code decoded fetch selector aligned first
  refine ⟨selected, ran, ?_⟩
  intro readback
  have peer : PeerIntact before after := by
    rw [value, ← left, ← right] at readback
    simp only [PeerIntact, readback, before]
    split <;> rfl
  have atomic : Atomic (regs 10) before after := by
    rw [limit]
    exact torn_write start room peer accepted
  have bound : (regs 10).toNat = 340000 := by rw [limit]; rfl
  simpa only [bound] using interrupted_result fetch regs second atomic

def inlineBytes : List UInt8 := [
  0xb6, 0x88, 0x63, 0x63, 0xd7, 0x00, 0xba, 0x88, 0x37, 0x35, 0x05, 0x00,
  0x13, 0x05, 0x05, 0x02, 0x33, 0xb5, 0xa8, 0x00, 0x93, 0x84, 0x18, 0x00,
  0x33, 0x05, 0xa0, 0x40, 0x65, 0x8d, 0x63, 0x77, 0xd7, 0x00, 0xbd, 0x8e,
  0x33, 0x47, 0x05, 0x01, 0xd9, 0x8e, 0x29, 0xa0, 0xa9, 0x8f, 0xb3, 0x46,
  0xe8, 0x00, 0xdd, 0x8e, 0xb3, 0x36, 0xd0, 0x00, 0xfd, 0x16, 0x33, 0xf7,
  0xa6, 0x00, 0x22, 0x85, 0xc6, 0x86]

local macro "inlineTicket " bytes:ident : tactic =>
  `(tactic| (nextAt 0x600741ee (.immediate 10 0 0x53000) using $bytes
             nextAt 0x600741f2 (.immediate 10 10 32) using $bytes
             nextAt 0x600741f6 (.alu .sltu 10 17 10) using $bytes
             nextAt 0x600741fa (.immediate 9 17 1) using $bytes
             nextAt 0x600741fe (.alu .sub 10 0 10) using $bytes
             nextAt 0x60074202 (.compact .and 10 10 9) using $bytes))

local macro "inlineEnd " bytes:ident : tactic =>
  `(tactic| (nextAt 0x6007421a (.alu .sltu 13 0 13) using $bytes
             nextAt 0x6007421e (.addi 13 0xffffffff) using $bytes
             nextAt 0x60074220 (.alu .and 14 13 10) using $bytes
             nextAt 0x60074224 (.compact .add 10 0 8) using $bytes
             nextAt 0x60074226 (.compact .add 13 0 17) using $bytes
             refine ⟨_, rfl, ?_, ?_, rfl, rfl, ?_, ?_, by provePreserved⟩
             · simp [execute, inlineEntry]
             · exact UInt32.zero_add _))

open LeanKey.Fast.Journal in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem inline_refines (fetch : Fetch) (regs : Reg → UInt32)
    (loaded : Loaded fetch inlineEntry inlineBytes) :
    Reaches fetch 18 ⟨inlineEntry, regs⟩ (fun final =>
      final.pc = 0x60074228 ∧ final.read 10 = regs 8 ∧ final.read 11 = regs 11 ∧
      final.read 12 = regs 12 ∧ final.read 13 = recover (regs 13) (regs 14) ∧
      final.read 14 = acknowledge standardLimit (regs 13) (regs 14) (regs 15) (regs 16) ∧
      Preserved regs final.regs) := by
  simp only [inlineBytes, inlineEntry, Loaded, UInt32.reduceAdd] at loaded
  have recovered : recover (regs 13) (regs 14) =
      if regs 14 < regs 13 then regs 13 else regs 14 := by
    apply UInt32.toNat_inj.mp
    simp only [recover, UInt32.lt_iff_toNat_lt]
    split <;> split <;> omega
  simp only [recovered, ← masks_eq, masks]
  nextAt 0x600741e6 (.compact .add 17 0 13) using loaded
  by_cases less : regs 14 < regs 13
  · simp only [less, ↓reduceIte]
    apply branch_step true 14 13 6 true
    · fromBytes 0x600741e8 using loaded
    · exact decide_eq_true less
    inlineTicket loaded
    apply branch_step false 14 13 14 true
    · fromBytes 0x60074204 using loaded
    · exact decide_eq_true less
    nextAt 0x60074208 (.compact .xor 13 13 15) using loaded
    nextAt 0x6007420a (.alu .xor 14 10 16) using loaded
    nextAt 0x6007420e (.compact .or 13 13 14) using loaded
    nextAt 0x60074210 (.jump 10) using loaded
    inlineEnd loaded
    · exact (UInt32.zero_add (0 + regs 13)).trans (UInt32.zero_add _)
    · conv => rhs; rw [UInt32.and_comm, UInt32.xor_comm (regs 16)]
      simp [execute, State.read, State.write, Op.eval, sltu, standardLimit]
  · simp only [less, ↓reduceIte]
    apply branch_step true 14 13 6 false
    · fromBytes 0x600741e8 using loaded
    · exact decide_eq_false less
    nextAt 0x600741ec (.compact .add 17 0 14) using loaded
    inlineTicket loaded
    apply branch_step false 14 13 14 false
    · fromBytes 0x60074204 using loaded
    · exact decide_eq_false less
    nextAt 0x60074212 (.compact .xor 15 15 10) using loaded
    nextAt 0x60074214 (.alu .xor 13 16 14) using loaded
    nextAt 0x60074218 (.compact .or 13 13 15) using loaded
    inlineEnd loaded
    · exact (UInt32.zero_add (0 + regs 14)).trans (UInt32.zero_add _)
    · conv => rhs; rw [UInt32.and_comm, UInt32.xor_comm (regs 14)]
      simp [execute, State.read, State.write, Op.eval, sltu, standardLimit]

end LeanKey.Machine

#print axioms LeanKey.Machine.acknowledge_refines
#print axioms LeanKey.Machine.exact_result
#print axioms LeanKey.Machine.interrupted_result
#print axioms LeanKey.Machine.selected_torn_result
#print axioms LeanKey.Machine.inline_refines
