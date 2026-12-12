import verification.RV32Acknowledge
import verification.RV32Coherent
import verification.RV32Wipe
import verification.UpstreamDevice

set_option autoImplicit false

namespace LeanKey.Machine

open LeanNative.RV32Leaf LeanKey.Fast LeanKey.Fast.Journal LeanKey.Upstream
open OracleComp OracleSpec leanSphincs.Model _root_.Spec.Fast _root_.Spec.Fast.Journal

theorem admission (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch entry bodyBytes)
    (limit : regs 10 = standardLimit) (input : Buf) (length pressed : UInt32) :
    let before := (regs 11, regs 12)
    let after := (regs 13, regs 14)
    let ticket := prepareDemo input length pressed before.1 before.2
    Reaches fetch (steps regs) ⟨entry, regs⟩ (fun final =>
      (ticket ≠ 0 ∧ final.read 10 = ticket) ↔
        Authorized (bytesAt input 500 36) length pressed before after) := by
  intro before after ticket
  obtain ⟨final, ran, _, value, _⟩ := acknowledge_refines fetch regs loaded
  refine ⟨final, ran, ?_⟩
  rw [limit] at value
  simpa only [enters, decide_eq_true_eq, value] using enters_iff input length pressed before after

def Conforms (oracle : QueryImpl RandomPermutationOracles Id) (input : Buf)
    (length pressed : UInt32) (before after : Slots) (output : Buf) : Prop :=
  let message := bytesAt input 500 36
  let keys := simulateQ oracle (leanSphincs.Spec.keygen (bytesAt input 400 32) 10)
  let signature := simulateQ oracle (leanSphincs.Spec.sign keys.2 message)
  ∀ pos, pos < arena →
    (Authorized message length pressed before after → at_ output pos = visibleByte signature pos) ∧
    (¬ Authorized message length pressed before after → at_ output pos = visibleByte none pos)

theorem conforms_complete (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    (input : Buf) (length pressed : UInt32) (before after : Slots) :
    Conforms oracle input length pressed before after
      (completeDemo input length pressed before.1 before.2 after.1 after.2) := by
  exact fun pos inside => entire_arena oracle forward input length pressed before after pos inside

theorem hybrid_output (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    (fetch : Fetch) (regs : Reg → UInt32) (loaded : Loaded fetch inlineEntry inlineBytes)
    (input : Buf) (valid : coherent (regs 13) (regs 14) = true) :
    Reaches fetch 18 ⟨inlineEntry, regs⟩ (fun final =>
      Conforms oracle input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)
        (finishDemo input (final.read 11) (final.read 12) (final.read 13) (final.read 14))) := by
  obtain ⟨final, ran, _, _, length, pressed, charged, value, _⟩ := inline_refines fetch regs loaded
  have same : finishDemo input (final.read 11) (final.read 12) (final.read 13) (final.read 14) =
      completeDemo input (regs 11) (regs 12) (regs 13) (regs 14) (regs 15) (regs 16) := by
    rw [length, pressed, charged, value, completeDemo, ite_eq_left valid]
  refine ⟨final, ran, ?_⟩
  dsimp only
  rw [same]
  exact conforms_complete oracle forward input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)

theorem checked_dispatch (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    (fetch : Fetch) (regs : Reg → UInt32) (gate : Loaded fetch Coherent.entry Coherent.image)
    (ackCode : Loaded fetch inlineEntry inlineBytes) (input : Buf) :
    let valid := coherent (regs 13) (regs 14)
    let count := Coherent.cost (regs 13) (regs 14) + (if valid then 18 else 0)
    Reaches fetch count ⟨Coherent.entry, regs⟩ (fun final =>
      if valid then
        final.pc = 0x60074228 ∧ final.read 10 = regs 10 ∧
        Conforms oracle input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)
          (finishDemo input (final.read 11) (final.read 12) (final.read 13) (final.read 14))
      else final.pc = 0x60074188 ∧ final.regs 8 = regs 10) := by
  obtain ⟨middle, ran, pc, saved, len, press, left, right, readLeft, readRight, _⟩ :=
    Coherent.refines fetch regs gate
  dsimp only [Reaches]
  rw [run_append ran]
  cases valid : coherent (regs 13) (regs 14) with
  | false =>
    simp only [valid, Bool.false_eq_true, ↓reduceIte] at pc ⊢
    exact ⟨middle, rfl, pc, saved⟩
  | true =>
    simp only [valid, ↓reduceIte] at pc ⊢
    have good : coherent (middle.regs 13) (middle.regs 14) = true := by rw [left, right, valid]
    obtain ⟨final, executed, stop, pointer, _⟩ := inline_refines fetch middle.regs ackCode
    obtain ⟨other, same, output⟩ := hybrid_output oracle forward fetch middle.regs ackCode input good
    rw [executed, Option.some.injEq] at same
    subst other
    have start : middle = ⟨inlineEntry, middle.regs⟩ := by cases middle; simp_all [inlineEntry]
    refine ⟨final, ?_, stop, pointer.trans saved, ?_⟩
    · exact congrArg (run fetch 18) start |>.trans executed
    · rw [len, press, left, right, readLeft, readRight] at output
      exact output

open LeanNative in
theorem refusal_visible (data : RV32Memory.Bytes) (pos : Nat) (inside : pos < arena) :
    Wipe.refused data (Wipe.base + UInt32.ofNat pos) = visibleByte none pos := by
  change pos < 65536 at inside
  have fits : 1627389952 + pos < 1627455488 := Nat.add_lt_add_left inside _
  have index : (Wipe.base + UInt32.ofNat pos).toNat = 1627389952 + pos := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    change (1627389952 + pos % 4294967296) % 4294967296 = _
    rw [Nat.mod_eq_of_lt (Nat.lt_trans inside (by decide : 65536 < 4294967296)),
      Nat.mod_eq_of_lt (Nat.lt_trans fits (by decide : 1627455488 < 4294967296))]
  have range : Wipe.base ≤ Wipe.base + UInt32.ofNat pos ∧ Wipe.base + UInt32.ofNat pos < Wipe.limit := by
    rw [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, index]
    change 1627389952 ≤ _ ∧ _ < 1627455488
    exact ⟨Nat.le_add_right _ _, fits⟩
  have flag : Wipe.base + UInt32.ofNat pos = Wipe.base + 646 ↔ pos = 646 := by
    rw [← UInt32.toNat_inj, index]
    change 1627389952 + pos = 1627390598 ↔ _
    exact ⟨fun same => Nat.add_left_cancel (show 1627389952 + pos = 1627389952 + 646 from same),
      fun same => by rw [same]⟩
  simp only [Wipe.refused, visibleByte, flag, ite_eq_left range]

open LeanNative in
theorem checked_refusal {fetch : Fetch} (gate : Loaded fetch Coherent.entry Coherent.image)
    (code : Wipe.Code fetch) (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (pointer : regs 10 = Wipe.base)
    (invalid : ¬ Valid (regs 13, regs 14)) :
    ∃ final, RV32Memory.run fetch allowed (Coherent.cost (regs 13) (regs 14) + 720912)
      ⟨⟨Coherent.entry, regs⟩, data⟩ = some final ∧ final.cpu.pc = 0x600741dc ∧
      final.cpu.read 10 = Wipe.base ∧
      (∀ pos, pos < arena → final.data (Wipe.base + UInt32.ofNat pos) = visibleByte none pos) ∧
      (∀ addr, addr < Wipe.base ∨ Wipe.limit ≤ addr → final.data addr = data addr) := by
  obtain ⟨⟨pc, middle⟩, ran, target, saved, _⟩ := Coherent.refines fetch regs gate
  have bad : ¬ coherent (regs 13) (regs 14) = true := fun good =>
    invalid ((coherent_iff (regs 13, regs 14)).mp good)
  simp only [ite_eq_right bad] at target
  subst pc
  obtain ⟨last, wiped, ret, _⟩ := Wipe.wipe code allowed permits middle data (saved.trans pointer)
  rw [RV32Memory.run_append (RV32Memory.lift_run ran allowed data) 720912]
  refine ⟨_, wiped, rfl, ret, refusal_visible data, ?_⟩
  intro addr outside
  have within : Wipe.base ≤ Wipe.base + 646 ∧ Wipe.base + 646 < Wipe.limit := by decide
  have notFlag : addr ≠ Wipe.base + 646 := by
    intro same
    subst addr
    rcases outside with low | high
    · exact (UInt32.not_lt.mpr within.1) low
    · exact (UInt32.not_lt.mpr high) within.2
  have notInside : ¬ (Wipe.base ≤ addr ∧ addr < Wipe.limit) := by
    intro hit
    rcases outside with low | high
    · exact (UInt32.not_lt.mpr hit.1) low
    · exact (UInt32.not_lt.mpr high) hit.2
  simp only [Wipe.refused, ite_eq_right notFlag, ite_eq_right notInside]

end LeanKey.Machine

#print axioms LeanKey.Machine.admission
#print axioms LeanKey.Machine.hybrid_output
#print axioms LeanKey.Machine.checked_dispatch
#print axioms LeanKey.Machine.checked_refusal
