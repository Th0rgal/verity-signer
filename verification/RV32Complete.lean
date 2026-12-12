import verification.RV32Dispatch
import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.Frame

open LeanNative LeanNative.RV32Leaf LeanKey.Fast.Journal
open LeanNative.RV32Memory (Writable)

def Separate (regs : Regs) : Prop :=
  ∀ offset : UInt32, 4 ≤ offset → offset < 16 → Wipe.limit ≤ sp regs + offset

def sampleRegs (top : UInt32) : Regs := fun reg =>
  if reg = 2 then top else if reg = 10 then Wipe.base else 0

def sampleRam (addr : UInt32) : Bool := decide (Wipe.base ≤ addr ∧ addr < 0x61200000)

theorem stack_witness :
    let regs := sampleRegs 0x611ffff0
    Accessible sampleRam regs ∧ Separate regs ∧ Wipe.Permits sampleRam ∧
      regs 10 = Wipe.base ∧ coherent (regs 13) (regs 14) = true := by
  intro regs
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · unfold Accessible
    decide +kernel
  · intro offset _ hi
    have frameAddr : (sp regs).toNat = 1629487072 := by decide +kernel
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, frameAddr]
    rw [UInt32.lt_iff_toNat_lt] at hi
    change offset.toNat < 16 at hi
    change 1627455488 ≤ (1629487072 + offset.toNat) % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_trans (by decide : 1627455488 ≤ 1629487072) (Nat.le_add_right _ _)
  · intro addr lo hi
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩

theorem overlapping_stack : ¬ Separate (sampleRegs (Wipe.base + 16)) := by
  intro separate
  exact (by decide : ¬ Wipe.limit ≤ sp (sampleRegs (Wipe.base + 16)) + 4)
    (separate 4 (by decide) (by decide))

def ABI (before after : Regs) : Prop :=
  after 1 = before 1 ∧ after 8 = before 8 ∧ after 9 = before 9 ∧ Preserved before after

private theorem restored_abi {before after : Regs} (kept : Preserved (pushed before) after) :
    ABI before (restored before after) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro reg member
  unfold restored
  split
  · rename_i special
    rcases special with rfl | rfl | rfl | rfl <;> rfl
  · rename_i other
    rw [kept reg member, pushed, ite_eq_right (fun same => other (.inl same))]

private theorem tail_abi {before after : Regs} (kept : ABI before after) :
    ABI before (tailRegs after) := by
  refine ⟨kept.1, kept.2.1, kept.2.2.1, ?_⟩
  intro reg member
  have different : reg ≠ 6 := by intro same; subst reg; revert member; decide
  rw [tailRegs, ite_eq_right different, kept.2.2.2 reg member]

theorem intact_refused (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs) :
    Intact regs (Wipe.refused (saved regs data)) := by
  have safe (offset : UInt32) (lo : 4 ≤ offset) (hi : offset < 16) :
      Wipe.refused (saved regs data) (sp regs + offset) = saved regs data (sp regs + offset) := by
    have outside := apart offset lo hi
    have flag : sp regs + offset ≠ Wipe.base + 646 := by
      intro same
      rw [same] at outside
      exact (by decide : ¬ Wipe.limit ≤ Wipe.base + 646) outside
    rw [Wipe.refused, ite_eq_right flag, ite_eq_right (fun inside => UInt32.not_lt.mpr outside inside.2)]
  obtain ⟨link, old0, old1⟩ := saved_intact regs data
  refine ⟨Eq.trans ?_ link, Eq.trans ?_ old0, Eq.trans ?_ old1⟩
  all_goals
    apply RV32Word.load_congr
    all_goals
      try simp only [UInt32.add_assoc, UInt32.reduceAdd]
      exact safe _ (by decide) (by decide)

theorem refusal {fetch : Fetch} (layout : Layout fetch) (allowed : Writable)
    (regs : Regs) (data : RV32Memory.Bytes) (access : Accessible allowed regs) (apart : Separate regs)
    (permits : Wipe.Permits allowed) (pointer : regs 10 = Wipe.base)
    (invalid : coherent (regs 13) (regs 14) = false) :
    ∃ final, RV32Memory.run fetch allowed (4 + (Coherent.cost (regs 13) (regs 14) + (720912 + 5)))
      ⟨⟨entry, regs⟩, data⟩ = some (⟨⟨regs 1 &&& 0xfffffffe, final⟩, Wipe.refused (saved regs data)⟩ :
        RV32Memory.Machine) ∧ final 10 = Wipe.base ∧ ABI regs final := by
  have began := enter layout.prologue regs data allowed access
  obtain ⟨⟨pc, middle⟩, ran, target, savedPtr, _, _, _, _, _, _, kept⟩ :=
    Coherent.refines fetch (pushed regs) layout.gate
  change pc = (if coherent (regs 13) (regs 14) then _ else _) at target
  rw [invalid] at target
  change pc = Wipe.entry at target
  subst pc
  obtain ⟨last, wiped, value, preserved⟩ := Wipe.wipe layout.wipe allowed permits middle
    (saved regs data) (savedPtr.trans pointer)
  have stable := kept.trans preserved
  have pop := pop_refusal layout.popReject regs last _ allowed access
    (intact_refused regs data apart) (stable 2 (.inl rfl))
  have back := return_link layout.returnPC (restored regs last)
  refine ⟨restored regs last, ?_, value, restored_abi stable⟩
  rw [RV32Memory.run_append began]
  refine Eq.trans (RV32Memory.run_append (RV32Memory.lift_run ran allowed (saved regs data)) (720912 + 5)) ?_
  rw [RV32Memory.run_append wiped 5, RV32Memory.run_append pop 1]
  exact RV32Memory.lift_run back allowed _

theorem dispatch {fetch : Fetch} (layout : Layout fetch) (allowed : Writable)
    (regs : Regs) (data : RV32Memory.Bytes) (access : Accessible allowed regs)
    (valid : coherent (regs 13) (regs 14) = true) :
    ∃ final, RV32Memory.run fetch allowed (4 + (Coherent.cost (regs 13) (regs 14) + (18 + 6)))
      ⟨⟨entry, regs⟩, data⟩ = some (⟨⟨finishPC, final⟩, saved regs data⟩ : RV32Memory.Machine) ∧
      ABI regs final ∧ final 10 = regs 10 ∧ final 11 = regs 11 ∧ final 12 = regs 12 ∧
      final 13 = recover (regs 13) (regs 14) ∧
      final 14 = acknowledge standardLimit (regs 13) (regs 14) (regs 15) (regs 16) := by
  have began := enter layout.prologue regs data allowed access
  obtain ⟨⟨pc, middle⟩, ran, target, savedPtr, len, press, left, right, readLeft, readRight, kept⟩ :=
    Coherent.refines fetch (pushed regs) layout.gate
  change pc = (if coherent (regs 13) (regs 14) then _ else _) at target
  rw [valid] at target
  change pc = inlineEntry at target
  subst pc
  obtain ⟨⟨stop, last⟩, executed, finish, ptr, length, button, charged, ticket, preserved⟩ :=
    inline_refines fetch middle layout.ack
  change stop = 0x60074228 at finish
  subst stop
  have stable := kept.trans preserved
  have pop := pop_sign layout.popAccept regs last _ allowed access
    (saved_intact regs data) (stable 2 (.inl rfl))
  have jump := tail_call layout.jump (restored regs last)
  dsimp only at left right readLeft readRight
  refine ⟨tailRegs (restored regs last), ?_, tail_abi (restored_abi stable),
    ptr.trans savedPtr, length.trans len, button.trans press, ?_, ?_⟩
  · rw [RV32Memory.run_append began]
    refine Eq.trans (RV32Memory.run_append (RV32Memory.lift_run ran allowed (saved regs data)) (18 + 6)) ?_
    rw [RV32Memory.run_append (RV32Memory.lift_run executed allowed (saved regs data)) 6,
      RV32Memory.run_append pop 2]
    exact RV32Memory.lift_run jump allowed _
  · rw [left, right] at charged
    exact charged
  · rw [left, right, readLeft, readRight] at ticket
    exact ticket

theorem saved_below (regs : Regs) (data : RV32Memory.Bytes) (apart : Separate regs)
    (addr : UInt32) (below : addr < Wipe.limit) : saved regs data addr = data addr := by
  have different (offset : UInt32) (lo : 4 ≤ offset) (hi : offset < 16) : addr ≠ sp regs + offset := by
    intro same
    rw [same] at below
    exact UInt32.not_lt.mpr (apart offset lo hi) below
  unfold saved
  rw [RV32Word.store_other, RV32Word.store_other, RV32Word.store_other]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    exact different _ (by decide) (by decide)

def Represents (data : RV32Memory.Bytes) (input : Fast.Buf) : Prop :=
  ∀ pos, pos < Fast.arena → data (Wipe.base + UInt32.ofNat pos) = _root_.Spec.Fast.at_ input pos

theorem arena_bound (pos : Nat) (inside : pos < Fast.arena) :
    Wipe.base + UInt32.ofNat pos < Wipe.limit := by
  change pos < 65536 at inside
  have fits : 1627389952 + pos < 1627455488 := Nat.add_lt_add_left inside _
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_ofNat']
  change (1627389952 + pos % 4294967296) % 4294967296 < 1627455488
  rw [Nat.mod_eq_of_lt (Nat.lt_trans inside (by decide : 65536 < 4294967296)),
    Nat.mod_eq_of_lt (Nat.lt_trans fits (by decide : 1627455488 < 4294967296))]
  exact fits

open OracleComp OracleSpec leanSphincs.Model in
theorem handoff (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    {fetch : Fetch} (layout : Layout fetch) (allowed : Writable)
    (regs : Regs) (data : RV32Memory.Bytes) (access : Accessible allowed regs) (apart : Separate regs)
    (input : Fast.Buf) (represented : Represents data input) (pointer : regs 10 = Wipe.base)
    (valid : coherent (regs 13) (regs 14) = true) :
    ∃ final : RV32Memory.Machine,
      RV32Memory.run fetch allowed (4 + (Coherent.cost (regs 13) (regs 14) + (18 + 6)))
        ⟨⟨entry, regs⟩, data⟩ = some final ∧ final.cpu.pc = finishPC ∧ ABI regs final.cpu.regs ∧
      final.cpu.read 10 = Wipe.base ∧ Represents final.data input ∧
      Conforms oracle input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)
        (Fast.finishDemo input (final.cpu.read 11) (final.cpu.read 12) (final.cpu.read 13) (final.cpu.read 14)) := by
  obtain ⟨last, ran, abi, ptr, len, press, high, ticket⟩ := dispatch layout allowed regs data access valid
  refine ⟨_, ran, rfl, abi, ptr.trans pointer, ?_, ?_⟩
  · intro pos inside
    exact (saved_below regs data apart _ (arena_bound pos inside)).trans (represented pos inside)
  · have same : Fast.finishDemo input (last 11) (last 12) (last 13) (last 14) =
        Fast.completeDemo input (regs 11) (regs 12) (regs 13) (regs 14) (regs 15) (regs 16) := by
      rw [len, press, high, ticket, Fast.completeDemo, ite_eq_left valid]
    have result := conforms_complete oracle forward input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)
    dsimp only at result
    rw [← same] at result
    exact result

end LeanKey.Machine.Frame

#print axioms LeanKey.Machine.Frame.intact_refused
#print axioms LeanKey.Machine.Frame.stack_witness
#print axioms LeanKey.Machine.Frame.overlapping_stack
#print axioms LeanKey.Machine.Frame.refusal
#print axioms LeanKey.Machine.Frame.dispatch
#print axioms LeanKey.Machine.Frame.handoff
