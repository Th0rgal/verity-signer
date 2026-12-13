import verification.RV32Decision
import verification.RV32KeygenFrame
import verification.RV32KeygenInit

set_option autoImplicit false

namespace LeanKey.Machine

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream
open _root_.Spec.Fast

theorem Frame.store_byte {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (off : UInt32) (value : UInt8) (bound : off.toNat < arena) :
    Frame.Represents (RV32Memory.put data (Wipe.base + off) value) (store input off value) := by
  intro pos inside
  rw [store_at input off value bound, RV32Memory.put, rep pos inside]
  have same : Wipe.base + UInt32.ofNat pos = Wipe.base + off ↔ off.toNat = pos := by
    change pos < 65536 at inside
    change off.toNat < 65536 at bound
    rw [← UInt32.toNat_inj, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat']
    change (1627389952 + pos % 4294967296) % 4294967296 =
      (1627389952 + off.toNat) % 4294967296 ↔ _
    rw [Nat.mod_eq_of_lt (by omega : pos < 4294967296), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.add_left_cancel_iff, eq_comm]
  simp only [same]

def AddressEntry (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = KeygenInit.target ∧ KeygenInit.Args final.cpu.regs ∧
  final.cpu.regs 2 = FinishFrame.sp regs + 0xfffffff0 ∧ Message.Kept regs final.cpu.regs ∧
  Frame.Represents final.data (store input 646 0) ∧
  ∃ middle, KeygenEntry regs data input middle ∧
    final.data = RV32Memory.put (KeygenFrame.saved middle.cpu.regs middle.data) (Wipe.base + 646) 0 ∧
    Preserved (KeygenFrame.pushed middle.cpu.regs) final.cpu.regs

theorem address_entry {fetch : Fetch} (code : Message.Layout fetch) (reject : Reject.Layout fetch)
    (call : Loaded fetch KeygenCall.entry KeygenCall.image)
    (header : Loaded fetch KeygenCall.target KeygenFrame.header)
    (body : Loaded fetch KeygenInit.entry KeygenInit.image)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : Frame.Accessible allowed regs) (apart : Frame.Separate regs)
    (deeper : FinishFrame.Accessible allowed regs) (separate : FinishFrame.Separate regs)
    (third : KeygenFrame.Accessible allowed (FinishFrame.pushed regs))
    (disjoint : KeygenFrame.Separate (FinishFrame.pushed regs))
    (input : Buf) (represented : Frame.Represents data input) (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        AddressEntry regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, middle, ran, result⟩ := decision code reject call allowed permits regs data access apart
    deeper separate input represented ptr
  rcases result with ⟨authorized, entry⟩ | denied
  · obtain ⟨⟨pc, current⟩, memory⟩ := middle
    have ⟨target, _, arg, _, stack, kept, _, intact⟩ := entry
    change pc = KeygenCall.target at target
    subst pc
    change current 2 = FinishFrame.sp regs at stack
    have eq : KeygenFrame.sp current = KeygenFrame.sp (FinishFrame.pushed regs) := by
      unfold KeygenFrame.sp; rw [stack]; rfl
    have available : KeygenFrame.Accessible allowed current := by
      unfold KeygenFrame.Accessible; rw [eq]; exact third
    have safe : KeygenFrame.Separate current := by
      unfold KeygenFrame.Separate; rw [eq]; exact disjoint
    have pushed := KeygenFrame.enter header current memory allowed available
    have saved : Frame.Represents (KeygenFrame.saved current memory) input := by
      intro pos inside
      rw [KeygenFrame.saved_below current memory safe _ (Frame.arena_bound pos inside)]
      exact intact pos inside
    obtain ⟨last, initialized, args, stable⟩ := KeygenInit.init body code.frame.wipe.runtime
      (KeygenFrame.pushed current) arg (KeygenFrame.saved current memory) allowed permits
    have first := (RV32Memory.run_append ran 5).trans pushed
    refine ⟨steps + 5 + 22, _, (RV32Memory.run_append first 22).trans initialized,
      .inl ⟨authorized, rfl, args, ?_, ?_, Frame.store_byte saved 646 0 (by decide), ⟨_, entry, rfl, stable⟩⟩⟩
    · exact (stable 2 (.inl rfl)).trans (congrArg (· + (0xfffffff0 : UInt32)) stack)
    · apply Reject.kept_after _ stable
      intro reg member
      have other : reg ≠ 2 := by
        intro same; subst reg; revert member; decide
      exact (KeygenFrame.pushed_other current reg other).trans (kept reg member)
  · exact ⟨_, _, ran, .inr denied⟩

theorem keygen_stack_witness :
    let regs := FinishFrame.pushed (Frame.sampleRegs 0x611ffff0)
    KeygenFrame.Accessible Frame.sampleRam regs ∧ KeygenFrame.Separate regs := by
  intro regs
  constructor
  · unfold KeygenFrame.Accessible; decide +kernel
  · intro offset hi
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
    rw [UInt32.lt_iff_toNat_lt] at hi
    change offset.toNat < 16 at hi
    have top : (KeygenFrame.sp regs).toNat = 1629487040 := by decide +kernel
    rw [top]
    change 1627455488 ≤ (1629487040 + offset.toNat) % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]; omega

end LeanKey.Machine

#print axioms LeanKey.Machine.Frame.store_byte
#print axioms LeanKey.Machine.address_entry
#print axioms LeanKey.Machine.keygen_stack_witness
