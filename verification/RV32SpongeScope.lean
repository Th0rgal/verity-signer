import verification.RV32SqueezeLoop
import verification.RV32SpongeReturn
import LeanNative.Semantics.RV32MemoryLocality

set_option autoImplicit false

namespace LeanKey.Machine.SpongeScope

open LeanNative LeanNative.RV32Memory LeanKey.Fast SqueezeEntry

def inner (addr : UInt32) := decide (Wipe.base ≤ addr ∧ addr < 0x611fff8c)

def Outside (allowed : Writable) (top : UInt32) :=
  ∀ offset : UInt32, 28 ≤ offset → offset < 80 → allowed (top + offset) = false

theorem rom (table : List UInt8) (size : table.length = 176) (addr : UInt32)
    (mapped : table[(addr - 0x60074354).toNat]? ≠ none) : Frame.sampleRam addr = false := by
  rw [Frame.sampleRam, decide_eq_false_iff_not]
  intro inside
  apply mapped
  apply List.getElem?_eq_none
  rw [size, UInt32.toNat_sub_of_le _ _ (UInt32.le_trans (by decide : (0x60074354 : UInt32) ≤ Wipe.base) inside.1)]
  have lo := inside.1
  change 1627389952 ≤ addr.toNat at lo
  simp only [UInt32.reduceToNat]
  omega

theorem region : Wipe.Permits inner ∧ RhoTable.Protected inner ∧ IotaTable.Protected inner ∧
    ∀ addr, inner addr = true → Frame.sampleRam addr = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro addr lo hi; exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  · intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩

theorem witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack inner regs ∧ Outside inner (sp regs) := by
  have position : LaneDispatch.sp regs = 1629486784 := by
    simp [LaneDispatch.sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp,
      Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  have first : FirstLane.Stack inner regs := by
    constructor
    unfold FirstLane.Space XorFrame.Accessible
    change XorFrame.sp (FirstLane.caller regs) = _ at position
    rw [position]
    refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_⟩
    rw [← position]; exact (FirstLane.stack_witness regs top).inner.2.2.2.2.2
  have lane : LaneDispatch.Stack inner regs := by
    refine ⟨first, ?_⟩
    rw [position]; simp only [LaneSweep.parts, List.forall_mem_cons]; decide +kernel
  have eight : EightBytes.Stack inner regs := by
    refine ⟨⟨⟨⟨⟨lane, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    all_goals rw [position]
    all_goals try first | unfold InputGate.Access | unfold ThirdRead.Access | unfold SixthGate.Access
                        | unfold SeventhGate.Access | unfold EighthGate.Access
    all_goals decide +kernel
  have normal := stack_witness regs top
  refine ⟨⟨⟨eight, ?_, normal.prior.apart⟩, ?_, normal.apart⟩, ?_⟩
  · rw [RoundsStack.sp, position]; decide +kernel
  · rw [sp, position]; decide +kernel
  · intro offset lo hi
    rw [sp, position, inner, decide_eq_false_iff_not]
    intro inside
    have small := inside.2
    change 28 ≤ offset.toNat at lo
    change offset.toNat < 80 at hi
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at small
    change (1629486960 + offset.toNat) % 4294967296 < 1629486988 at small
    omega

theorem geometry (regs : Frame.Regs) : sp regs = SpongeFrame.sp (Address.caller regs) := by
  change SpongeFrame.sp (Address.caller regs) + 0xffffff50 + 176 = _
  rw [UInt32.add_assoc, show (0xffffff50 : UInt32) + 176 = 0 from rfl, UInt32.add_zero]

theorem saved {allowed : Writable} {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf} {origin : Machine}
    (entry : FirstBlock.AtXor regs data input origin) (stack : FirstBlock.Stack allowed regs)
    {final : Machine} (unchanged : ∀ off : UInt32, 28 ≤ off → off < 80 →
      final.data (sp regs + off) = origin.data (sp regs + off)) :
    ∃ caller, KeygenSponge.Args caller ∧ caller 2 = Address.caller regs 2 ∧
      sp regs = SpongeFrame.sp caller ∧ SpongeReturn.Intact (sp regs) caller final.data := by
  obtain ⟨_, _, _, middle, before, memory, entered, args, kept, _, cleared, _⟩ := entry
  have callerTop : before 2 = Address.caller regs 2 := by rw [kept 2 (by decide), entered.2.2.1]; rfl
  have same : sp regs = SpongeFrame.sp before := by
    rw [geometry, SpongeFrame.sp, SpongeFrame.sp, callerTop]
  refine ⟨before, args, callerTop, same, ?_⟩
  have unaltered (off : UInt32) (lo : 28 ≤ off) (hi : off < 80) :
      final.data (sp regs + off) = SpongeFrame.saved before memory (sp regs + off) := by
    have large := stack.spongeApart _ lo hi
    rw [← geometry] at large
    rw [unchanged off lo hi, cleared, SpongeClear.cleared, SealRange.erase, ite_eq_right]
    exact fun h => UInt32.not_lt.mpr large (UInt32.lt_trans (show sp regs + off < 1627390152 from h.2) (by decide))
  have word (off : UInt32) (ok : ∀ k : Fin 4, 28 ≤ off + k.val.toUInt32 ∧ off + k.val.toUInt32 < 80) :
      RV32Word.load final.data (sp regs + off) = RV32Word.load (SpongeFrame.saved before memory) (sp regs + off) := by
    have byte (k : Fin 4) := unaltered _ (ok k).1 (ok k).2
    apply RV32Word.load_congr
    · simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using byte 0
    all_goals rw [UInt32.add_assoc]; first | exact byte 1 | exact byte 2 | exact byte 3
  simp (disch := decide +kernel) only [SpongeReturn.Intact, word]
  rw [same]; exact SpongeFrame.saved_intact ..

def Returned (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x60070dd8 ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 2 = Address.caller regs 2 ∧
  Frame.Represents final.data (sponge 31 KeygenSponge.src KeygenSponge.dst (KeygenSponge.prepared input)) ∧
  LaneResume.afterSqueeze (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ caller, KeygenSponge.Args caller ∧ SpongeReturn.Restored final.cpu.regs caller

theorem resume {fetch rom : RV32Leaf.Fetch} (code : SpongeReturn.Code fetch) {allowed localRam : Writable}
    {regs : Frame.Regs} (outer : FirstBlock.Stack allowed regs) (outside : Outside localRam (sp regs))
    (inc : ∀ addr, localRam addr = true → allowed addr = true)
    (protectedBytes : ∀ addr, rom addr ≠ none → allowed addr = false)
    {data : RV32Memory.Bytes} {input : Buf} {origin last : Machine} {cost : Nat}
    (entry : FirstBlock.AtXor regs data input origin) (ran : mappedRun fetch rom localRam cost origin = some last)
    (done : SqueezeLoop.Linked regs input last) :
    ∃ final, mappedRun fetch rom allowed (cost + 16) origin = some final ∧ Returned regs input final ∧
      ∀ addr, localRam addr = false → final.data addr = origin.data addr := by
  have frame := mappedRun_frame ran
  obtain ⟨caller, args, callerTop, same, intact⟩ := saved (final := last) entry outer
    (fun off lo hi => frame _ (outside off lo hi))
  obtain ⟨⟨pc, top, base, rep⟩, source⟩ := done
  have access : SpongeReturn.Access allowed (last.cpu.regs 2) := by
    rw [top, geometry]
    simp only [SpongeReturn.Access, SpongeReturn.reloads, RV32Block.Permits, true_and, and_true]
    exact outer.sponge
  obtain ⟨result, ret, value, restored, abi⟩ := SpongeReturn.restore code allowed last.cpu.regs caller
    last.data access (top.trans same) (by rw [top]; exact intact)
  rw [← pc] at ret
  have body := mappedRun_widen inc protectedBytes ran
  refine ⟨_, (mapped_append body 16).trans (lift_mapped ret rom), ⟨?_, value.trans base,
    restored.trans callerTop, ?_, source, caller, args, abi⟩, frame⟩
  · change caller 1 &&& 0xfffffffe = _; rw [args.1]; rfl
  · rw [sponge, ShortAbsorb.source _ _ _ (by decide)]; exact rep

end LeanKey.Machine.SpongeScope

#print axioms LeanKey.Machine.SpongeScope.region
#print axioms LeanKey.Machine.SpongeScope.rom
#print axioms LeanKey.Machine.SpongeScope.witness
#print axioms LeanKey.Machine.SpongeScope.saved
#print axioms LeanKey.Machine.SpongeScope.resume
