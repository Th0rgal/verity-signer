import verification.RV32SqueezeFull
import verification.RV32SqueezeSpace
import verification.RV32SpongeReturn
import LeanNative.Semantics.RV32MemoryLocality

set_option autoImplicit false

namespace LeanKey.Machine.SpongeScope

open LeanNative LeanNative.RV32Memory LeanKey.Fast SqueezeEntry

open SqueezeSpace (window)

def inner := window 0x611ffec0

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

theorem layout (regs : Frame.Regs) (lane : UInt32) (position : LaneDispatch.sp regs = lane)
    (sites : SqueezeSpace.Site lane) :
    Stack (window lane) regs ∧ Outside (window lane) (sp regs) := by
  refine ⟨⟨SqueezeSpace.rounds false position sites, ?_, ?_⟩, ?_⟩
  · rw [sp, position]; rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro off _ small; rw [sp, position]
    rcases sites with rfl | rfl | rfl | rfl <;> simp only [Wipe.limit, UInt32.reduceAdd, UInt32.le_iff_toNat_le,
      UInt32.toNat_add, UInt32.reduceToNat, UInt32.lt_iff_toNat_lt] at * <;> omega
  · intro off lo hi; rw [sp, position, window, decide_eq_false_iff_not]
    rcases sites with rfl | rfl | rfl | rfl <;> simp only [UInt32.reduceAdd, UInt32.le_iff_toNat_le,
      UInt32.toNat_add, UInt32.reduceToNat, UInt32.lt_iff_toNat_lt] at * <;> omega

theorem witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack inner regs ∧ Outside inner (sp regs) := by
  apply layout regs _ _ (.inl rfl)
  simp [LaneDispatch.sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp,
    Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]

theorem geometry (regs : Frame.Regs) : sp regs = SpongeFrame.sp (Address.caller regs) := by
  change SpongeFrame.sp (Address.caller regs) + 0xffffff50 + 176 = _
  rw [UInt32.add_assoc, show (0xffffff50 : UInt32) + 176 = 0 from rfl, UInt32.add_zero]

theorem saved {regs before : Frame.Regs} {memory : RV32Memory.Bytes} {origin : Machine}
    (same : sp regs = SpongeFrame.sp before) (apart : SpongeFrame.Separate before)
    (cleared : origin.data = SpongeClear.cleared before memory)
    {final : Machine} (unchanged : ∀ off : UInt32, 28 ≤ off → off < 80 →
      final.data (sp regs + off) = origin.data (sp regs + off)) :
    SpongeReturn.Intact (sp regs) before final.data := by
  have unaltered (off : UInt32) (lo : 28 ≤ off) (hi : off < 80) :
      final.data (sp regs + off) = SpongeFrame.saved before memory (sp regs + off) := by
    have large := apart _ lo hi
    rw [← same] at large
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

theorem restore {fetch rom : RV32Leaf.Fetch} (code : SpongeReturn.Code fetch) {allowed localRam : Writable}
    {regs caller : Frame.Regs} (outside : Outside localRam (sp regs))
    (inc : ∀ addr, localRam addr = true → allowed addr = true)
    (protectedBytes : ∀ addr, rom addr ≠ none → allowed addr = false)
    {data : RV32Memory.Bytes} {output : Buf} {origin last : Machine} {cost : Nat}
    (same : sp regs = SpongeFrame.sp caller) (apart : SpongeFrame.Separate caller)
    (available : SpongeFrame.Accessible allowed caller) (cleared : origin.data = SpongeClear.cleared caller data)
    (ran : mappedRun fetch rom localRam cost origin = some last) (done : SqueezeLoop.Exit (sp regs) output last) :
    ∃ final, mappedRun fetch rom allowed (cost + 16) origin = some final ∧
      final.cpu.pc = caller 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 2 = caller 2 ∧
      Frame.Represents final.data output ∧ SpongeReturn.Restored final.cpu.regs caller ∧
      ∀ addr, localRam addr = false → final.data addr = origin.data addr := by
  have frame := mappedRun_frame ran
  have intact := saved (final := last) same apart cleared
    (fun off lo hi => frame _ (outside off lo hi))
  obtain ⟨pc, top, base, rep⟩ := done
  have access : SpongeReturn.Access allowed (last.cpu.regs 2) := by
    rw [top, same]
    simp only [SpongeReturn.Access, SpongeReturn.reloads, RV32Block.Permits, true_and, and_true]
    exact available
  obtain ⟨result, ret, value, restored, abi⟩ := SpongeReturn.restore code allowed last.cpu.regs caller
    last.data access (top.trans same) (by rw [top]; exact intact)
  rw [← pc] at ret
  have body := mappedRun_widen inc protectedBytes ran
  exact ⟨_, (mapped_append body 16).trans (lift_mapped ret rom), rfl, value.trans base, restored, rep, abi, frame⟩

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
    (done : SqueezeLoop.Exit (sp regs) (sponge 31 KeygenSponge.src KeygenSponge.dst (KeygenSponge.prepared input)) last) :
    ∃ final, mappedRun fetch rom allowed (cost + 16) origin = some final ∧ Returned regs input final ∧
      (∀ addr, localRam addr = false → final.data addr = origin.data addr) ∧
      ∃ middle before memory, AddressEntry regs data input middle ∧ Preserved middle.cpu.regs before ∧
        origin.data = SpongeClear.cleared before memory ∧
        (∀ addr, Wipe.limit ≤ addr → memory addr = AddressFrame.saved middle.cpu.regs middle.data addr) ∧
        SpongeReturn.Restored final.cpu.regs before := by
  obtain ⟨_, _, _, middle, before, memory, entered, args, kept, _, cleared, high⟩ := entry
  have callerTop : before 2 = Address.caller regs 2 := by rw [kept 2 (by decide), entered.2.2.1]; rfl
  have same : sp regs = SpongeFrame.sp before := by rw [geometry, SpongeFrame.sp, SpongeFrame.sp, callerTop]
  have eq := (geometry regs).symm.trans same
  have apart : SpongeFrame.Separate before := by unfold SpongeFrame.Separate; rw [← eq]; exact outer.spongeApart
  have access : SpongeFrame.Accessible allowed before := by unfold SpongeFrame.Accessible; rw [← eq]; exact outer.sponge
  obtain ⟨final, full, pc, base, top, rep, abi, frame⟩ := restore code outside inc protectedBytes same apart access cleared ran done
  refine ⟨final, full, ⟨?_, base, top.trans callerTop, rep, ?_, before, args, abi⟩, frame,
    middle, before, memory, entered, kept, cleared, high, abi⟩
  · rw [pc, args.1]; rfl
  · rw [LaneResume.recover rep, KeygenSponge.source]; rfl

end LeanKey.Machine.SpongeScope

#print axioms LeanKey.Machine.SpongeScope.region
#print axioms LeanKey.Machine.SpongeScope.rom
#print axioms LeanKey.Machine.SpongeScope.witness
#print axioms LeanKey.Machine.SpongeScope.saved
#print axioms LeanKey.Machine.SpongeScope.restore
#print axioms LeanKey.Machine.SpongeScope.resume
