import verification.RV32ChainAbsorb
import verification.RV32ChainResume

set_option autoImplicit false

namespace LeanKey.Machine.ChainLoop

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def layoutRegs := Frame.sampleRegs 0x611fff00
def inner := SqueezeSpace.window 0x611ffdd0

theorem space : SqueezeEntry.Stack inner layoutRegs ∧ SpongeScope.Outside inner (SqueezeEntry.sp layoutRegs) :=
  SpongeScope.layout layoutRegs _ rfl (.inr (.inr (.inl rfl)))

theorem region : Wipe.Permits inner ∧ RhoTable.Protected inner ∧ IotaTable.Protected inner ∧
    ∀ addr, inner addr = true → Frame.sampleRam addr = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro addr lo hi; exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  · intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩

theorem project {outer index caller origin} (ready : ChainAbsorb.Ready outer index caller origin) :
    FirstLane.Entry .chain layoutRegs ChainHash.dst (LaneResume.snapshot caller.data) origin := by
  obtain ⟨pc, args, entry, rep, kept, _, _, _, position, _⟩ := ready
  obtain ⟨_, _, _, _, _, dst, len, _⟩ := entry
  obtain ⟨stack, _, _, _, _, _, _, offset, size⟩ := kept
  exact ⟨pc, args, rep, stack.trans position, offset.trans dst, size.trans len⟩

def InnerRun (fetch rom : Fetch) :=
  ∀ {outer index caller origin}, ChainAbsorb.Ready outer index caller origin →
    ∃ steps final, mappedRun fetch rom inner steps origin = some final ∧
      SqueezeLoop.Exit (SqueezeEntry.sp layoutRegs)
        (sponge 1 ChainHash.src ChainHash.dst (LaneResume.snapshot caller.data)) final

structure Code (fetch : Fetch) : Prop where
  block : FirstBlock.Code fetch
  word : ChainWord.Code fetch
  call : ChainCall.Code fetch
  back : ChainCall.BackCode fetch
  pop : ChainFrame.ReturnCode fetch
  finish : SpongeReturn.Code fetch

theorem hash {fetch rom : Fetch} (code : Code fetch) (body : InnerRun fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {outer : Machine} {index : UInt32} {caller : Machine}
    (entry : ChainHash.AtSponge outer index caller) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps caller = some final ∧ ChainResume.Post caller final := by
  obtain ⟨origin, clear, ready⟩ := ChainAbsorb.enter code.block entry
  obtain ⟨cost, last, ran, exit⟩ := body ready
  obtain ⟨_, _, _, _, _, cleared, access, apart, stack, above⟩ := ready
  have inc : ∀ addr, inner addr = true → Frame.sampleRam addr = true := by
    intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  have same : SqueezeEntry.sp layoutRegs = SpongeFrame.sp caller.cpu.regs := stack.symm
  obtain ⟨final, full, pc, base, top, rep, abi, frame⟩ := SpongeScope.restore code.finish space.2 inc
    protectedBytes same apart access cleared ran exit
  refine ⟨_, final, (mapped_append (lift_mapped clear rom) (cost + 16)).trans full,
    ⟨?_, base, top, abi, rep, ?_⟩⟩
  · rw [pc, entry.2.1]; rfl
  · intro addr high
    exact (frame _ (decide_eq_false (fun h => UInt32.not_lt.mpr high
      (UInt32.lt_trans h.2 (by decide))))).trans (above addr high)

theorem run {fetch rom : Fetch} (code : Code fetch) (body : InnerRun fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {outer : Machine} {index : UInt32} {mid : Machine}
    (ready : ChainEntry.Ready outer index mid) (active : index < 15) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧ ChainResume.Result outer final := by
  obtain ⟨caller, setup, entry⟩ := ChainHash.invoke code.word code.call code.block.clear.runtime ready active
  obtain ⟨cost, last, ran, post⟩ := hash code body protectedBytes entry
  have prefixRun := (mapped_append (lift_mapped setup rom) cost).trans ran
  have next := ChainResume.resume code.back code.pop entry active post
  by_cases more : index + 1 < 15
  · rw [ite_eq_left more] at next
    obtain ⟨start, back, live⟩ := next
    obtain ⟨steps, final, rest, done⟩ := run code body protectedBytes live more
    have through := (mapped_append prefixRun 3).trans (lift_mapped back rom)
    exact ⟨_, final, (mapped_append through steps).trans rest, done⟩
  · rw [ite_eq_right more] at next
    obtain ⟨final, ret, done⟩ := next
    exact ⟨_, final, (mapped_append prefixRun 18).trans (lift_mapped ret rom), done⟩
termination_by 15 - index.toNat
decreasing_by
  change index.toNat < 15 at active
  simp only [UInt32.toNat_add, UInt32.reduceToNat]
  omega

theorem refines {fetch rom : Fetch} (frame : ChainFrame.Code fetch) (setup : ChainSetup.Code fetch)
    (code : Code fetch) (body : InnerRun fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {caller : Machine} (args : ChainEntry.Args caller) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps caller = some final ∧
      ChainResume.Result caller final := by
  obtain ⟨mid, start, ready⟩ := ChainEntry.enter frame setup args
  obtain ⟨steps, final, rest, done⟩ := run code body protectedBytes ready (by decide)
  exact ⟨_, final, (mapped_append (lift_mapped start rom) steps).trans rest, done⟩

end LeanKey.Machine.ChainLoop

#print axioms LeanKey.Machine.ChainLoop.space
#print axioms LeanKey.Machine.ChainLoop.region
#print axioms LeanKey.Machine.ChainLoop.project
#print axioms LeanKey.Machine.ChainLoop.hash
#print axioms LeanKey.Machine.ChainLoop.run
#print axioms LeanKey.Machine.ChainLoop.refines
