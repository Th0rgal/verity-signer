import verification.RV32FullBlocks
import verification.RV32SqueezeFull
import verification.RV32SpongeScope

set_option autoImplicit false
namespace LeanKey.Machine.LeafSqueeze
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

abbrev top := SqueezeEntry.sp LeafSeed.layoutRegs
abbrev Linked (tail : Buf) := Permutation.Linked LeafSeed.layoutRegs LeafFinal.dst
  (xorLanes LeafFinal.src 1 true 680 tail 0)

def output (tail : Buf) := squeezeF LeafFinal.dst (FullBlocks.tailHash tail) 0 0 (by decide)

theorem squeeze {f rom} (code : SqueezeFull.Code f rom) (space : FullBlock.Space rom)
    {tail mid} (linked : Linked tail mid) :
    ∃ steps last, mappedRun f rom LeafSeed.inner steps mid = some last ∧
      SqueezeLoop.Exit top (output tail) last := by
  obtain ⟨next,setup,ready⟩ := SqueezeEntry.advance code.setup space.stack (by decide) linked
  obtain ⟨steps,last,ran,done_⟩ := SqueezeFull.refines code LeafSeed.region.1 space ready
  exact ⟨_,last,(mapped_append (lift_mapped setup rom) steps).trans ran,done_⟩

structure Returned (caller : Frame.Regs) (tail : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x6006a814
  base : final.cpu.regs 10 = Wipe.base
  stack : final.cpu.regs 2 = caller 2
  abi : SpongeReturn.Restored final.cpu.regs caller
  rep : Frame.Represents final.data (output tail)

private theorem frame {caller : Frame.Regs} (position : SpongeFrame.sp caller = 0x611fff30) :
    SpongeFrame.Separate caller ∧ SpongeFrame.Accessible Frame.sampleRam caller := by
  constructor
  · intro off _ small
    rw [position,UInt32.le_iff_toNat_le,UInt32.toNat_add]
    change off.toNat < 80 at small
    simp only [Wipe.limit,UInt32.reduceToNat]; omega
  · unfold SpongeFrame.Accessible; rw [position]; decide +kernel

/-- Local entry when the caller can already identify the saved frame at the permutation
    return. Only the 52 saved bytes are compared with the post-clear memory. -/
theorem fromFrame {f rom} (code : SqueezeFull.Code f rom) (pop : SpongeReturn.Code f)
    (space : FullBlock.Space rom) (protectedBytes : ∀ a, rom a ≠ none → Frame.sampleRam a = false)
    {caller mid : Machine} {tail : Buf} (position : SpongeFrame.sp caller.cpu.regs = 0x611fff30)
    (link : caller.cpu.regs 1 = 0x6006a814) (linked : Linked tail mid)
    (saved : ∀ off : UInt32, 28 ≤ off → off < 80 → mid.data (top+off) =
      SpongeClear.cleared caller.cpu.regs caller.data (top+off)) :
    ∃ steps final, mappedRun f rom Frame.sampleRam (steps+16) mid = some final ∧
      Returned caller.cpu.regs tail final ∧ ∀ a, LeafSeed.inner a = false → final.data a = mid.data a := by
  obtain ⟨steps,last,ran,pc,stack,base,rep⟩ := squeeze code space linked
  obtain ⟨apart,access⟩ := frame position
  have same : top = SpongeFrame.sp caller.cpu.regs := position.symm
  have keep := mappedRun_frame ran
  have intact := SpongeScope.saved (origin := ⟨caller.cpu,SpongeClear.cleared caller.cpu.regs caller.data⟩)
    (final := last) same apart rfl (fun off lo hi =>
      (keep _ (LeafSeed.space.2 off lo hi)).trans (saved off lo hi))
  have can : SpongeReturn.Access Frame.sampleRam (last.cpu.regs 2) := by
    rw [stack,same]
    simp only [SpongeReturn.Access,SpongeReturn.reloads,RV32Block.Permits,true_and,and_true]
    exact access
  obtain ⟨r,returned,ptr,sp,abi⟩ := SpongeReturn.restore pop Frame.sampleRam last.cpu.regs caller.cpu.regs
    last.data can (stack.trans same) (stack ▸ intact)
  rw [← pc] at returned
  refine ⟨steps,_,(mapped_append (mappedRun_widen LeafSeed.region.2.2.2 protectedBytes ran) 16).trans
    (lift_mapped returned rom),⟨?_,ptr.trans base,sp,abi,rep⟩,keep⟩
  change caller.cpu.regs 1 &&& 0xfffffffe = _
  rw [link]; rfl

end LeanKey.Machine.LeafSqueeze
#print axioms LeanKey.Machine.LeafSqueeze.squeeze
#print axioms LeanKey.Machine.LeafSqueeze.fromFrame
