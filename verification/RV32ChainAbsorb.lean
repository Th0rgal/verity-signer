import verification.RV32ChainHash

set_option autoImplicit false

namespace LeanKey.Machine.ChainAbsorb

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast ChainHash

def localRam (addr : UInt32) := decide (Wipe.base ≤ addr ∧ addr < 0x611ffed0)

def Ready (regs : Frame.Regs) (input : Buf) (index : UInt32) (caller origin : Machine) :=
  origin.cpu.pc = 0x600640ee ∧ ShortAbsorb.ArgsFor origin.cpu.regs src 1 ∧
  AtSponge regs input index caller ∧
    Frame.Represents origin.data (zeroF (LaneResume.snapshot caller.data) 0) ∧
    SpongeClear.Ready caller.cpu.regs origin.cpu.regs ∧
    origin.data = SpongeClear.cleared caller.cpu.regs caller.data ∧
    SpongeFrame.Accessible Frame.sampleRam caller.cpu.regs ∧ SpongeFrame.Separate caller.cpu.regs ∧
    SpongeFrame.sp caller.cpu.regs = 0x611ffe80 ∧
    ∀ addr, 0x611ffed0 ≤ addr → origin.data addr = caller.data addr

theorem enter {fetch : Fetch} (code : FirstBlock.Code fetch) {regs : Frame.Regs} {mid : Machine}
    {input : Buf} {index : UInt32} (entry : AtSponge regs input index mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 2450 mid = some final ∧ Ready regs input index mid final := by
  have witness := entry
  obtain ⟨pc, _, dom, source, len, _, _, ptr, rep, _, _, _, _, _, live, _⟩ := entry
  have stack : SpongeFrame.sp mid.cpu.regs = 0x611ffe80 := by rw [SpongeFrame.sp, live.1]; rfl
  have permits : Wipe.Permits localRam := by
    intro addr lo hi; exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  have access : SpongeFrame.Accessible localRam mid.cpu.regs := by
    unfold SpongeFrame.Accessible; rw [stack]; decide +kernel
  have apart : SpongeFrame.Separate mid.cpu.regs := by
    intro off _ small
    rw [stack, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 80 at small
    simp only [Wipe.limit, UInt32.reduceToNat]; omega
  obtain ⟨last, clear, ready, output⟩ := SpongeClear.refines code.clear _ permits
    mid.cpu.regs mid.data access apart _ rep ptr
  change mid.cpu.pc = SpongeFrame.entry at pc
  rw [← pc] at clear
  obtain ⟨final, body, args, kept⟩ := ShortAbsorb.enter code.gate code.short _ _ _
    mid.cpu.regs last _ clear src 1 (by decide) dom source len ready
  have wide := run_widen (b := Frame.sampleRam) (by
    intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩) body
  refine ⟨_, wide, rfl, args, witness, output, kept, rfl, ?_, apart, stack, ?_⟩
  · unfold SpongeFrame.Accessible; rw [stack]; decide +kernel
  · intro addr high; exact run_frame body addr (decide_eq_false (fun h => UInt32.not_lt.mpr high h.2))

end LeanKey.Machine.ChainAbsorb

#print axioms LeanKey.Machine.ChainAbsorb.enter
