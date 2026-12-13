import verification.RV32ExtendAll
import verification.RV32CryptoReturn
import Spec.Fast.Root

set_option autoImplicit false

namespace LeanKey.Machine.SignerEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast KeygenKeep _root_.Spec.Fast

structure Ready (regs : Frame.Regs) (input : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = SignCall.target
  link : final.cpu.regs 1 = SignCall.link
  arena : final.cpu.regs 10 = Wipe.base
  ptr : final.cpu.regs 8 = Wipe.base
  stack : final.cpu.regs 2 = FinishFrame.sp regs
  intact : FinishFrame.Intact regs final.data
  live : ∀ reg : Reg, 20 ≤ reg → reg ≤ 27 → final.cpu.regs reg = regs reg
  rep : Frame.Represents final.data (keygenF input)

theorem intact {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {data : RV32Memory.Bytes} {input : Buf}
    {mid : Machine} (ready : ExtendAll.Returned regs data input mid) : FinishFrame.Intact regs mid.data := by
  obtain ⟨caller, entry, _, high⟩ := ready.frame
  have position : KeygenFrame.sp caller.cpu.regs = top := by
    rw [KeygenFrame.sp, entry.2.2.2.2.1, FinishFrame.sp, layout]; rfl
  have above (addr : UInt32) (bound : 0x611fffd0 ≤ addr) : mid.data addr = caller.data addr := by
    rw [high addr (UInt32.le_trans (by decide) bound)]
    unfold KeygenFrame.saved
    rw [position]
    simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) bound)))) only
      [top, UInt32.reduceAdd, RV32Word.store_other]
  have word (addr : UInt32) (bounds : 0x611fffd0 ≤ addr ∧ 0x611fffd0 ≤ addr+1 ∧
      0x611fffd0 ≤ addr+2 ∧ 0x611fffd0 ≤ addr+3) :
      RV32Word.load mid.data addr = RV32Word.load caller.data addr :=
    RV32Word.load_congr (above _ bounds.1) (above _ bounds.2.1) (above _ bounds.2.2.1) (above _ bounds.2.2.2)
  have saved : FinishFrame.Intact regs caller.data := by
    rw [entry.2.2.2.2.2.2.1]; exact FinishFrame.saved_intact ..
  unfold FinishFrame.Intact FinishFrame.sp at saved ⊢
  rw [layout] at saved ⊢
  simpa (disch := decide +kernel) only [word] using saved

theorem advance {fetch : Fetch} (flag : CryptoFlag.Layout fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (sign : Loaded fetch SignCall.entry SignCall.image) {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0)
    {data : RV32Memory.Bytes} {input : Buf} {mid : Machine} (ready : ExtendAll.Returned regs data input mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 17 mid = some final ∧ Ready regs input final := by
  obtain ⟨middle, ran, kept⟩ := CryptoFlag.run flag.1 runtime Frame.sampleRam (by decide)
    mid.cpu.regs mid.data ready.arena ready.ptr
  have clean : mid.data (Wipe.base + 0x286) = 0 := (ready.rep 646 (by decide)).trans (keygen_spec input).2.1
  have pc : mid.cpu.pc = 0x60073ed6 := ready.pc
  rw [clean, ite_eq_left rfl, ite_eq_left rfl, ← pc] at ran
  obtain ⟨last, call, link, ptr, base, unchanged⟩ := SignCall.call sign middle
  have stableRegs := kept.trans unchanged
  refine ⟨_, (RV32Memory.run_append ran 5).trans (lift_run call Frame.sampleRam mid.data), rfl, link, ptr,
    base, (stableRegs 2 (by decide)).trans ready.stack, intact (mid := mid) layout ready, ?_, ready.rep⟩
  obtain ⟨caller, entry, abi, _⟩ := ready.frame
  intro reg lo hi
  have bound := Fin.le_trans (by decide : (19 : Reg) ≤ 20) lo
  exact ((restored abi).trans (stable stableRegs) reg bound hi).trans
    (entry.2.2.2.2.2.1 reg (.inr (.inr ⟨lo, hi⟩)))

end LeanKey.Machine.SignerEntry

#print axioms LeanKey.Machine.SignerEntry.intact
#print axioms LeanKey.Machine.SignerEntry.advance
