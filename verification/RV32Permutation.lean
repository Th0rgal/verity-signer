import verification.RV32RoundTheta
import verification.RV32ChiKeep
import verification.RV32Iota
import verification.RV32RoundsExit

set_option autoImplicit false

namespace LeanKey.Machine.Permutation

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast RoundsStack RoundState

structure Code (fetch rom : Fetch) : Prop where
  theta : RoundTheta.Code fetch
  pi : PiSweep.Code fetch rom
  head : ChiHead.Code fetch
  write : ChiHeadStores.Code fetch
  chi : ChiSweep.Code fetch
  iota : IotaDispatch.Code fetch rom
  stores : IotaStores.Code fetch

def mixed (input : Input) := chiF (trp input.buf 0) 0
def updated (input : Input) := Iota.updateLane (mixed input) input.round

theorem step {fetch rom : Fetch} (code : Code fetch rom) {allowed : Writable}
    (safe : RhoTable.Protected allowed) (constants : IotaTable.Protected allowed)
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Input} {mid : Machine} (ready : RoundBegin.Entry (sp regs) input mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
      Iota.Exit (sp regs) input.round (mixed input) final ∧ FrameWords (sp regs) input.caller final.data := by
  obtain ⟨scratch, first, theta⟩ := RoundTheta.advance code.theta permits stack ready
  obtain ⟨cost, permuted, piRun, advanced, piKept⟩ := PiSweep.advance code.pi safe permits stack theta
  obtain ⟨combined, chiRun, chiKept, exit, spills⟩ := ChiKeep.advance code.head code.write code.chi
    permits stack advanced
  have words := transfer theta.2.2.2.2.2.1 exit.2.2.2.1 (RoundKeep.trans piKept chiKept)
  have slots : IotaDispatch.Slots (sp regs) input.round combined.data :=
    ⟨words.1.2.1.1, words.1.2.1.2.1, words.1.2.1.2.2.1, words.1.2.1.2.2.2, words.2⟩
  obtain ⟨steps, final, iotaRun, result, kept⟩ := Iota.refines code.iota code.stores constants permits
    stack input.round exit spills slots
  have rotated := (mapped_append (lift_mapped first rom) cost).trans piRun
  have prior := (mapped_append rotated 9506).trans (lift_mapped chiRun rom)
  refine ⟨_, final, (mapped_append prior steps).trans iotaRun, result, ?_⟩
  simpa (disch := decide) only [FrameWords, Pointers, Constants, RoundsSaves.Saved, kept] using words.1

def Exit (top : UInt32) (caller : Frame.Regs) (buf : Buf) (final : Machine) :=
  final.cpu.pc = 0x6006258a ∧ final.cpu.regs 2 = top ∧ final.cpu.regs 24 = Wipe.base ∧
  Frame.Represents final.data buf ∧ RoundsSaves.Saved top final.data caller

theorem refines {fetch rom : Fetch} (code : Code fetch rom) {allowed : Writable}
    (safe : RhoTable.Protected allowed) (constants : IotaTable.Protected allowed)
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Input} {mid : Machine} (ready : RoundBegin.Entry (sp regs) input mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
      Exit (sp regs) input.caller (roundsF input.buf input.round.val.toUInt32) final := by
  obtain ⟨cost, next, ran, ⟨pc, top, base, tag, count, rep⟩, words⟩ := step code safe constants permits stack ready
  have active : ∀ index : Fin 24, index.val.toUInt32 < 24 := by decide +kernel
  rw [roundsF, ite_eq_left (active input.round)]
  change ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
    Exit (sp regs) input.caller (roundsF (updated input) (input.round.val.toUInt32 + 1)) final
  by_cases more : input.round.val + 1 < 24
  · let succ : Input := ⟨updated input, ⟨input.round.val + 1, more⟩, input.caller⟩
    have inc : succ.round.val.toUInt32 = input.round.val.toUInt32 + 1 := UInt32.ofNat_add _ 1
    have earlier : ∀ index : Fin 24, index.val + 1 < 24 → index.val.toUInt32 + 1 ≠ 24 := by decide +kernel
    rw [ite_eq_right (earlier input.round more)] at pc
    have entry : RoundBegin.Entry (sp regs) succ next := ⟨pc, top, base, tag, count.trans inc.symm, rep, words⟩
    obtain ⟨steps, final, rest, done⟩ := refines code safe constants permits stack entry
    rw [← inc]
    exact ⟨_, final, (mapped_append ran steps).trans rest, done⟩
  · have last : ∀ index : Fin 24, ¬ index.val + 1 < 24 → index.val.toUInt32 + 1 = 24 := by decide +kernel
    rw [ite_eq_left (last input.round more)] at pc
    rw [last input.round more, roundsF, ite_eq_right (by decide)]
    exact ⟨cost, next, ran, pc, top, base, rep, words.2.2⟩
termination_by 24 - input.round.val
decreasing_by omega

def Returned (caller : Frame.Regs) (buf : Buf) (final : Machine) :=
  final.cpu.pc = caller 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
  final.cpu.regs 2 = caller 2 ∧ RoundsExit.Restored final.cpu.regs caller ∧
  Frame.Represents final.data (permute buf)

theorem call {fetch rom : Fetch} (setup : RoundsSetup.Code fetch) (code : Code fetch rom)
    (pop : RoundsReturn.Code fetch) {allowed : Writable} (safe : RhoTable.Protected allowed)
    (constants : IotaTable.Protected allowed) (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {mid : Machine} {buf : Buf} {caller : Frame.Regs}
    (pc : mid.cpu.pc = 0x6006248e) (top : mid.cpu.regs 2 = sp regs)
    (base : mid.cpu.regs 10 = Wipe.base) (zero : mid.cpu.regs 11 = 0)
    (rep : Frame.Represents mid.data buf) (saved : RoundsSaves.Saved (sp regs) mid.data caller)
    (frame : sp regs = caller 2 - 432) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧ Returned caller buf final := by
  obtain ⟨_, init, ready⟩ := RoundBegin.setup setup stack pc top base zero rep saved
  obtain ⟨cost, _, body, exit, spEq, ptr, permuted, intact⟩ := refines code safe constants permits stack ready
  obtain ⟨final, ret, link, result, restored, abi, same⟩ := RoundsExit.advance pop stack exit spEq frame ptr intact
  have ran := (mapped_append (lift_mapped init rom) cost).trans body
  refine ⟨_, final, (mapped_append ran 17).trans (lift_mapped ret rom), link, result, restored, abi, ?_⟩
  rw [same]; exact permuted

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x600657ea ∧ final.cpu.regs 2 = LaneDispatch.sp regs + 176 ∧
  final.cpu.regs 10 = Wipe.base ∧ LaneResume.afterPermute (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ caller, Absorbed.AtRounds regs input caller ∧ Returned caller.cpu.regs
    (xorLanes KeygenSponge.src 31 true 0 (LaneDispatch.state input) 0) final

theorem advance {fetch rom : Fetch} (setup : RoundsSetup.Code fetch) (code : Code fetch rom)
    (pop : RoundsReturn.Code fetch) {allowed : Writable} (safe : RhoTable.Protected allowed)
    (constants : IotaTable.Protected allowed) (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {mid : Machine} {input : Buf} (ready : RoundsEntry.Ready regs input mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧ Linked regs input final := by
  obtain ⟨caller, prior, _, saved, link⟩ := RoundsSaves.entry ready
  obtain ⟨pc, _, top, base, zero, _, rep, keygen, _⟩ := ready
  have frame : sp regs = caller.cpu.regs 2 - 432 := by rw [prior.2.2.1]; rfl
  obtain ⟨steps, final, ran, done⟩ := call setup code pop safe constants permits stack pc top base zero rep saved frame
  refine ⟨steps, final, ran, done.1.trans (by rw [link]; rfl), done.2.2.1.trans prior.2.2.1,
    done.2.1, ?_, caller, prior, done⟩
  rw [LaneResume.recover rep] at keygen
  rw [LaneResume.recover done.2.2.2.2]
  exact keygen

theorem squeezeArgs {regs : Frame.Regs} {input : Buf} {final : Machine}
    (linked : Linked regs input final) : final.cpu.regs 18 = 432 ∧ final.cpu.regs 24 = 50 := by
  obtain ⟨_, _, _, _, caller, prior, _, _, _, restored, _⟩ := linked
  obtain ⟨_, _, _, _, _, _, _, dst, len⟩ := prior
  obtain ⟨_, _, _, off, _, _, _, _, _, size, _⟩ := restored
  exact ⟨off.trans dst, size.trans len⟩

end LeanKey.Machine.Permutation

#print axioms LeanKey.Machine.Permutation.step
#print axioms LeanKey.Machine.Permutation.refines
#print axioms LeanKey.Machine.Permutation.call
#print axioms LeanKey.Machine.Permutation.advance
#print axioms LeanKey.Machine.Permutation.squeezeArgs
