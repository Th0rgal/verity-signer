import verification.RV32SpongeScope
import verification.RV32LeavesCall
import verification.RV32LeavesFrame
import verification.RV32LeavesSetup

set_option autoImplicit false

namespace LeanKey.Machine.LeavesEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  call : LeavesCall.Code fetch
  frame : LeavesFrame.Code fetch
  setup : LeavesSetup.Code fetch
  addressCall : LeavesSetup.CallCode fetch
  addressBody : Address.Code fetch

def saves (allowed : Writable) (addr : UInt32) := allowed addr && decide (Wipe.limit ≤ addr)

def sp (regs : Frame.Regs) := Address.caller regs 2 - 64

def below (allowed : Writable) (regs : Frame.Regs) (addr : UInt32) :=
  allowed addr && decide (addr < sp regs)

def leafRegs (regs : Frame.Regs) := LeavesSetup.callRegisters (LeavesSetup.registers (LeavesFrame.pushed regs))

structure Stack (allowed : Writable) (regs : Frame.Regs) : Prop where
  frame : LeavesFrame.Access (saves allowed) (sp regs)
  scratch : wordAllowed (saves allowed) (sp regs + 8) = true
  access : AddressFrame.Accessible (below allowed regs) (LeavesFrame.pushed (Address.caller regs))
  high : Wipe.limit ≤ sp regs
  apart : AddressFrame.Separate (LeavesFrame.pushed (Address.caller regs))

theorem witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) : Stack Frame.sampleRam regs := by
  have position : sp regs = 0x611fff80 := by
    simp [sp, Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  have addr : AddressFrame.sp (LeavesFrame.pushed (Address.caller regs)) = 0x611fff50 := by
    change sp regs + 0xffffffd0 = _; rw [position]; rfl
  constructor
  · rw [position]; unfold LeavesFrame.Access; decide +kernel
  · rw [position]; decide +kernel
  · unfold AddressFrame.Accessible below; rw [addr, position]; decide +kernel
  · rw [position]; decide
  · intro off _ small
    rw [addr, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 48 at small
    change 1627455488 ≤ (1629486928 + off.toNat) % 4294967296
    omega

def hashed (input : Buf) := sponge 31 KeygenSponge.src KeygenSponge.dst (KeygenSponge.prepared input)

def AtAddress (regs : Frame.Regs) (input : Buf) (mid : Machine) :=
  mid.cpu.pc = KeygenInit.target ∧ Frame.Represents mid.data (hashed input) ∧
  ∃ caller, LeavesCall.Args caller ∧ caller 2 = Address.caller regs 2 ∧
    mid.cpu.regs = leafRegs caller ∧ LeavesFrame.Intact caller mid.data ∧
    RV32Word.load mid.data (sp regs + 8) = 0xffff0011

theorem enter {fetch : Fetch} (code : Code fetch) {allowed : Writable} {regs : Frame.Regs}
    (stack : Stack allowed regs) {input : Buf} {mid : Machine} (returned : SpongeScope.Returned regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 51 mid = some final ∧ AtAddress regs input final := by
  obtain ⟨pc, ptr, top, rep, _⟩ := returned
  obtain ⟨caller, ran, args, _, kept⟩ := LeavesCall.run code.call mid.cpu.regs ptr
  have callerTop := (kept 2 (by decide)).trans top
  have position : LeavesFrame.sp caller = sp regs := congrArg (· - 64) callerTop
  have active : caller 15 < caller 14 := by
    obtain ⟨_, _, _, _, _, _, count, idx⟩ := args
    rw [count, idx]; decide
  have push := LeavesFrame.run code.frame (saves allowed) caller mid.data active (by rw [position]; exact stack.frame)
  have store := LeavesSetup.run code.setup (saves allowed) (LeavesFrame.pushed caller)
    (LeavesFrame.saved caller mid.data) (by
      change wordAllowed _ (LeavesFrame.sp caller + 8) = true
      rw [position]; exact stack.scratch)
  have spills := (RV32Memory.run_append push 19).trans store
  have above := run_frame spills
  have frame := run_widen (b := allowed) (fun _ ok => (Bool.and_eq_true _ _ |>.mp ok).1) spills
  rw [← pc] at ran
  have init := (RV32Memory.run_append (lift_run ran allowed mid.data) 34).trans frame
  have body := (RV32Memory.run_append init 8).trans (LeavesSetup.callRun code.addressCall allowed _ _)
  refine ⟨_, body, rfl, ?_, caller, args, callerTop, rfl, ?_, ?_⟩
  · intro pos fits
    have same := above (Wipe.base + UInt32.ofNat pos) (by
      simp only [saves, decide_eq_false (UInt32.not_le.mpr (Frame.arena_bound pos fits)), Bool.and_false])
    exact same.trans (rep pos fits)
  · change LeavesFrame.Intact caller (RV32Word.store (LeavesFrame.saved caller mid.data)
      (LeavesFrame.sp caller + 8) 0xffff0011)
    simpa (disch := decide +kernel) only [LeavesFrame.Intact, XorFrame.load_other] using
      LeavesFrame.saved_intact caller mid.data
  · rw [← position]; exact RV32Word.load_store ..

def afterChains (chains : Buf) :=
  let leaf := hashAt (copy (address chains 2 0 1 0 0 0) 700 3200 40) 3200 688 28648
  let leaves := leavesF leaf 2 0 28648 1024 1
  let root := levelsF leaves 2 0 28648 1024 10 0
  extendRoot (shakeAt (copy (address root 2 0 8 0 0 0) 400 740 32) 700 72 3900 144) 0

def atChains (current : Buf) := afterChains (wotsChains current false 0)

def afterSeeds (seeds : Buf) := atChains (address seeds 2 0 0 0 0 0)

def afterCopy (current : Buf) := afterSeeds (shakeAt current 700 72 3240 648)

def afterAddress (current : Buf) := afterCopy (copy current 400 740 32)

theorem source (input : Buf) : afterAddress (address (hashed input) 2 0 5 0 0 0) = keygenF input := by
  rw [KeygenSponge.source]
  dsimp only
  rw [leavesF, dite_eq_left (by decide)]
  rfl

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x60069ea6 ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 9 = Wipe.base ∧
  Frame.Represents final.data (address (hashed input) 2 0 5 0 0 0) ∧
  afterAddress (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ prior, AtAddress regs input prior ∧ Frame.ABI prior.cpu.regs final.cpu.regs ∧
    ∀ addr, sp regs ≤ addr → final.data addr = prior.data addr

theorem invoke {fetch : Fetch} (code : Address.Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} (prior : Machine)
    (pc : prior.cpu.pc = KeygenInit.target) (rep : Frame.Represents prior.data input)
    (top : prior.cpu.regs 2 = sp regs) (base : prior.cpu.regs 10 = Wipe.base) (tree : prior.cpu.regs 12 = 0) :
    let args := prior.cpu.regs
    ∃ last data, RV32Memory.run fetch allowed 564 prior = some ⟨⟨args 1 &&& 0xfffffffe, last⟩, data⟩ ∧
      Frame.ABI args last ∧ Frame.Represents data (address input (args 11) (args 12) (args 13) (args 14) (args 15) (args 16)) ∧
      ∀ addr, sp regs ≤ addr → data addr = prior.data addr := by
  have localPermits : Wipe.Permits (below allowed regs) := by
    intro addr lo hi
    exact Bool.and_eq_true _ _ |>.mpr ⟨permits addr lo hi, decide_eq_true (UInt32.lt_of_lt_of_le hi stack.high)⟩
  have same : AddressFrame.sp prior.cpu.regs = AddressFrame.sp (LeavesFrame.pushed (Address.caller regs)) := by
    rw [AddressFrame.sp, top]; rfl
  have access : AddressFrame.Accessible (below allowed regs) prior.cpu.regs := by
    unfold AddressFrame.Accessible; rw [same]; exact stack.access
  have apart : AddressFrame.Separate prior.cpu.regs := by
    intro off lo hi; rw [same]; exact stack.apart _ lo hi
  obtain ⟨last, data, body, abi, output, _⟩ := Address.refines code _ localPermits prior.cpu.regs
    prior.data access apart _ rep base (by rw [tree]; exact (TreeDomain.source_trees input).1)
  rw [← pc] at body
  have step := run_widen (b := allowed) (fun _ ok => (Bool.and_eq_true _ _ |>.mp ok).1) body
  refine ⟨last, data, step, abi, output, ?_⟩
  intro addr high
  exact run_frame body addr (by simp only [below, decide_eq_false (UInt32.not_lt.mpr high), Bool.and_false])

theorem advance {fetch : Fetch} (code : Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : Machine}
    (returned : SpongeScope.Returned regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 615 mid = some final ∧ Linked regs input final := by
  obtain ⟨prior, ran, entered⟩ := enter code stack returned
  have witness := entered
  obtain ⟨pc, rep, caller, args, callerTop, live, _⟩ := entered
  obtain ⟨_, _, ptr, layer, tree, _, _, idx⟩ := args
  have top : prior.cpu.regs 2 = sp regs := by rw [live]; exact congrArg (· - 64) callerTop
  obtain ⟨last, data, step, abi, output, above⟩ := invoke code.addressBody permits stack prior pc rep top
    (by rw [live]; exact ptr) (by rw [live]; exact tree)
  have link : prior.cpu.regs 1 = 0x60069ea6 := by rw [live]; rfl
  rw [link] at step
  have value : Frame.Represents data (address (hashed input) 2 0 5 0 0 0) := by
    rw [live] at output
    change Frame.Represents data (address _ (caller 11) (caller 12) 5 (caller 15) 0 0) at output
    rw [layer, tree, idx] at output; exact output
  refine ⟨_, (RV32Memory.run_append ran 564).trans step, rfl, (abi.2.2.2 2 (by decide)).trans top,
    abi.2.2.1.trans (by rw [live]; rfl), value, ?_, prior, witness, abi, above⟩
  exact (congrArg afterAddress (LaneResume.recover value)).trans (source input)

end LeanKey.Machine.LeavesEntry

#print axioms LeanKey.Machine.LeavesEntry.witness
#print axioms LeanKey.Machine.LeavesEntry.enter
#print axioms LeanKey.Machine.LeavesEntry.source
#print axioms LeanKey.Machine.LeavesEntry.advance
#print axioms LeanKey.Machine.LeavesEntry.invoke
