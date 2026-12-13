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

end LeanKey.Machine.LeavesEntry
#print axioms LeanKey.Machine.LeavesEntry.witness
#print axioms LeanKey.Machine.LeavesEntry.invoke
