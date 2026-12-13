import verification.RV32ShortAbsorb

set_option autoImplicit false

namespace LeanKey.Machine.FirstBlock

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast

structure Code (fetch : Fetch) : Prop where
  message : Message.Layout fetch
  reject : Reject.Layout fetch
  call : Loaded fetch KeygenCall.entry KeygenCall.image
  frame : Loaded fetch KeygenCall.target KeygenFrame.header
  init : Loaded fetch KeygenInit.entry KeygenInit.image
  keygen : KeygenSponge.Code fetch
  clear : SpongeClear.Code fetch
  gate : Loaded fetch AbsorbCall.entry AbsorbCall.test
  short : Loaded fetch AbsorbCall.short AbsorbCall.image

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  outer : Frame.Accessible allowed regs
  separate : Frame.Separate regs
  finish : FinishFrame.Accessible allowed regs
  finishApart : FinishFrame.Separate regs
  keygen : KeygenFrame.Accessible allowed (FinishFrame.pushed regs)
  keygenApart : KeygenFrame.Separate (FinishFrame.pushed regs)
  address : AddressFrame.Accessible allowed (Address.caller regs)
  addressApart : AddressFrame.Separate (Address.caller regs)
  sponge : SpongeFrame.Accessible allowed (Address.caller regs)
  spongeApart : SpongeFrame.Separate (Address.caller regs)

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  obtain ⟨outer, separate, _⟩ := Frame.stack_witness
  obtain ⟨finish, finishApart⟩ := Admission.stack_witness
  obtain ⟨keygen, keygenApart⟩ := keygen_stack_witness
  obtain ⟨address, addressApart⟩ := Address.stack_witness
  obtain ⟨sponge, spongeApart⟩ := SpongeClear.stack_witness
  constructor <;> simp only [Frame.Accessible, Frame.Separate, Frame.sp, FinishFrame.Accessible,
    FinishFrame.Separate, FinishFrame.sp, KeygenFrame.Accessible, KeygenFrame.Separate,
    KeygenFrame.sp, AddressFrame.Accessible, AddressFrame.Separate, AddressFrame.sp,
    SpongeFrame.Accessible, SpongeFrame.Separate, SpongeFrame.sp, Address.caller,
    KeygenFrame.pushed, FinishFrame.pushed, ↓reduceIte, top]
  · exact outer
  · exact separate
  · exact finish
  · exact finishApart
  · exact keygen
  · exact keygenApart
  · exact address
  · exact addressApart
  · exact sponge
  · exact spongeApart

def AtXor (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x600640ee ∧ ShortAbsorb.Args final.cpu.regs ∧
  Frame.Represents final.data (zeroF (KeygenSponge.prepared input) 0) ∧
  ∃ middle before memory, AddressEntry regs data input middle ∧
    KeygenSponge.Args before ∧ Preserved middle.cpu.regs before ∧
    SpongeClear.Ready before final.cpu.regs ∧ final.data = SpongeClear.cleared before memory ∧
    ∀ addr, Wipe.limit ≤ addr → memory addr = AddressFrame.saved middle.cpu.regs middle.data addr

theorem dispatch {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (stack : Stack allowed regs)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input)
    (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        AtXor regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, middle, ran, result⟩ := address_entry code.message code.reject code.call code.frame
    code.init allowed permits regs data stack.outer stack.separate stack.finish stack.finishApart
    stack.keygen stack.keygenApart input rep ptr
  rcases result with ⟨authorized, entered⟩ | denied
  · obtain ⟨before, memory, cleared, body, args, kept, ready, output, above⟩ :=
      SpongeClear.first_clear code.keygen code.clear allowed permits regs data stack.address
        stack.addressApart stack.sponge stack.spongeApart input steps middle ran entered
    obtain ⟨last, jumped, values, live⟩ := ShortAbsorb.enter code.gate code.short allowed _ _
      before cleared _ body KeygenSponge.src 31 (by decide) args.2.1 args.2.2.1 args.2.2.2.1 ready
    exact ⟨_, _, jumped, .inl ⟨authorized, rfl, values, output,
      middle, before, memory, entered, args, kept, live, rfl, above⟩⟩
  · exact ⟨steps, middle, ran, .inr denied⟩

end LeanKey.Machine.FirstBlock

#print axioms LeanKey.Machine.FirstBlock.dispatch
#print axioms LeanKey.Machine.FirstBlock.stack_witness
