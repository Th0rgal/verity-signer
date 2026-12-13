import verification.RV32ReadSlice

set_option autoImplicit false

namespace LeanKey.Machine.ChiLeft

open LeanNative LeanNative.RV32Leaf ReadSlice

def events : List Event := [
  .assign ⟨9, .addi 1⟩, .box,
  .assign ⟨10, .binary false .add 23 25⟩, .assign ⟨10, .shift true 3⟩,
  .assign ⟨8, .binary false .add 10 24⟩, .read 8 25 0xfffffff8,
  .box, .read 8 20 0xfffffff9,
  .box, .read 8 21 0xfffffffa,
  .box, .read 8 22 0xfffffffb,
  .box, .read 8 26 0xfffffffc,
  .box, .read 8 27 0xfffffffd,
  .box, .assign ⟨18, .binary true .add 0 23⟩,
  .read 8 23 0xfffffffe, .box,
  .read 8 8 0xffffffff, .box,
  .assign ⟨10, .reloadWord 352⟩, .assign ⟨10, .binary true .add 10 18⟩,
  .assign ⟨10, .shift true 3⟩, .assign ⟨20, .shift true 8⟩,
  .assign ⟨11, .binary false .or 20 25⟩, .assign ⟨21, .shift true 16⟩,
  .assign ⟨22, .shift true 24⟩, .assign ⟨12, .binary false .or 21 22⟩,
  .assign ⟨11, .binary true .or 11 12⟩, .assign ⟨27, .shift true 8⟩,
  .assign ⟨12, .binary false .or 26 27⟩, .assign ⟨23, .shift true 16⟩,
  .assign ⟨8, .shift true 24⟩, .assign ⟨13, .binary false .or 23 8⟩,
  .assign ⟨8, .binary false .add 24 10⟩, .read 8 20 0x0,
  .assign ⟨12, .binary true .or 12 13⟩, .assign ⟨10, .immediate .xor 12 0xffffffff⟩]

def Code (fetch : Fetch) := checked fetch 0x60063ce0 events = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (data : RV32Memory.Bytes) := result data 0x60063ce0 live events

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : permits allowed data 0x60063ce0 live events) :
    RV32Memory.run fetch allowed 103 ⟨⟨0x60063ce0, live⟩, data⟩ =
      some ⟨⟨0x60063dae, registers live data⟩, data⟩ := by
  have ran := ReadSlice.run runtime data live events code access
  rw [show finish 0x60063ce0 events = 0x60063dae by decide +kernel] at ran
  exact ran

end LeanKey.Machine.ChiLeft

#print axioms LeanKey.Machine.ChiLeft.run
