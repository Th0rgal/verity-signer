import verification.RV32ReadSlice

set_option autoImplicit false

namespace LeanKey.Machine.ChiLow

open LeanNative LeanNative.RV32Leaf ReadSlice

def events : List Event := [
  .box, .read 19 26 0xfffffff9,
  .box, .read 19 27 0xfffffffa,
  .box, .read 19 8 0xfffffffb,
  .box, .read 19 20 0xfffffffc,
  .box, .read 19 22 0xfffffffd,
  .box, .read 19 21 0xfffffffe,
  .box, .read 19 18 0xffffffff,
  .box, .assign ⟨27, .shift true 8⟩,
  .assign ⟨10, .binary false .or 27 26⟩, .assign ⟨8, .shift true 16⟩,
  .assign ⟨20, .shift true 24⟩, .assign ⟨11, .binary false .or 8 20⟩,
  .assign ⟨10, .binary true .or 10 11⟩]

def Code (fetch : Fetch) := checked fetch 0x60063c38 events = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (data : RV32Memory.Bytes) := result data 0x60063c38 live events

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : permits allowed data 0x60063c38 live events) :
    RV32Memory.run fetch allowed 77 ⟨⟨0x60063c38, live⟩, data⟩ =
      some ⟨⟨0x60063cc4, registers live data⟩, data⟩ := by
  have ran := ReadSlice.run runtime data live events code access
  rw [show finish 0x60063c38 events = 0x60063cc4 by decide +kernel] at ran
  exact ran

end LeanKey.Machine.ChiLow

#print axioms LeanKey.Machine.ChiLow.run
