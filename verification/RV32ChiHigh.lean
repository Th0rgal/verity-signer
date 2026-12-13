import verification.RV32ReadSlice

set_option autoImplicit false

namespace LeanKey.Machine.ChiHigh

open LeanNative LeanNative.RV32Leaf ReadSlice

def events : List Event := [
  .read 19 10 0x0, .assign ⟨21, .shift true 8⟩,
  .assign ⟨11, .binary false .or 22 21⟩, .assign ⟨18, .shift true 16⟩,
  .assign ⟨10, .shift true 24⟩, .assign ⟨10, .binary false .or 18 10⟩,
  .assign ⟨10, .binary true .or 10 11⟩]

def Code (fetch : Fetch) := checked fetch 0x60063cc8 events = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (data : RV32Memory.Bytes) := result data 0x60063cc8 live events

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : permits allowed data 0x60063cc8 live events) :
    RV32Memory.run fetch allowed 7 ⟨⟨0x60063cc8, live⟩, data⟩ =
      some ⟨⟨0x60063cdc, registers live data⟩, data⟩ := by
  have ran := ReadSlice.run runtime data live events code access
  rw [show finish 0x60063cc8 events = 0x60063cdc by decide +kernel] at ran
  exact ran

end LeanKey.Machine.ChiHigh

#print axioms LeanKey.Machine.ChiHigh.run
