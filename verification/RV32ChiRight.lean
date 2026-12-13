import verification.RV32ReadSlice

set_option autoImplicit false

namespace LeanKey.Machine.ChiRight

open LeanNative LeanNative.RV32Leaf ReadSlice

def events : List Event := [
  .assign ⟨21, .immediate .xor 11 0xffffffff⟩, .box,
  .read 8 22 0x1, .box,
  .read 8 23 0x2, .box,
  .read 8 26 0x3, .box,
  .read 8 27 0x4, .box,
  .read 8 24 0x5, .box,
  .read 8 25 0x6, .box,
  .assign ⟨22, .shift true 8⟩, .assign ⟨10, .binary false .or 22 20⟩,
  .assign ⟨23, .shift true 16⟩, .assign ⟨26, .shift true 24⟩,
  .assign ⟨11, .binary false .or 23 26⟩, .assign ⟨23, .binary true .add 0 18⟩,
  .assign ⟨10, .binary true .or 10 11⟩, .read 8 11 0x7,
  .assign ⟨24, .shift true 8⟩, .assign ⟨12, .binary false .or 27 24⟩,
  .assign ⟨24, .reloadWord 376⟩, .assign ⟨25, .shift true 16⟩,
  .assign ⟨11, .shift true 24⟩, .assign ⟨11, .binary false .or 25 11⟩,
  .assign ⟨11, .binary true .or 11 12⟩, .assign ⟨10, .binary false .and 10 21⟩,
  .assign ⟨12, .reloadWord 352⟩, .assign ⟨11, .binary true .and 11 12⟩,
  .assign ⟨8, .reloadWord 356⟩, .assign ⟨8, .binary true .xor 8 11⟩,
  .assign ⟨22, .binary true .add 0 9⟩, .assign ⟨9, .reloadWord 360⟩,
  .assign ⟨9, .binary true .xor 9 10⟩]

def Code (fetch : Fetch) := checked fetch 0x60063db2 events = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (data : RV32Memory.Bytes) := result data 0x60063db2 live events

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : permits allowed data 0x60063db2 live events) :
    RV32Memory.run fetch allowed 86 ⟨⟨0x60063db2, live⟩, data⟩ =
      some ⟨⟨0x60063e64, registers live data⟩, data⟩ := by
  have ran := ReadSlice.run runtime data live events code access
  rw [show finish 0x60063db2 events = 0x60063e64 by decide +kernel] at ran
  exact ran

end LeanKey.Machine.ChiRight

#print axioms LeanKey.Machine.ChiRight.run
