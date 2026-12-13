import verification.RV32ReadSlice

set_option autoImplicit false

namespace LeanKey.Machine.ChiHead

open LeanNative LeanNative.RV32Leaf ReadSlice

def events : List Event := [
  .box, .read 24 18 200,
  .box, .read 24 19 201,
  .box, .read 24 20 202,
  .box, .read 24 22 203,
  .box, .read 24 21 204,
  .box, .read 24 8 205,
  .box, .read 24 9 206,
  .box, .assign ⟨19, .shift true 8⟩,
  .assign ⟨10, .binary false .or 19 18⟩, .assign ⟨20, .shift true 16⟩,
  .assign ⟨22, .shift true 24⟩, .assign ⟨11, .binary false .or 20 22⟩,
  .assign ⟨18, .binary false .or 10 11⟩, .read 24 10 207,
  .assign ⟨8, .shift true 8⟩, .assign ⟨11, .binary false .or 21 8⟩,
  .assign ⟨9, .shift true 16⟩, .assign ⟨10, .shift true 24⟩,
  .assign ⟨10, .binary true .or 10 9⟩, .assign ⟨9, .binary false .or 11 10⟩,
  .box, .read 24 20 208,
  .box, .read 24 21 209,
  .box, .read 24 22 210,
  .box, .read 24 23 211,
  .box, .assign ⟨10, .reloadWord 376⟩,
  .read 10 24 212, .box,
  .assign ⟨10, .reloadWord 376⟩, .read 10 25 213,
  .box, .assign ⟨10, .reloadWord 376⟩,
  .read 10 26 214, .box,
  .assign ⟨10, .reloadWord 376⟩, .read 10 8 215,
  .assign ⟨10, .reloadWord 376⟩, .assign ⟨19, .addWord 10 215⟩,
  .box, .assign ⟨21, .shift true 8⟩,
  .assign ⟨10, .binary false .or 21 20⟩, .assign ⟨22, .shift true 16⟩,
  .assign ⟨23, .shift true 24⟩, .assign ⟨11, .binary false .or 22 23⟩,
  .assign ⟨10, .binary true .or 10 11⟩, .assign ⟨25, .shift true 8⟩,
  .assign ⟨11, .binary false .or 24 25⟩, .assign ⟨26, .shift true 16⟩,
  .assign ⟨8, .shift true 24⟩, .assign ⟨12, .binary false .or 26 8⟩,
  .assign ⟨13, .reloadWord 376⟩, .read 13 22 216,
  .assign ⟨11, .binary true .or 11 12⟩, .assign ⟨20, .immediate .xor 11 0xffffffff⟩,
  .assign ⟨21, .immediate .xor 10 0xffffffff⟩, .box,
  .assign ⟨10, .reloadWord 376⟩, .read 10 23 217,
  .box, .assign ⟨10, .reloadWord 376⟩,
  .read 10 24 218, .box,
  .assign ⟨10, .reloadWord 376⟩, .read 10 26 219,
  .box, .assign ⟨10, .reloadWord 376⟩,
  .read 10 25 220, .box,
  .assign ⟨10, .reloadWord 376⟩, .read 10 27 221,
  .box, .assign ⟨10, .reloadWord 376⟩,
  .read 10 8 222, .box,
  .assign ⟨23, .shift true 8⟩, .assign ⟨10, .binary false .or 23 22⟩,
  .assign ⟨24, .shift true 16⟩, .assign ⟨26, .shift true 24⟩,
  .assign ⟨11, .binary false .or 24 26⟩, .assign ⟨24, .reloadWord 376⟩,
  .assign ⟨10, .binary true .or 10 11⟩, .read 24 11 223,
  .assign ⟨27, .shift true 8⟩, .assign ⟨12, .binary false .or 25 27⟩,
  .assign ⟨8, .shift true 16⟩, .assign ⟨11, .shift true 24⟩,
  .assign ⟨11, .binary true .or 11 8⟩, .assign ⟨11, .binary true .or 11 12⟩,
  .assign ⟨10, .binary false .and 10 21⟩, .assign ⟨11, .binary false .and 11 20⟩,
  .assign ⟨9, .binary true .xor 9 11⟩, .assign ⟨8, .binary false .xor 10 18⟩]

def Code (fetch : Fetch) := checked fetch 0x60063910 events = true

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (data : RV32Memory.Bytes) := result data 0x60063910 live events

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem access {allowed : RV32Memory.Writable} (arena : Wipe.Permits allowed)
    (live : Reg → UInt32) (data : RV32Memory.Bytes) (base : live 24 = Wipe.base)
    (ptr : RV32Word.load data (live 2 + 376) = Wipe.base)
    (stack : RV32Memory.wordAllowed allowed (live 2 + 376) = true) :
    permits allowed data 0x60063910 live events := by
  simp [events, permits, ReadSlice.access, applyOne, RV32Block.Permits, RV32Block.update,
    RV32Block.value, State.read, Wipe.called, RhoFetch.regs, base, ptr, stack]
  repeat' first | constructor | exact arena _ (by decide) (by decide)

set_option maxRecDepth 4096 in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (arena : Wipe.Permits allowed)
    (live : Reg → UInt32) (data : RV32Memory.Bytes) (base : live 24 = Wipe.base)
    (ptr : RV32Word.load data (live 2 + 376) = Wipe.base)
    (stack : RV32Memory.wordAllowed allowed (live 2 + 376) = true) :
    RV32Memory.run fetch allowed 272 ⟨⟨0x60063910, live⟩, data⟩ =
      some ⟨⟨0x60063b3e, registers live data⟩, data⟩ := by
  have ran := ReadSlice.run runtime data live events code (access arena live data base ptr stack)
  rw [show finish 0x60063910 events = 0x60063b3e by decide +kernel] at ran
  exact ran

end LeanKey.Machine.ChiHead

#print axioms LeanKey.Machine.ChiHead.access
#print axioms LeanKey.Machine.ChiHead.run
