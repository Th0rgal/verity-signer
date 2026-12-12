import verification.RV32Address
import verification.RV32DomainValue
import verification.RV32SeedBlock
import verification.RV32ShakeEntry
import LeanKey.Fast.Signer

set_option autoImplicit false

namespace LeanKey.Machine.KeygenSponge

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  address : Address.Code fetch
  domain : Loaded fetch DomainStore.entry DomainStore.image
  copies : ∀ index : Fin 32, SeedBlock.Code fetch index.val
  call : Loaded fetch ShakeEntry.entry ShakeEntry.image

def prepared (input : Buf) :=
  copy (DomainValue.source (address (store input 646 0) 0 0 9 0 0 0)) 400 740 32

def src := Region.mk' 700 72 (by decide) (by decide)
def dst := Region.mk' 432 50 (by decide) (by decide)

theorem source (input : Buf) :
    keygenF input =
      let hashed := sponge 31 src dst (prepared input)
      let leaves := leavesF hashed 2 0 28648 1024 0
      let root := levelsF leaves 2 0 28648 1024 10 0
      extendRoot (shakeAt (copy (address root 2 0 8 0 0 0) 400 740 32) 700 72 3900 144) 0 := by
  rfl

theorem seed {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (ptr : regs 8 = Wipe.base)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    ∃ last result, RV32Memory.run fetch allowed 568 ⟨⟨0x600709c8, regs⟩, data⟩ =
      some ⟨⟨ShakeEntry.entry, last⟩, result⟩ ∧ Preserved regs last ∧ last 8 = Wipe.base ∧
      Frame.Represents result (copy input 400 740 32) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  unfold copy
  rw [ite_eq_left (by decide)]
  exact AddressCopy.loop 400 740 32 SeedBlock.start (fun index => decide (index < 31))
    (fun index => 18 * (32 - index) - 8) rfl (by unfold AddressCopy.Safe; decide)
    code.copies code.address.fields.runtime allowed permits 32 0 rfl regs ptr data input rep

def Args (regs : Frame.Regs) : Prop :=
  regs 1 = 0x60070dd8 ∧ regs 10 = 31 ∧ regs 11 = src.off ∧ regs 12 = src.len ∧
  regs 13 = dst.off ∧ regs 14 = dst.len ∧ regs 15 = Wipe.base ∧ regs 8 = Wipe.base

theorem enter {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : AddressFrame.Accessible allowed (Address.caller regs))
    (apart : AddressFrame.Separate (Address.caller regs))
    (input : Buf) (steps : Nat) (middle : RV32Memory.Machine)
    (ran : RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some middle)
    (entered : AddressEntry regs data input middle) :
    ∃ last result, RV32Memory.run fetch allowed (steps + 1321) ⟨⟨Frame.entry, regs⟩, data⟩ =
      some ⟨⟨0x60064dd6, last⟩, result⟩ ∧ Args last ∧ Preserved middle.cpu.regs last ∧
      Frame.Represents result (prepared input) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = AddressFrame.saved middle.cpu.regs middle.data addr := by
  obtain ⟨first, memory, returned, abi, base, _, rep, above⟩ :=
    Address.first_call code.address allowed permits regs data access apart input steps middle ran entered
  obtain ⟨next, domain, stable, ptr⟩ := DomainStore.run code.domain code.address.fields.runtime
    first memory allowed base permits
  obtain ⟨ready, result, copied, kept, ptr', output, outside⟩ := seed code allowed permits next ptr
    _ _ (DomainValue.represents memory _ rep)
  obtain ⟨last, call, link, dom, start, len, dest, count, arenaPtr, _, _, live, saved⟩ :=
    ShakeEntry.run code.call ready ptr'
  have initialized := (RV32Memory.run_append returned 181).trans domain
  have filled := (RV32Memory.run_append initialized 568).trans copied
  have jumped := (RV32Memory.run_append filled 8).trans (RV32Memory.lift_run call allowed result)
  refine ⟨last, result, jumped, ⟨link, dom, start, len, dest, count, arenaPtr, saved⟩,
    abi.2.2.2.trans (stable.trans (kept.trans live)), output, ?_⟩
  intro addr high
  rw [outside addr high, DomainStore.above memory addr high, above addr high]

end LeanKey.Machine.KeygenSponge

#print axioms LeanKey.Machine.KeygenSponge.source
#print axioms LeanKey.Machine.KeygenSponge.seed
#print axioms LeanKey.Machine.KeygenSponge.enter
