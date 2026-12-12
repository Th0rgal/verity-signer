import verification.RV32DomainStore
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.DomainValue

open LeanNative LeanNative.RV32Leaf
open LeanKey.Fast (Buf put32 store)

/-- The domain initialization following the first address call in keygenF. -/
def source (s : Buf) : Buf :=
  let s := put32 (put32 s 700 0x6c65616e) 704 0x53504849
  let s := put32 (put32 s 708 0x4e435300) 712 0
  store (store s 716 0) 717 10

theorem represents (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    Frame.Represents (DomainStore.written data) (source input) := by
  unfold source put32 DomainStore.written
  repeat' apply Frame.store_byte _ _ _ (by decide)
  exact rep

theorem refines {fetch : Fetch} (loaded : Loaded fetch DomainStore.entry DomainStore.image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (allowed : RV32Memory.Writable) (ptr : regs 8 = Wipe.base)
    (permits : Wipe.Permits allowed) (input : Buf) (rep : Frame.Represents data input) :
    ∃ final, RV32Memory.run fetch allowed 181 ⟨⟨DomainStore.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = 0x600709c8 ∧ Preserved regs final.cpu.regs ∧ final.cpu.regs 8 = Wipe.base ∧
      Frame.Represents final.data (source input) ∧
      ∀ addr, Wipe.limit ≤ addr → final.data addr = data addr := by
  obtain ⟨last, ran, stable, base⟩ := DomainStore.run loaded runtime regs data allowed ptr permits
  exact ⟨_, ran, rfl, stable, base, represents data input rep, DomainStore.above data⟩

end LeanKey.Machine.DomainValue

#print axioms LeanKey.Machine.DomainValue.represents
#print axioms LeanKey.Machine.DomainValue.refines
