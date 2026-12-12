import verification.RV32PutWord
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.PutDomain

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

theorem word (block : PutWord.Block) (data : RV32Memory.Bytes) (input : Buf)
    (rep : Frame.Represents data input) (value : UInt32) :
    Frame.Represents (PutWord.written data (PutWord.offset block) value)
      (put32 input (PutWord.offset block) value) := by
  cases block <;> unfold PutWord.written put32 <;>
    repeat' apply Frame.store_byte _ _ _ (by decide)
  all_goals exact rep

theorem refines (block : PutWord.Block) {fetch : Fetch}
    (loaded : Loaded fetch (PutWord.entry block) (PutWord.image block))
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (allowed : RV32Memory.Writable) (ptr : regs 8 = Wipe.base)
    (permits : Wipe.Permits allowed) (input : Buf) (rep : Frame.Represents data input) :
    ∃ final, RV32Memory.run fetch allowed 39 ⟨⟨PutWord.entry block, regs⟩, data⟩ = some final ∧
      final.cpu.pc = PutWord.entry block + 76 ∧ Preserved regs final.cpu.regs ∧
      final.cpu.regs 8 = Wipe.base ∧ Frame.Represents final.data
        (put32 input (PutWord.offset block) (regs (PutWord.source block))) := by
  obtain ⟨last, ran, stable, base⟩ := PutWord.run block loaded runtime regs data allowed ptr permits
  exact ⟨_, ran, rfl, stable, base, word block data input rep _⟩

end LeanKey.Machine.PutDomain

#print axioms LeanKey.Machine.PutDomain.word
#print axioms LeanKey.Machine.PutDomain.refines
