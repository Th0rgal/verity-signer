import verification.RV32RoundsSaves
import verification.RV32RoundKeep

set_option autoImplicit false

namespace LeanKey.Machine.RoundState

open LeanNative LeanKey.Fast RoundsStack

structure Input where
  buf : Buf
  round : Fin 24
  caller : Frame.Regs

def Constants (top : UInt32) (data : RV32Memory.Bytes) :=
  RV32Word.load data (top + 0) = 0x80008008 ∧ RV32Word.load data (top + 4) = 0x8082 ∧
  RV32Word.load data (top + 8) = 0x80000001 ∧ RV32Word.load data (top + 12) = 0x600743ac

def Pointers (top : UInt32) (data : RV32Memory.Bytes) :=
  RV32Word.load data (top + 20) = 0x60074354 ∧ RV32Word.load data (top + 24) = 8167 ∧
  RV32Word.load data (top + 372) = 0xcccccccd ∧ RV32Word.load data (top + 376) = Wipe.base

def FrameWords (top : UInt32) (caller : Frame.Regs) (data : RV32Memory.Bytes) :=
  Pointers top data ∧ Constants top data ∧ RoundsSaves.Saved top data caller

def Words (top : UInt32) (input : Input) (data : RV32Memory.Bytes) :=
  FrameWords top input.caller data ∧ RV32Word.load data (top + 16) = input.round.val.toUInt32

theorem transfer {top : UInt32} {input : Input} {before after : RV32Memory.Bytes}
    (prior : Words top input before) (pointers : Pointers top after) (kept : RoundKeep.Kept top before after) :
    Words top input after := by
  obtain ⟨⟨_, constants, saved⟩, counter⟩ := prior
  refine ⟨⟨pointers, ?_, RoundsSaves.preserve saved ?_⟩, (kept 16 (by decide)).trans counter⟩
  · unfold Constants at constants ⊢
    unfold RoundKeep.Kept at kept
    simpa (disch := decide) only [kept] using constants
  · intro off lo hi
    exact kept off (.inr ⟨lo, hi⟩)

theorem store {top : UInt32} {input : Input} {data : RV32Memory.Bytes}
    (prior : Words top input data) (slot val : UInt32) (lo : 28 ≤ slot.toNat) (hi : slot.toNat ≤ 368) :
    Words top input (RV32Word.store data (top + slot) val) := by
  have skip (off : UInt32) (bound : off.toNat ≤ 24 ∨ (372 ≤ off.toNat ∧ off.toNat ≤ 428)) :
      RV32Word.load (RV32Word.store data (top + slot) val) (top + off) = RV32Word.load data (top + off) := by
    apply XorFrame.load_other
    intro left right
    simp only [XorFrame.byteOffset]
    split <;> split <;> intro eq <;> have same := congrArg UInt32.toNat eq <;>
      (try simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at same) <;> omega
  apply transfer prior
  · simp (disch := decide) only [Pointers, skip]
    exact prior.1.1
  · intro off bound
    apply skip
    rcases bound with small | ⟨lower, upper⟩
    · exact .inl (Nat.le_trans small (by decide))
    · exact .inr ⟨Nat.le_trans (by decide) lower, upper⟩

end LeanKey.Machine.RoundState

#print axioms LeanKey.Machine.RoundState.transfer
#print axioms LeanKey.Machine.RoundState.store
