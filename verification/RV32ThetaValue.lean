import verification.RV32ThetaEntry
import verification.RV32ThetaBlock

set_option autoImplicit false

namespace LeanKey.Machine.ThetaValue

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast ThetaBlock

def limb (bytes : UInt32 → UInt8) (off : UInt32) :=
  PackedWord.word (bytes off) (bytes (off + 1)) (bytes (off + 2)) (bytes (off + 3))

def parity (bytes : UInt32 → UInt8) (off : UInt32) :=
  (limb bytes off ^^^ limb bytes (off + 40)) ^^^ (limb bytes (off + 80) ^^^ limb bytes (off + 120))

def Inputs (regs : Frame.Regs) (word : UInt32 → UInt32) (bytes : UInt32 → UInt8) :=
  (∀ index : Fin 27, word (ByteLayout.slot index) = (bytes (ByteLayout.offset index)).toUInt32) ∧
  word 376 = Wipe.base ∧ regs 21 = (bytes 131).toUInt32 ∧ regs 8 = (bytes 132).toUInt32 ∧
  regs 23 = (bytes 133).toUInt32 ∧ regs 24 = (bytes 134).toUInt32 ∧ regs 26 = (bytes 135).toUInt32 ∧
  regs 25 = (bytes 168).toUInt32 ∧ regs 27 = (bytes 169).toUInt32 ∧ regs 22 = (bytes 170).toUInt32 ∧
  regs 18 = (bytes 171).toUInt32 ∧ regs 9 = (bytes 172).toUInt32 ∧ regs 19 = (bytes 173).toUInt32 ∧
  regs 20 = (bytes 174).toUInt32

def Output (regs : Frame.Regs) (top : UInt32) (bytes : UInt32 → UInt8) :=
  regs 2 = top ∧ regs 24 = Wipe.base ∧ regs 10 = parity bytes 8 ∧ regs 11 = parity bytes 12 ∧
  regs 12 = limb bytes 168 ∧ regs 9 = (bytes 172).toUInt32 ∧ regs 19 = (bytes 173).toUInt32 ∧
  regs 20 = (bytes 174).toUInt32

set_option maxHeartbeats 2000000 in
theorem compute (regs : Frame.Regs) (word : UInt32 → UInt32) (bytes : UInt32 → UInt8)
    (inputs : Inputs regs word bytes) : Output (block.foldl (update word) regs) (regs 2) bytes := by
  obtain ⟨words, base, b131, b132, b133, b134, b135, b168, b169, b170, b171, b172, b173, b174⟩ := inputs
  have read (pos : UInt32) (bound : 216 ≤ pos ∧ pos ≤ 320 ∧ pos.toNat % 4 = 0) :
      word pos = (bytes (UInt32.ofNat (8 + 40 * ((320 - pos.toNat) / 32) + (320 - pos.toNat) / 4 % 8))).toUInt32 := by
    have lo : 216 ≤ pos.toNat := bound.1
    have hi : pos.toNat ≤ 320 := bound.2.1
    have multiple := bound.2.2
    let index : Fin 27 := ⟨(320 - pos.toNat) / 4, by omega⟩
    have slot : ByteLayout.slot index = pos := by
      apply UInt32.toNat_inj.mp
      simp only [ByteLayout.slot, index, UInt32.toNat_ofNat']
      omega
    have proof := words index
    rw [slot] at proof
    simpa only [ByteLayout.offset, index, Nat.div_div_eq_div_mul] using proof
  simp [Output, block, firstWords, nextWords, combine, update, value, Op.eval,
    base, b131, b132, b133, b134, b135, b168, b169, b170, b171, b172, b173, b174]
  have swap (left right rest : UInt32) : left ||| (right ||| rest) = right ||| (left ||| rest) := by
    rw [← UInt32.or_assoc, UInt32.or_comm left right, UInt32.or_assoc]
  simp (config := { ground := true }) (disch := decide) only [read, parity, limb, PackedWord.low,
    UInt32.or_assoc, swap, UInt32.or_comm, and_self]

end LeanKey.Machine.ThetaValue

#print axioms LeanKey.Machine.ThetaValue.compute
