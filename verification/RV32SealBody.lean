import verification.RV32SealPrefix
import verification.RV32SealStart
import verification.RV32SealMiddle
import verification.RV32SealSuffix

set_option autoImplicit false

namespace LeanKey.Machine.SealBody

open LeanNative LeanNative.RV32Leaf SealRange
open LeanNative.RV32Memory (Bytes Writable put)

structure Layout (fetch : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  setup : Loaded fetch SealStart.entry SealStart.image
  first : Loaded fetch SealPrefix.entry SealPrefix.image
  middle : Loaded fetch SealMiddle.entry SealMiddle.image
  last : Loaded fetch SealSuffix.entry SealSuffix.image

def Inv (index : Nat) (regs : Regs) : Prop :=
  regs 9 = UInt32.ofNat index ∧ regs 19 = 65536 ∧ regs 20 = Wipe.base

theorem step {fetch : Fetch} (code : Layout fetch) (allowed : Writable)
    (permits : Wipe.Permits allowed) :
    Iteration fetch allowed 0x6006605c 0x60066078 14 65536 Inv := by
  intro index regs data inside ready
  obtain ⟨cursor, limit, base⟩ := ready
  have fits : (regs 9).toNat = index := by
    rw [cursor, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have bound : regs 9 < 65536 := UInt32.lt_iff_toNat_lt.mpr (fits.symm ▸ inside)
  have room : allowed (Wipe.base + regs 9) = true := by
    rw [cursor]; exact permitted permits inside
  obtain ⟨next, ran, inc, fixed, ptr, stable⟩ := SealSuffix.iteration code.last code.runtime regs
    data allowed base limit bound room
  have last : regs 9 + 1 = 65536 ↔ index + 1 = 65536 := by
    rw [← UInt32.toNat_inj, UInt32.toNat_add, fits]
    change (index + 1) % 4294967296 = 65536 ↔ _
    rw [Nat.mod_eq_of_lt (by omega)]
  simp only [last] at ran
  rw [cursor] at ran
  refine ⟨next, ran, ⟨?_, fixed.trans limit, ptr.trans base⟩, stable⟩
  rw [inc, cursor, UInt32.ofNat_add]; rfl

def flag (data : Bytes) := data (Wipe.base + 646)
def start (data : Bytes) := (SealMiddle.start (flag data)).toNat
def scrub (data : Bytes) := erase (erase data 0 23000) (start data) 65536
def cost (data : Bytes) := 26 + 11 * 22999 + ((if flag data = 0 then 3 else 4) + 16) +
  14 * (65536 - (start data + 1))

theorem first_range {fetch : Fetch} (code : Layout fetch) (allowed : Writable)
    (permits : Wipe.Permits allowed) (regs : Regs) (data : Bytes) (ptr : regs 10 = Wipe.base) :
    ∃ final, RV32Memory.run fetch allowed (26 + 11 * 22999) ⟨⟨SealStart.entry, regs⟩, data⟩ =
      some ⟨⟨SealMiddle.entry, final⟩, erase data 0 23000⟩ ∧
      final 18 = (flag data).toUInt32 ∧ Kept regs final := by
  obtain ⟨next, ran, cursor, stop, saved, stable⟩ := SealStart.run code.setup code.runtime allowed
    (permits _ (by decide) (by decide)) (permits _ (by decide) (by decide)) regs data ptr
  obtain ⟨last, tail, ready, kept⟩ := loop (SealPrefix.step code.first code.runtime allowed permits (flag data))
    (by decide) 22998 1 rfl next (put data Wipe.base 0) ⟨cursor, stop, saved⟩
  rw [← prepend data (by decide : 0 < 23000) (by decide)]
  exact ⟨last, (RV32Memory.run_append ran _).trans tail, ready.2.2, Kept.trans stable kept⟩

theorem run {fetch : Fetch} (code : Layout fetch) (allowed : Writable)
    (permits : Wipe.Permits allowed) (regs : Regs) (data : Bytes) (ptr : regs 10 = Wipe.base) :
    ∃ final, RV32Memory.run fetch allowed (cost data) ⟨⟨SealStart.entry, regs⟩, data⟩ =
      some ⟨⟨0x60066078, final⟩, scrub data⟩ ∧ Kept regs final := by
  obtain ⟨middle, ran, saved, kept⟩ := first_range code allowed permits regs data ptr
  obtain ⟨next, began, cursor, limit, base, stable⟩ := SealMiddle.init code.middle code.runtime middle
    (flag data) saved (erase data 0 23000) allowed permits
  have bound : start data < 65535 := by unfold start SealMiddle.start; split <;> decide
  have ready : Inv (start data + 1) next := by
    refine ⟨?_, limit, base⟩
    rw [cursor, UInt32.ofNat_add, start, UInt32.ofNat_toNat]; rfl
  obtain ⟨last, tail, _, maintained⟩ := loop (step code allowed permits) (by decide)
    (65536 - (start data + 2)) (start data + 1) (by omega) next
    (put (erase data 0 23000) (Wipe.base + SealMiddle.start (flag data)) 0) ready
  have steps : 65536 - (start data + 2) + 1 = 65536 - (start data + 1) := by omega
  rw [steps] at tail
  have first := (RV32Memory.run_append ran _).trans began
  unfold scrub
  rw [← prepend _ (by omega : start data < 65536) (by decide)]
  have address : addr (start data) = Wipe.base + SealMiddle.start (flag data) := by
    rw [addr, start, UInt32.ofNat_toNat]
  rw [address]
  exact ⟨last, (RV32Memory.run_append first _).trans tail, kept.trans (Kept.trans stable maintained)⟩

end LeanKey.Machine.SealBody

#print axioms LeanKey.Machine.SealBody.run
