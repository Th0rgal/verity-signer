import verification.RV32WotsGuard
import verification.RV32WotsGuardHead

set_option autoImplicit false

namespace LeanKey.Machine.WotsGuardMemory

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast WotsGuard WotsNext

def Saved (data : RV32Memory.Bytes) (count : Nat) :=
  ∀ pos : Fin 12, pos.val < count → RV32Word.load data (top + spill pos.val) = 0

def Outside (old new : RV32Memory.Bytes) :=
  ∀ addr, Wipe.limit ≤ addr → (addr < top + 20 ∨ top + 68 ≤ addr) → new addr = old addr

def write (data : RV32Memory.Bytes) (idx : Fin 12) (byte : UInt8) :=
  RV32Word.store (put data (Wipe.base + (741 + idx.val.toUInt32)) byte) (top + spill idx.val) 0

private theorem bounds : ∀ idx : Fin 12, let addr := top + spill idx.val
    top + 20 ≤ addr ∧ addr ≤ addr + 1 ∧ addr + 1 ≤ addr + 2 ∧ addr + 2 ≤ addr + 3 ∧
    addr + 3 < top + 68 ∧ Wipe.base + (741 + idx.val.toUInt32) < Wipe.limit ∧
    (741 + idx.val.toUInt32).toNat < arena := by decide +kernel

theorem outside (data : RV32Memory.Bytes) (idx : Fin 12) (byte : UInt8) (addr : UInt32)
    (high : Wipe.limit ≤ addr) (apart : addr < top + spill idx.val ∨ top + spill idx.val + 3 < addr) :
    write data idx byte addr = data addr := by
  obtain ⟨_, a, b, c, _, below, _⟩ := bounds idx
  rw [write, RV32Word.store_other, RV32Memory.put, ite_eq_right (Ne.symm (UInt32.ne_of_lt
    (UInt32.lt_of_lt_of_le below high)))]
  all_goals
    intro eq
    simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] at a b c apart
    have same := congrArg UInt32.toNat eq
    omega

theorem keep (data : RV32Memory.Bytes) (idx : Fin 12) (byte : UInt8) : Outside data (write data idx byte) := by
  intro addr high out
  obtain ⟨low, _, _, _, last, _⟩ := bounds idx
  exact outside data idx byte addr high (out.imp (fun h => UInt32.lt_of_lt_of_le h low)
    (fun h => UInt32.lt_of_lt_of_le last h))

theorem saved {data : RV32Memory.Bytes} (idx : Fin 12) (byte : UInt8) (prior : Saved data idx.val) :
    Saved (write data idx byte) (idx.val + 1) := by
  intro pos bound
  by_cases earlier : pos.val < idx.val
  · have sep : ∀ idx pos : Fin 12, pos.val < idx.val → let addr := top + spill pos.val
        top + spill idx.val + 3 < addr ∧ addr ≤ addr + 1 ∧ addr + 1 ≤ addr + 2 ∧ addr + 2 ≤ addr + 3 := by
      decide +kernel
    obtain ⟨apart, a, b, c⟩ := sep idx pos earlier
    have high := UInt32.le_trans (by decide : Wipe.limit ≤ top + 20) (bounds pos).1
    rw [← prior pos earlier]
    simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] at a b c apart high
    apply RV32Word.load_congr <;> apply outside <;>
      simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] <;> omega
  have eq : pos = idx := Fin.ext (by omega)
  subst pos
  exact RV32Word.load_store _ _ _

theorem represents {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (idx : Fin 12) (byte : UInt8) :
    Frame.Represents (write data idx byte) (store buf (741 + idx.val.toUInt32) byte) := by
  obtain ⟨low, a, b, c, _, _, fits⟩ := bounds idx
  intro pos inside
  have below := UInt32.lt_of_lt_of_le (Frame.arena_bound pos inside)
    (by decide : Wipe.limit ≤ top + 20)
  rw [write, RV32Word.store_other]
  · exact Frame.store_byte rep _ byte fits pos inside
  all_goals
    intro eq
    simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] at a b c low below
    have same := congrArg UInt32.toNat eq
    omega

end LeanKey.Machine.WotsGuardMemory

#print axioms LeanKey.Machine.WotsGuardMemory.keep
#print axioms LeanKey.Machine.WotsGuardMemory.saved
#print axioms LeanKey.Machine.WotsGuardMemory.represents
