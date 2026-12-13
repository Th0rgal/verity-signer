import verification.RV32RhoMemory
import verification.RV32RhoPointers

set_option autoImplicit false

namespace LeanKey.Machine.RhoSweep

open LeanNative LeanNative.RV32Leaf RoundsStack RhoLayout RhoPointers

def steps : Nat → Nat
  | 0 => 0
  | count + 1 => steps count + cost (count + 1)

def update (index : Lane) (original : RV32Memory.Bytes) (top : UInt32)
    (current : RV32Memory.Machine) (n : Nat) : RV32Memory.Machine :=
  let value := (original (Wipe.base + offset index n)).toUInt32
  ⟨⟨pc (n + 1), RhoFetch.regs (before n current.cpu.regs) (dst n) value⟩,
    RhoFetch.saved current.data top value (slot n)⟩

def result (index : Lane) (top : UInt32) (initial : RV32Memory.Machine) : Nat → RV32Memory.Machine
  | 0 => initial
  | count + 1 => update index initial.data top (result index top initial count) (count + 1)

def Invariant (index : Lane) (top : UInt32) (original : RV32Memory.Bytes)
    (count : Nat) (current : RV32Memory.Machine) :=
  current.cpu.pc = pc (count + 1) ∧ Live index top (count + 1) current.cpu.regs ∧
    RhoMemory.Good top original current.data

theorem bounds (index : Lane) (i : Fin 87) : Wipe.base ≤ Wipe.base + offset index (i.val + 1) ∧
    Wipe.base + offset index (i.val + 1) < Wipe.limit := by
  have fits : (offset index (i.val + 1)).toNat < 200 := (addresses index i).2
  rw [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
  change 1627389952 ≤ (1627389952 + (offset index (i.val + 1)).toNat) % 4294967296 ∧
    (1627389952 + (offset index (i.val + 1)).toNat) % 4294967296 < 1627455488
  constructor <;> omega

theorem sweep {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) (index : Lane) (initial : RV32Memory.Machine)
    (start : initial.cpu.pc = pc 1) (live : Live index (sp regs) 1 initial.cpu.regs)
    (count : Nat) (fits : count ≤ 87) :
    RV32Memory.run fetch allowed (steps count) initial = some (result index (sp regs) initial count) ∧
    Invariant index (sp regs) initial.data count (result index (sp regs) initial count) := by
  induction count with
  | zero => exact ⟨rfl, start, live, fun _ _ => rfl, rfl, rfl, rfl⟩
  | succ count ih =>
    let i : Fin 87 := ⟨count, fits⟩
    let mid := result index (sp regs) initial count
    obtain ⟨ran, here, known, good⟩ := ih (Nat.le_of_succ_le fits)
    have top : before (i.val + 1) mid.cpu.regs 2 = sp regs := (top_eq ..).trans known.1
    obtain ⟨lo, hi⟩ := bounds index i
    have read := one code runtime allowed mid.cpu.regs mid.data i _
      ((congrArg (· + off (i.val + 1)) (source known fits)).trans (addresses index i).1)
      (permits _ lo hi) (by rw [top]; exact RhoMemory.access stack i)
    dsimp only at read
    rw [top, show mid.data (Wipe.base + offset index (i.val + 1)) = _ from good.1 _ hi,
      show pc (i.val + 1) = mid.cpu.pc from here.symm] at read
    rw [steps, RV32Memory.run_append ran, result]
    exact ⟨read, rfl, RhoPointers.advance known _, RhoMemory.extend stack i _ good⟩

theorem endPoint : steps 87 = 872 ∧ pc 88 = 0x600635d6 := by decide +kernel

end LeanKey.Machine.RhoSweep

#print axioms LeanKey.Machine.RhoSweep.bounds
#print axioms LeanKey.Machine.RhoSweep.sweep
#print axioms LeanKey.Machine.RhoSweep.endPoint
