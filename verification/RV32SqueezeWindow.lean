import verification.RV32SqueezeRead
import verification.RV32SqueezeLast
import verification.RV32KeygenSponge

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeWindow

open LeanNative LeanNative.RV32Leaf LeanKey.Fast _root_.Spec.Fast

def index (pos : Fin 136) := pos.val.toUInt32

def start (pos : Fin 136) := pos.val / 8 * 8

def ptr (pos : Fin 136) := Wipe.base + (index pos &&& 0xfffffff8)

theorem bounds (pos : Fin 136) :
    index pos < 136 ∧ (index pos &&& 0xfffffff8) = UInt32.ofNat (start pos) ∧ start pos ≤ 128 := by
  revert pos; decide +kernel

theorem destination {dst : Region} {j : UInt32} (active : j < dst.len) :
    (dst.off + j).toNat < arena ∧ Wipe.base ≤ Wipe.base + (dst.off + j) ∧
    Wipe.base + (dst.off + j) < Wipe.limit ∧ 0xffff0000 + dst.off + (j + 1) ≠ 1 := by
  have fits := dst.fits
  rw [UInt32.lt_iff_toNat_lt] at active
  unfold arena at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [UInt32.toNat_add]; omega
  · simp only [Wipe.base, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.reduceToNat]; omega
  · simp only [Wipe.base, Wipe.limit, UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.reduceToNat]; omega
  · intro same
    have eq := congrArg UInt32.toNat same
    simp only [UInt32.toNat_add, UInt32.reduceToNat] at eq
    omega

theorem read {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (pos : Fin 136) (byte : Nat) (small : byte < 8) :
    allowed (ptr pos + byte.toUInt32) = true ∧
    data (ptr pos + byte.toUInt32) = at_ buf (start pos + byte) := by
  obtain ⟨_, mask, bound⟩ := bounds pos
  have fits : start pos + byte < arena := Nat.lt_trans (Nat.add_lt_add_of_le_of_lt bound small) (by decide)
  rw [ptr, mask, UInt32.add_assoc, ← UInt32.ofNat_add]
  refine ⟨permits _ ?_ (Frame.arena_bound _ fits), rep _ fits⟩
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_ofNat']
  change 1627389952 ≤ (1627389952 + (start pos + byte) % 4294967296) % 4294967296
  omega

def live (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  SqueezeLast.registers (SqueezeRead.registers regs data) (SqueezeRead.saved regs data)

def byteAt (buf : Buf) (pos : Fin 136) (byte : Nat) := (at_ buf (start pos + byte)).toUInt32

theorem lastAddr (regs : Frame.Regs) (data : RV32Memory.Bytes) (pos : Fin 136)
    (base : regs 18 = Wipe.base) (idx : regs 24 = index pos) :
    SqueezeLast.address (SqueezeRead.registers regs data) = ptr pos + 7 := by
  change (regs 24 ||| 7) + regs 18 = _
  rw [base, idx, UInt32.add_comm, ptr, UInt32.add_assoc]; exact congrArg (Wipe.base + ·) (SqueezeLast.offsets pos)

theorem lanes {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} {data : RV32Memory.Bytes} {buf : Buf} (pos : Fin 136)
    (base : regs 18 = Wipe.base) (idx : regs 24 = index pos)
    (rep : Frame.Represents data buf) (after : Frame.Represents (SqueezeRead.saved regs data) buf) :
    let loaded := live regs data
    loaded 20 = byteAt buf pos 0 ∧ loaded 26 = byteAt buf pos 1 ∧
    loaded 27 = byteAt buf pos 2 ∧ loaded 19 = byteAt buf pos 3 ∧
    loaded 22 = byteAt buf pos 4 ∧ loaded 23 = byteAt buf pos 5 ∧
    loaded 21 = byteAt buf pos 6 ∧ loaded 18 = byteAt buf pos 7 := by
  have address : SqueezeRead.address regs = ptr pos := by rw [SqueezeRead.address, base, idx, ptr]
  have first := (read permits rep pos 0 (by decide)).2
  rw [show (0 : Nat).toUInt32 = 0 from rfl, UInt32.add_zero] at first
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (data (SqueezeRead.address regs)).toUInt32 = _
    rw [address, first]; rfl
  all_goals
    simp only [live, SqueezeLast.registers, lastAddr regs data pos base idx]
    simp [SqueezeRead.registers, Wipe.called, address, byteAt]
  all_goals first
    | exact congrArg UInt8.toUInt32 (read permits after pos 1 (by decide)).2
    | exact congrArg UInt8.toUInt32 (read permits after pos 2 (by decide)).2
    | exact congrArg UInt8.toUInt32 (read permits after pos 3 (by decide)).2
    | exact congrArg UInt8.toUInt32 (read permits after pos 4 (by decide)).2
    | exact congrArg UInt8.toUInt32 (read permits after pos 5 (by decide)).2
    | exact congrArg UInt8.toUInt32 (read permits after pos 6 (by decide)).2
    | exact congrArg UInt8.toUInt32 (read permits after pos 7 (by decide)).2

theorem write {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf) (pos : Fin 136)
    {dst : Region} {j : UInt32} (active : j < dst.len) :
    Frame.Represents (RV32Memory.put data (Wipe.base + (dst.off + j)) (sb buf (index pos) (bounds pos).1))
      (wr dst buf j (index pos) active (bounds pos).1) := by
  have fits := (destination active).1
  have step := Frame.store_byte rep _ (sb buf (index pos) (bounds pos).1) fits
  simp only [store, dite_eq_left (show dst.off + j < 65536 from fits), setB] at step
  exact step

end LeanKey.Machine.SqueezeWindow

#print axioms LeanKey.Machine.SqueezeWindow.bounds
#print axioms LeanKey.Machine.SqueezeWindow.destination
#print axioms LeanKey.Machine.SqueezeWindow.lanes
#print axioms LeanKey.Machine.SqueezeWindow.write
