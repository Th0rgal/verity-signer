import verification.RV32FullRead
import verification.RV32FullLoad
import verification.RV32LoopRegion

set_option autoImplicit false

namespace LeanKey.Machine.FullBounds

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def byte (block : Fin 5) (lane : UInt32) (buf : Buf) (idx : Fin 8) :=
  inB buf LeafFinal.src 1 false (WholeRead.offset block) (8 * lane + idx.val.toUInt32)

theorem index (block : Fin 5) (lane offset : UInt32) :
    FullEntry.position block lane + (8 + offset) = WholeRead.offset block + (8 * lane + offset) := by
  rw [FullEntry.position, FullEntry.Phase.offset, UInt32.add_assoc, LoopRegion.index]

theorem inside (block : Fin 5) {lane : UInt32} (active : lane < 17) (idx : Fin 8) :
    FullEntry.position block lane + (8 + idx.val.toUInt32) < LeafFinal.src.len := by
  have limit : (WholeRead.offset block).toNat ≤ 544 := (by decide : ∀ pos : Fin 5,
    (WholeRead.offset pos).toNat ≤ 544) block
  have small : idx.val.toUInt32.toNat < 8 := (by decide : ∀ pos : Fin 8, pos.val.toUInt32.toNat < 8) idx
  change lane.toNat < 17 at active
  rw [index, UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_mul]
  change (_ + (8 * lane.toNat % 4294967296 + _) % 4294967296) % 4294967296 < 688
  omega

theorem load {block : Fin 5} {lane : UInt32} (active : lane < 17) (idx : Fin 8)
    {buf : Buf} {data : RV32Memory.Bytes} (rep : Frame.Represents data buf) :
    let src := LeafFinal.src.off + FullEntry.position block lane
    let delta := 8 + idx.val.toUInt32
    (src + delta) >>> 16 = 0 ∧ LeafSeed.inner (Wipe.base + src + delta) = true ∧
      data (Wipe.base + src + delta) = byte block lane buf idx := by
  obtain ⟨_, bound, can, value⟩ := RegionValue.read LeafSeed.region.1 rep LeafFinal.src rfl
    (inside block active idx)
  dsimp only
  rw [UInt32.add_assoc Wipe.base, UInt32.add_assoc, UInt32.add_comm LeafFinal.src.off]
  refine ⟨?_, can, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)
  · rw [value, index]; rfl

theorem read {fetch : Fetch} {idx : Fin 7} (code : FullLoad.Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {block : Fin 5} {lane : UInt32} (active : lane < 17)
    {buf : Buf} {data : RV32Memory.Bytes} (rep : Frame.Represents data buf) (regs : Frame.Regs)
    (zero : regs 8 = 0) (src : regs 21 = LeafFinal.src.off + FullEntry.position block lane)
    (ptr : regs 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)) :
    RV32Memory.run fetch LeafSeed.inner 15 ⟨⟨(FullLoad.site idx).pc, regs⟩, data⟩ =
      some ⟨⟨FullLoad.next idx, FullLoad.registers idx regs data⟩, data⟩ ∧
    FullLoad.registers idx regs data (FullLoad.site idx).dst = (byte block lane buf idx.castSucc).toUInt32 := by
  have disp : (FullLoad.site idx).disp = 8 + idx.castSucc.val.toUInt32 :=
    (by decide : ∀ pos : Fin 7, (FullLoad.site pos).disp = 8 + pos.castSucc.val.toUInt32) idx
  obtain ⟨high, can, value⟩ := load (block := block) active idx.castSucc rep
  refine ⟨FullLoad.run code runtime _ regs data ?_ ?_, ?_⟩
  · rw [zero, UInt32.zero_add, src, disp]; exact high
  · rw [FullLoad.address, ptr, zero, UInt32.add_zero, disp]; exact can
  · rw [FullLoad.registers, ite_eq_left rfl, FullLoad.address, ptr, zero, UInt32.add_zero, disp, value]

end LeanKey.Machine.FullBounds

#print axioms LeanKey.Machine.FullBounds.index
#print axioms LeanKey.Machine.FullBounds.inside
#print axioms LeanKey.Machine.FullBounds.load
#print axioms LeanKey.Machine.FullBounds.read
