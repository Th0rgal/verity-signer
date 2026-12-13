import verification.RV32ChiLeft
import verification.RV32ChiRight
import verification.RV32ThetaParity

set_option autoImplicit false

namespace LeanKey.Machine.ChiNeighbors

open LeanNative LeanNative.RV32Leaf ReadSlice ThetaValue

private theorem past {ptr start : UInt32} (address : ptr - 8 = start) : ptr = start + 8 := by
  rw [← address, UInt32.sub_add_cancel]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem leftAccess {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (first second : UInt32)
    (addr1 : (((live 23 + live 25) <<< 3) + live 24) - 8 = Wipe.base + first)
    (addr2 : live 24 + ((RV32Word.load data (live 2 + 352) + live 23) <<< 3) = Wipe.base + second)
    (read1 : ∀ j : Fin 8, allowed (Wipe.base + (first + j.val.toUInt32)) = true)
    (read2 : allowed (Wipe.base + second) = true)
    (stack : RV32Memory.wordAllowed allowed (live 2 + 352) = true) :
    permits allowed data 0x60063ce0 live ChiLeft.events := by
  have ptr := past addr1
  simp [ChiLeft.events, permits, ReadSlice.access, applyOne, RV32Block.Permits, RV32Block.update,
    RV32Block.value, State.read, Wipe.called, RhoFetch.regs, Op.eval, ptr, addr2, stack, read2,
    UInt32.add_assoc]
  have firstByte := read1 0
  change allowed (Wipe.base + (first + 0)) = true at firstByte
  rw [UInt32.add_zero] at firstByte
  exact ⟨firstByte, read1 1, read1 2, read1 3, read1 4, read1 5, read1 6, read1 7⟩

theorem left (live : Reg → UInt32) (data : RV32Memory.Bytes) (first second : UInt32)
    (addr1 : (((live 23 + live 25) <<< 3) + live 24) - 8 = Wipe.base + first)
    (addr2 : live 24 + ((RV32Word.load data (live 2 + 352) + live 23) <<< 3) = Wipe.base + second) :
    let final := ChiLeft.registers live data
    let bytes := ThetaParity.bytes data
    final 10 = limb bytes (first + 4) ^^^ 0xffffffff ∧ final 11 = limb bytes first ∧
    final 20 = (bytes second).toUInt32 ∧ final 8 = Wipe.base + second ∧ final 18 = live 23 ∧
    final 9 = live 9 + 1 ∧ final 19 = live 19 ∧ final 2 = live 2 := by
  have ptr := past addr1
  simp [ChiLeft.registers, ChiLeft.events, ReadSlice.result, applyOne, RV32Block.update,
    RV32Block.value, State.read, Wipe.called, RhoFetch.regs, Op.eval, ptr, addr2]
  simp (config := { ground := true }) only [ThetaParity.bytes, limb, PackedWord.low,
    UInt32.add_assoc, UInt32.add_zero, UInt32.or_assoc, UInt32.or_comm, and_self]

theorem rightAccess {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (second : UInt32) (addr : live 8 = Wipe.base + second)
    (read : ∀ j : Fin 7, allowed (Wipe.base + (second + (j.val + 1).toUInt32)) = true)
    (w376 : RV32Memory.wordAllowed allowed (live 2 + 376) = true)
    (w352 : RV32Memory.wordAllowed allowed (live 2 + 352) = true)
    (w356 : RV32Memory.wordAllowed allowed (live 2 + 356) = true)
    (w360 : RV32Memory.wordAllowed allowed (live 2 + 360) = true) :
    permits allowed data 0x60063db2 live ChiRight.events := by
  simp [ChiRight.events, permits, ReadSlice.access, applyOne, RV32Block.Permits, RV32Block.update,
    State.read, Wipe.called, RhoFetch.regs, addr, UInt32.add_assoc,
    w376, w352, w356, w360]
  exact ⟨read 0, read 1, read 2, read 3, read 4, read 5, read 6⟩

theorem right (live : Reg → UInt32) (data : RV32Memory.Bytes) (second : UInt32)
    (addr : live 8 = Wipe.base + second) (byte0 : live 20 = (ThetaParity.bytes data second).toUInt32) :
    let final := ChiRight.registers live data
    let bytes := ThetaParity.bytes data
    let word := fun off => RV32Word.load data (live 2 + off)
    final 21 = live 11 ^^^ 0xffffffff ∧
    final 9 = word 360 ^^^ ((live 11 ^^^ 0xffffffff) &&& limb bytes second) ∧
    final 8 = word 356 ^^^ (word 352 &&& limb bytes (second + 4)) ∧
    final 22 = live 9 ∧ final 23 = live 18 ∧ final 19 = live 19 ∧
    final 2 = live 2 ∧ final 24 = word 376 := by
  simp [ChiRight.registers, ChiRight.events, ReadSlice.result, applyOne, RV32Block.update,
    RV32Block.value, State.read, Wipe.called, RhoFetch.regs, Op.eval, addr, byte0]
  simp (config := { ground := true }) only [ThetaParity.bytes, limb, PackedWord.low,
    UInt32.add_assoc, UInt32.or_assoc, UInt32.or_comm, UInt32.and_comm, and_self]

end LeanKey.Machine.ChiNeighbors

#print axioms LeanKey.Machine.ChiNeighbors.leftAccess
#print axioms LeanKey.Machine.ChiNeighbors.left
#print axioms LeanKey.Machine.ChiNeighbors.rightAccess
#print axioms LeanKey.Machine.ChiNeighbors.right
