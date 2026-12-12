import verification.RV32SealRange

set_option autoImplicit false

namespace LeanKey.Machine.SealPrefix

open LeanNative LeanNative.RV32Leaf SealRange
open LeanNative.RV32Memory (Bytes Writable put)

def entry : UInt32 := 0x60066004
def image : List UInt8 := [
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xc0, 0x43,
  0x23, 0x80, 0x04, 0x00, 0x85, 0x04, 0xe3, 0x97, 0x84, 0xfe]

def Inv (flag : UInt8) (index : Nat) (regs : Regs) : Prop :=
  regs 9 = addr index ∧ regs 8 = addr 23000 ∧ regs 18 = flag.toUInt32

theorem step {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (permits : Wipe.Permits allowed) (flag : UInt8) :
    Iteration fetch allowed entry 0x6006601a 11 23000 (Inv flag) := by
  intro index regs data inside ready
  obtain ⟨cursor, stop, saved⟩ := ready
  have room := permitted permits (by omega : index < 65536)
  have next : addr index + 1 = addr (index + 1) := by
    rw [addr, addr, UInt32.ofNat_add, UInt32.add_assoc]; rfl
  have last : addr (index + 1) = addr 23000 ↔ index + 1 = 23000 := by
    rw [← UInt32.toNat_inj, absolute _ (by omega), absolute _ (by decide), Nat.add_left_cancel_iff]
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  have call : BoxCall.Code fetch 0x60066004 0xffffc000 0x43c := by
    unfold BoxCall.Code
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; decide +kernel
  unfold entry
  rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call runtime call regs) allowed data) 3]
  rw [RV32Memory.store_next ⟨9, 0, 0⟩]
  case notReg =>
    change fetchInst fetch 0x60066010 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl
  case decoded =>
    change RV32Memory.storeAt fetch 0x60066010 = _
    simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, loaded]; rfl
  case permitted => simpa [RV32Memory.Store.address, State.read, Wipe.called, cursor] using room
  rw [RV32Memory.reg_next (.addi 9 1) (by
    change fetchInst fetch 0x60066014 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [RV32Memory.reg_next (.equality false false 9 8 0xffffffee) (by
    change fetchInst fetch 0x60066016 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute, State.read,
    State.write, Wipe.called, cursor, stop, next, last, Inv]
  refine ⟨_, ⟨?_, rfl⟩, ⟨rfl, stop, saved⟩, ?_⟩
  · split <;> simp [*]
  · intro reg member
    have disjoint : ∀ reg : Reg, reg = 2 ∨ reg = 3 ∨ reg = 4 ∨ 21 ≤ reg ∧ reg ≤ 27 →
        reg ≠ 9 ∧ reg ≠ 10 ∧ reg ≠ 11 ∧ reg ≠ 1 := by decide
    have diff := disjoint reg member
    simp [diff.1, diff.2.1, diff.2.2.1, diff.2.2.2]

end LeanKey.Machine.SealPrefix

#print axioms LeanKey.Machine.SealPrefix.step
