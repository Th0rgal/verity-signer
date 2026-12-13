import verification.RV32RhoPointers
import verification.RV32Frame


set_option autoImplicit false

namespace LeanKey.Machine.PiInputs

def index (pos : UInt32) : Nat :=
  if pos = 180 then 24 else if pos = 56 then 79 else if pos = 60 then 80 else
  ((if 276 ≤ pos then 368 else if 184 ≤ pos then 372 else 376) - pos.toNat) / 4

def Inputs (regs : Frame.Regs) (word : UInt32 → UInt32) (bytes : UInt32 → UInt8) : Prop :=
  (∀ pos : UInt32, 36 ≤ pos ∧ pos ≤ 368 ∧ pos.toNat % 4 = 0 →
    word pos = (bytes (RhoPointers.offset 0 (index pos))).toUInt32) ∧
  regs 20 = (bytes 16).toUInt32 ∧ regs 8 = (bytes 17).toUInt32 ∧
  regs 9 = (bytes 182).toUInt32 ∧ regs 22 = (bytes 183).toUInt32

theorem inverse (pos : UInt32) (lo : 36 ≤ pos) (hi : pos ≤ 368)
    (aligned : pos.toNat % 4 = 0) (later : pos ≠ 368) :
    ∃ i : Fin 87, i.val + 1 = index pos ∧
      RhoLayout.dst (i.val + 1) = 10 ∧ (RhoLayout.pos (i.val + 1)).toUInt32 = pos := by
  have table : ∀ k : Fin 83, let p := (36 + 4 * k.val).toUInt32
      let n := index p
      0 < n ∧ n ≤ 87 ∧ RhoLayout.dst n = 10 ∧ (RhoLayout.pos n).toUInt32 = p := by
    decide +kernel
  change 36 ≤ pos.toNat at lo
  change pos.toNat ≤ 368 at hi
  have lt : pos.toNat ≠ 368 := fun eq => later (UInt32.toNat_inj.mp eq)
  let k : Fin 83 := ⟨(pos.toNat - 36) / 4, by omega⟩
  have eq : (36 + 4 * k.val).toUInt32 = pos := by
    apply UInt32.toNat_inj.mp
    change (36 + 4 * ((pos.toNat - 36) / 4)) % 4294967296 = pos.toNat
    omega
  have h := table k
  dsimp only at h
  rw [eq] at h
  obtain ⟨positive, bounded, dst, slot⟩ := h
  let i : Fin 87 := ⟨index pos - 1, by omega⟩
  have n : i.val + 1 = index pos := Nat.sub_add_cancel positive
  exact ⟨i, n, n ▸ dst, n ▸ slot⟩

end LeanKey.Machine.PiInputs

#print axioms LeanKey.Machine.PiInputs.inverse
