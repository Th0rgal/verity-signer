import verification.RV32LanePack

set_option autoImplicit false

namespace LeanKey.Machine.Padding

open LeanNative.RV32Leaf LeanKey.Fast

def domain (index size tag : UInt32) : UInt32 :=
  (Op.sltu.eval 0 (index ^^^ size) + 0xffffffff) &&& tag

def terminal (pos : UInt32) : UInt32 :=
  Op.sltu.eval (pos + 0xffffff79) 1 <<< 7

theorem domain_eq (index size : UInt32) (tag : UInt8) :
    domain index size tag.toUInt32 = (if index = size then tag else 0).toUInt32 := by
  by_cases same : index = size
  · have ones : ∀ byte : UInt8, 0xffffffff &&& byte.toUInt32 = byte.toUInt32 := by decide
    simp [domain, Op.eval, same, ones]
  · have pos := UInt32.pos_iff_ne_zero.mpr (mt UInt32.xor_eq_zero_iff.mp same)
    simp [domain, Op.eval, pos, same]

theorem terminal_eq (pos : UInt32) :
    terminal pos = (if pos = 135 then (128 : UInt8) else 0).toUInt32 := by
  have zero : pos + 0xffffff79 = 0 ↔ pos = 135 := by
    constructor
    · intro eq
      have add := congrArg (· + (135 : UInt32)) eq
      simpa only [UInt32.add_assoc, show (0xffffff79 + 135 : UInt32) = 0 from rfl,
        UInt32.add_zero, UInt32.zero_add] using add
    · intro eq; subst pos; rfl
  simp only [terminal, Op.eval, UInt32.lt_one_iff, zero]
  split <;> rfl

theorem final_byte (input : Buf) (region : Region) (tag : UInt8) (base pos : UInt32) :
    (rdz input region (base + pos)).toUInt32 ^^^ terminal pos ^^^
      domain (base + pos) region.len tag.toUInt32 = (inB input region tag true base pos).toUInt32 := by
  simp only [domain_eq, terminal_eq, inB, ↓reduceIte, UInt8.toUInt32_xor, UInt32.xor_assoc]
  rw [UInt32.xor_comm (ite (pos = 135) (128 : UInt8) 0).toUInt32]

theorem interior (input : Buf) (region : Region) (tag : UInt8) (base lane offset : UInt32)
    (early : offset < 7) :
    let pos := 8 * lane + offset
    (rdz input region (base + pos)).toUInt32 ^^^ domain (base + pos) region.len tag.toUInt32 =
      (inB input region tag true base pos).toUInt32 := by
  have ne : 8 * lane + offset ≠ 135 := by
    rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_add, UInt32.toNat_mul]
    rw [UInt32.lt_iff_toNat_lt] at early
    simp only [UInt32.reduceToNat] at *
    omega
  simpa only [terminal_eq, ite_eq_right ne, show (0 : UInt8).toUInt32 = 0 from rfl, UInt32.xor_zero]
    using final_byte input region tag base (8 * lane + offset)

theorem pack (input : Buf) (region : Region) (tag : UInt8) (fin : Bool) (base lane : UInt32) :
    let byte := fun offset => (inB input region tag fin base (8 * lane + offset)).toUInt32
    LanePack.pack (byte 0) (byte 1) (byte 2) (byte 3) (byte 4) (byte 5) (byte 6) (byte 7) =
      lw input region tag fin base lane := by
  simp [LanePack.pack, lw]

theorem first (input : Buf) (region : Region) (tag : UInt8) :
    let byte := fun pos => (inB input region tag true 0 pos).toUInt32
    LanePack.pack (byte 0) (byte 1) (byte 2) (byte 3) (byte 4) (byte 5) (byte 6) (byte 7) =
      lw input region tag true 0 0 := by
  simpa only [UInt32.mul_zero, UInt32.zero_add] using pack input region tag true 0 0

theorem coincident : domain 135 135 31 ^^^ terminal 135 = 159 ∧
    domain 135 135 31 ^^^ terminal 135 ≠ domain 135 135 31 := by decide

end LeanKey.Machine.Padding

#print axioms LeanKey.Machine.Padding.domain_eq
#print axioms LeanKey.Machine.Padding.terminal_eq
#print axioms LeanKey.Machine.Padding.final_byte
#print axioms LeanKey.Machine.Padding.interior
#print axioms LeanKey.Machine.Padding.pack
#print axioms LeanKey.Machine.Padding.first
#print axioms LeanKey.Machine.Padding.coincident
