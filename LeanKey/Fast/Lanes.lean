set_option linter.unusedSimpArgs false
/-
  LeanKey.Fast.Lanes: 64-bit lanes stored little-endian in a fixed 400-byte array (50 lanes), the
  buffer form of the Keccak state used on the chip. Reads and writes use `uget`/`uset` with
  `UInt32` indices, so the code lowers without `Nat`, `List` or allocation.
-/

namespace LeanKey.Fast

/-- The arena size in bytes. -/
abbrev arena : Nat := 65536

/-- The working arena. Bytes 0 to 399 are 50 lanes of 8 bytes (lanes 0 to 24 the state, 25 to 49
a scratch copy); the bytes after them hold hash inputs and outputs, so that hashing reads and
writes one buffer and allocates nothing. -/
structure Buf where
  data : ByteArray
  size_eq : data.size = arena

theorem size_uset (a : ByteArray) (i : USize) (v : UInt8) (h) : (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

theorem uget_uset (a : ByteArray) (i : USize) (v : UInt8) (h) (j : USize) (hj) :
    (a.uset i v h).uget j hj = if i = j then v else a.uget j (by rw [size_uset] at hj; exact hj) := by
  cases a with | mk d =>
  have hd : j.toNat < d.size := by rw [size_uset] at hj; exact hj
  have e : ∀ (x : Array UInt8) (hx : j.toNat < x.size), x = d.set i.toNat v h →
      x[j.toNat] = if i = j then v else d[j.toNat] := by
    intro x hx hxd; subst hxd
    rw [Array.getElem_set]
    by_cases hij : i = j
    · simp [hij]
    · have : i.toNat ≠ j.toNat := fun e => hij (USize.toNat_inj.mp e)
      simp [hij, this]
  exact e _ hj rfl

theorem off {i k : UInt32} (h : i < 50) (hk : k < 8) :
    (8 * i + k).toUSize.toNat = 8 * i.toNat + k.toNat := by
  have := UInt32.lt_iff_toNat_lt.mp h
  have := UInt32.lt_iff_toNat_lt.mp hk
  simp only [UInt32.toNat_toUSize, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat] at *
  omega

theorem off_lt {i k : UInt32} (h : i < 50) (hk : k < 8) (s : Buf) :
    (8 * i + k).toUSize.toNat < s.data.size := by
  rw [off h hk, s.size_eq]; unfold arena
  have := UInt32.lt_iff_toNat_lt.mp h
  have := UInt32.lt_iff_toNat_lt.mp hk
  simp only [UInt32.reduceToNat] at *
  omega

/-- Byte `k` of lane `i`, shifted into place. -/
@[inline] def byte (s : Buf) (i k : UInt32) (h : i < 50) (hk : k < 8) : UInt64 :=
  (s.data.uget (8 * i + k).toUSize (off_lt h hk s)).toUInt64 <<< (8 * k.toUInt64)

/-- Lane `i`. -/
@[inline] def ld (s : Buf) (i : UInt32) (h : i < 50) : UInt64 :=
  byte s i 0 h (by decide) ||| byte s i 1 h (by decide) ||| byte s i 2 h (by decide) |||
    byte s i 3 h (by decide) ||| byte s i 4 h (by decide) ||| byte s i 5 h (by decide) |||
    byte s i 6 h (by decide) ||| byte s i 7 h (by decide)

/-- Write byte `k` of `v` into lane `i`. -/
@[inline] def put (s : Buf) (i k : UInt32) (v : UInt64) (h : i < 50) (hk : k < 8) : Buf :=
  ⟨s.data.uset (8 * i + k).toUSize (v >>> (8 * k.toUInt64)).toUInt8 (off_lt h hk s),
    by rw [size_uset, s.size_eq]⟩

/-- Set lane `i` to `v`. -/
@[inline] def st (s : Buf) (i : UInt32) (v : UInt64) (h : i < 50) : Buf :=
  let s := put s i 0 v h (by decide)
  let s := put s i 1 v h (by decide)
  let s := put s i 2 v h (by decide)
  let s := put s i 3 v h (by decide)
  let s := put s i 4 v h (by decide)
  let s := put s i 5 v h (by decide)
  let s := put s i 6 v h (by decide)
  put s i 7 v h (by decide)

/-! ### Read after write -/

theorem off_eq {i j k k' : UInt32} (h : i < 50) (hj : j < 50) (hk : k < 8) (hk' : k' < 8) :
    (8 * i + k).toUSize = (8 * j + k').toUSize ↔ i = j ∧ k = k' := by
  constructor
  · intro e
    have e := congrArg USize.toNat e
    rw [off h hk, off hj hk'] at e
    have := UInt32.lt_iff_toNat_lt.mp hk
    have := UInt32.lt_iff_toNat_lt.mp hk'
    simp only [UInt32.reduceToNat] at *
    exact ⟨UInt32.toNat_inj.mp (by omega), UInt32.toNat_inj.mp (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem byte_put (s : Buf) (i k j k' : UInt32) (v : UInt64) (h : i < 50) (hk : k < 8)
    (hj : j < 50) (hk' : k' < 8) :
    byte (put s i k v h hk) j k' hj hk' =
      if i = j ∧ k = k' then (v >>> (8 * k.toUInt64)).toUInt8.toUInt64 <<< (8 * k'.toUInt64)
      else byte s j k' hj hk' := by
  simp only [byte, put, uget_uset, off_eq h hj hk hk']
  split <;> simp_all

/-- Byte `k` of `v`, in place. -/
abbrev bp (v : UInt64) (k : UInt32) : UInt64 :=
  (v >>> (8 * k.toUInt64)).toUInt8.toUInt64 <<< (8 * k.toUInt64)

abbrev PackBit (v : UInt64) (n : Nat) : Prop :=
  (bp v 0 ||| bp v 1 ||| bp v 2 ||| bp v 3 ||| bp v 4 ||| bp v 5 ||| bp v 6 ||| bp v 7).toBitVec.getLsbD n =
    v.toBitVec.getLsbD n

theorem packBit (v : UInt64) : ∀ n, n < 64 → PackBit v n
  | 0, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 1, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 2, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 3, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 4, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 5, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 6, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 7, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 8, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 9, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 10, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 11, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 12, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 13, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 14, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 15, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 16, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 17, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 18, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 19, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 20, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 21, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 22, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 23, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 24, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 25, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 26, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 27, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 28, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 29, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 30, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 31, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 32, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 33, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 34, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 35, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 36, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 37, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 38, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 39, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 40, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 41, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 42, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 43, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 44, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 45, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 46, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 47, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 48, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 49, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 50, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 51, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 52, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 53, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 54, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 55, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 56, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 57, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 58, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 59, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 60, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 61, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 62, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | 63, _ => by simp only [PackBit, bp, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp
  | _ + 64, h => absurd h (by omega)

/-- The bytes of a lane, put back together. -/
theorem pack_bytes (v : UInt64) :
    bp v 0 ||| bp v 1 ||| bp v 2 ||| bp v 3 ||| bp v 4 ||| bp v 5 ||| bp v 6 ||| bp v 7 = v :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq (packBit v))

theorem ld_st (s : Buf) (i j : UInt32) (v : UInt64) (h : i < 50) (hj : j < 50) :
    ld (st s i v h) j hj = if i = j then v else ld s j hj := by
  by_cases e : i = j
  · subst e
    simp only [ld, st, byte_put, true_and]
    simp (config := {decide := true}) only [ite_true, ite_false]
    exact pack_bytes v
  · simp [ld, st, byte_put, e]

end LeanKey.Fast
