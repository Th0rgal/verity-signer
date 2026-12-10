/-
  LeanKey.Fast.Sponge: Keccak-256 and SHAKE256 on the arena. The message is read from a region of
  the arena and the output written to a region, both at or after byte 400, so the lanes are never
  overwritten by data. Absorbing loads whole lanes, as `LeanKey.Keccak.absorbBlock` does;
  squeezing writes byte by byte. No allocation and no `Nat` at run time.
  `Spec/Fast/Sponge.lean` proves it equal to `LeanKey.Keccak`.
-/
import LeanKey.Fast.Permute

namespace LeanKey.Fast

/-- A region of the arena: `off + len ≤ arena`, starting at or after the lanes. Offset and
length are packed in one `UInt64` (`off + len * 2^32`), so a region is a scalar at run time and
building one allocates nothing. -/
structure Region where
  packed : UInt64
  low' : 400 ≤ packed.toUInt32.toNat
  fits' : packed.toUInt32.toNat + (packed / 4294967296).toUInt32.toNat ≤ arena

@[inline] def Region.off (r : Region) : UInt32 := r.packed.toUInt32
@[inline] def Region.len (r : Region) : UInt32 := (r.packed / 4294967296).toUInt32
theorem Region.low (r : Region) : 400 ≤ r.off.toNat := r.low'
theorem Region.fits (r : Region) : r.off.toNat + r.len.toNat ≤ arena := r.fits'

theorem pack_off (o l : UInt32) : (o.toUInt64 + l.toUInt64 * 4294967296).toUInt32 = o := by
  apply UInt32.toNat_inj.mp
  have := o.toNat_lt; have := l.toNat_lt
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64,
    UInt64.reduceToNat]
  omega

theorem pack_len (o l : UInt32) :
    ((o.toUInt64 + l.toUInt64 * 4294967296) / 4294967296).toUInt32 = l := by
  apply UInt32.toNat_inj.mp
  have := o.toNat_lt; have := l.toNat_lt
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul,
    UInt32.toNat_toUInt64, UInt64.reduceToNat]
  omega

/-- The region of `l` bytes at `o`. -/
@[inline] def Region.mk' (o l : UInt32) (h1 : 400 ≤ o.toNat) (h2 : o.toNat + l.toNat ≤ arena) :
    Region :=
  ⟨o.toUInt64 + l.toUInt64 * 4294967296, by rw [pack_off]; exact h1,
    by rw [pack_off, pack_len]; exact h2⟩

@[simp] theorem Region.off_mk' (o l h1 h2) : (Region.mk' o l h1 h2).off = o := pack_off o l
@[simp] theorem Region.len_mk' (o l h1 h2) : (Region.mk' o l h1 h2).len = l := pack_len o l

theorem region_lt (r : Region) (j : UInt32) (h : j < r.len) (s : Buf) :
    (r.off + j).toUSize.toNat < s.data.size := by
  have := r.fits; have := UInt32.lt_iff_toNat_lt.mp h
  rw [s.size_eq]; simp only [UInt32.toNat_toUSize, UInt32.toNat_add] at *; unfold arena at *; omega

/-- Byte `j` of region `r`. -/
@[inline] def rd (s : Buf) (r : Region) (j : UInt32) (h : j < r.len) : UInt8 :=
  s.data.uget (r.off + j).toUSize (region_lt r j h s)

/-- Byte `q` of the message, zero past its end. -/
@[inline] def rdz (s : Buf) (r : Region) (q : UInt32) : UInt8 :=
  if h : q < r.len then rd s r q h else 0

/-- Byte `p` of the block starting at message byte `base`; the last block (`fin`) carries the
padding: `dom` after the message and `0x80` in its last byte. -/
@[inline] def inB (s : Buf) (r : Region) (dom : UInt8) (fin : Bool) (base p : UInt32) : UInt8 :=
  if fin then
    rdz s r (base + p) ^^^ (if base + p = r.len then dom else 0) ^^^ (if p = 135 then 0x80 else 0)
  else rdz s r (base + p)

/-- Lane `i` of that block, little-endian. -/
@[inline] def lw (s : Buf) (r : Region) (dom : UInt8) (fin : Bool) (base i : UInt32) : UInt64 :=
  let b := fun k : UInt32 => (inB s r dom fin base (8 * i + k)).toUInt64 <<< (8 * k).toUInt64
  0 ||| b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7

/-- XOR lanes `i` to 16 of the block into the state. -/
def xorLanes (r : Region) (dom : UInt8) (fin : Bool) (base : UInt32) (s : Buf) (i : UInt32) : Buf :=
  if h : i < 17 then
    xorLanes r dom fin base (st s i (ld s i (by idx) ^^^ lw s r dom fin base i) (by idx)) (i + 1)
  else s
termination_by 17 - i.toNat
decreasing_by idx

/-- Set lanes `i` to 24 to zero. -/
def zeroF (s : Buf) (i : UInt32) : Buf :=
  if h : i < 25 then zeroF (st s i 0 (by idx)) (i + 1) else s
termination_by 25 - i.toNat
decreasing_by idx

/-- The run-time test for a whole block, on `UInt32`. -/
theorem whole_iff (base len : UInt32) :
    (base ≤ len ∧ 136 ≤ len - base) ↔ base.toNat + 136 ≤ len.toNat := by
  constructor
  · intro ⟨a, b⟩
    have a' := UInt32.le_iff_toNat_le.mp a
    have b' := UInt32.le_iff_toNat_le.mp b
    rw [UInt32.toNat_sub_of_le _ _ a] at b'; simp only [UInt32.reduceToNat] at b'; omega
  · intro h
    have a : base ≤ len := UInt32.le_iff_toNat_le.mpr (by omega)
    refine ⟨a, UInt32.le_iff_toNat_le.mpr ?_⟩
    rw [UInt32.toNat_sub_of_le _ _ a]; simp only [UInt32.reduceToNat]; omega

theorem absorb_dec {base len : UInt32} (h : base ≤ len ∧ 136 ≤ len - base) :
    len.toNat + 1 - (base + 136).toNat < len.toNat + 1 - base.toNat := by
  have := (whole_iff base len).mp h
  have := len.toNat_lt; idx

/-- Absorb the message from byte `base`: whole blocks while 136 bytes remain, then the padded last
block. -/
def absorbF (r : Region) (dom : UInt8) (s : Buf) (base : UInt32) : Buf :=
  if h : base ≤ r.len ∧ 136 ≤ r.len - base then
    absorbF r dom (permute (xorLanes r dom false base s 0)) (base + 136)
  else permute (xorLanes r dom true base s 0)
termination_by r.len.toNat + 1 - base.toNat
decreasing_by exact absorb_dec h

theorem lane_lt {p : UInt32} (h : p < 136) : p / 8 < 50 := by idx

/-- Byte `p` of the rate (`p < 136`): byte `p % 8` of lane `p / 8`. -/
@[inline] def sb (s : Buf) (p : UInt32) (h : p < 136) : UInt8 :=
  (ld s (p / 8) (lane_lt h) >>> (8 * (p % 8)).toUInt64).toUInt8

/-- Write output byte `j` of `r` from rate byte `p`. -/
@[inline] def wr (r : Region) (s : Buf) (j p : UInt32) (h : j < r.len) (hp : p < 136) : Buf :=
  ⟨s.data.uset (r.off + j).toUSize (sb s p hp) (region_lt r j h s), by rw [size_uset, s.size_eq]⟩

theorem squeeze_dec {j len : UInt32} (h : j < len) :
    len.toNat - (j + 1).toNat < len.toNat - j.toNat := by
  have := len.toNat_lt; idx

theorem pos_succ {p : UInt32} (hp : p < 136) (e : ¬ p + 1 = 136) : p + 1 < 136 := by
  have : (p + 1).toNat ≠ (136 : UInt32).toNat := fun x => e (UInt32.toNat_inj.mp x)
  idx

/-- Write output bytes `j` onward, `p` bytes into the current rate. -/
def squeezeF (r : Region) (s : Buf) (j p : UInt32) (hp : p < 136) : Buf :=
  if h : j < r.len then
    let s := wr r s j p h hp
    if e : p + 1 = 136 then
      if j + 1 < r.len then squeezeF r (permute s) (j + 1) 0 (by decide)
      else s
    else squeezeF r s (j + 1) (p + 1) (pos_succ hp e)
  else s
termination_by r.len.toNat - j.toNat
decreasing_by all_goals exact squeeze_dec h

/-- The sponge: hash region `src` with first padding byte `dom`, then fill region `dst`. -/
def sponge (dom : UInt8) (src dst : Region) (s : Buf) : Buf :=
  squeezeF dst (absorbF src dom (zeroF s 0) 0) 0 0 (by decide)

end LeanKey.Fast
