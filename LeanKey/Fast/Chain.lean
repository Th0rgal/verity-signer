/-
  LeanKey.Fast.Chain: the keyed hash `th` and the WOTS+C chain on the arena. `th` hashes a region
  in place with the sponge; a chain keeps its input `P || address || value` in one 58-byte region,
  rewrites the last address word and hashes the region onto its value bytes at each step.
  `Spec/Fast/Chain.lean` proves it equal to `LeanKey.chain`.
-/
import LeanKey.Fast.Sponge

namespace LeanKey.Fast

theorem region_add (r : Region) {a : UInt32} (h : a.toNat ≤ r.len.toNat) :
    (r.off + a).toNat = r.off.toNat + a.toNat := by
  have := r.fits; unfold arena at this
  rw [UInt32.toNat_add]; omega

/-- The `l` bytes of `r` from byte `a` on. -/
@[inline] def Region.sub (r : Region) (a l : UInt32) (h : a.toNat + l.toNat ≤ r.len.toNat) :
    Region :=
  Region.mk' (r.off + a) l (by rw [region_add r (by omega)]; have := r.low; omega)
    (by rw [region_add r (by omega)]; have := r.fits; omega)

theorem in_arena {q : UInt32} (h : q.toNat < arena) (s : Buf) : q.toUSize.toNat < s.data.size := by
  rw [s.size_eq]; simp only [UInt32.toNat_toUSize]; exact h

/-- Set byte `q` of the arena. -/
@[inline] def setB (s : Buf) (q : UInt32) (v : UInt8) (h : q.toNat < arena) : Buf :=
  ⟨s.data.uset q.toUSize v (in_arena h s), by rw [size_uset, s.size_eq]⟩

theorem region_idx (r : Region) {k : UInt32} (h : k < r.len) : (r.off + k).toNat < arena := by
  have := UInt32.lt_iff_toNat_lt.mp h
  rw [region_add r (by omega)]; have := r.fits; omega

theorem put_dec {k len : UInt32} (h : k < len) : len.toNat - (k + 1).toNat < len.toNat - k.toNat := by
  have := len.toNat_lt; idx

/-- Write `x` big-endian into region `r`, from byte `k` on. -/
def putBE (r : Region) (x : UInt64) (s : Buf) (k : UInt32) : Buf :=
  if h : k < r.len then
    putBE r x (setB s (r.off + k) (x >>> (8 * (r.len - 1 - k)).toUInt64).toUInt8 (region_idx r h))
      (k + 1)
  else s
termination_by r.len.toNat - k.toNat
decreasing_by exact put_dec h

/-- `th` in place: the first `dst.len` bytes of Keccak-256 of region `src`, into region `dst`. -/
@[inline] def thF (src dst : Region) (s : Buf) : Buf := sponge 0x01 src dst s

/-- The parts of a 58-byte chain region: bytes 0 to 35 the key and the fixed address fields,
36 to 39 the last address word, 40 to 57 the value. -/
@[inline] def wordR (r : Region) (h : 58 ≤ r.len.toNat) : Region := r.sub 36 4 (by simp; omega)
@[inline] def valR (r : Region) (h : 58 ≤ r.len.toNat) : Region := r.sub 40 18 (by simp; omega)
@[inline] def inR (r : Region) (h : 58 ≤ r.len.toNat) : Region := r.sub 0 58 (by simp; omega)

theorem chain_dec {j stop : UInt32} (h : j < stop) :
    stop.toNat - (j + 1).toNat < stop.toNat - j.toNat := by
  have := stop.toNat_lt; idx

/-- Steps `j` to `stop - 1` of a chain: write `j` as the last address word, then hash. -/
def chainF (r : Region) (h : 58 ≤ r.len.toNat) (s : Buf) (j stop : UInt32) : Buf :=
  if hj : j < stop then
    chainF r h (thF (inR r h) (valR r h) (putBE (wordR r h) j.toUInt64 s 0)) (j + 1) stop
  else s
termination_by stop.toNat - j.toNat
decreasing_by exact chain_dec hj

end LeanKey.Fast
