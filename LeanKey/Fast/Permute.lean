/-
  LeanKey.Fast.Permute: Keccak-f[1600] on a `Buf` (lanes 0 to 24 the state, 25 to 49 scratch),
  with `UInt32` loop counters and no `Nat`, `List` or allocation. `Spec/Fast/Permute.lean` proves
  it equal to `LeanKey.Keccak.keccakF1600`.
-/
import LeanKey.Fast.Lanes
import LeanKey.Fast.Idx

namespace LeanKey.Fast

def rotF (x n : UInt64) : UInt64 := if n = 0 then x else (x <<< n) ||| (x >>> (64 - n))

def rhoF : UInt32 → UInt64
  | 0 => 0 | 1 => 1 | 2 => 62 | 3 => 28 | 4 => 27 | 5 => 36 | 6 => 44 | 7 => 6 | 8 => 55
  | 9 => 20 | 10 => 3 | 11 => 10 | 12 => 43 | 13 => 25 | 14 => 39 | 15 => 41 | 16 => 45
  | 17 => 15 | 18 => 21 | 19 => 8 | 20 => 18 | 21 => 2 | 22 => 61 | 23 => 56 | _ => 14

def rcF : UInt32 → UInt64
  | 0 => 0x0000000000000001 | 1 => 0x0000000000008082 | 2 => 0x800000000000808A
  | 3 => 0x8000000080008000 | 4 => 0x000000000000808B | 5 => 0x0000000080000001
  | 6 => 0x8000000080008081 | 7 => 0x8000000000008009 | 8 => 0x000000000000008A
  | 9 => 0x0000000000000088 | 10 => 0x0000000080008009 | 11 => 0x000000008000000A
  | 12 => 0x000000008000808B | 13 => 0x800000000000008B | 14 => 0x8000000000008089
  | 15 => 0x8000000000008003 | 16 => 0x8000000000008002 | 17 => 0x8000000000000080
  | 18 => 0x000000000000800A | 19 => 0x800000008000000A | 20 => 0x8000000080008081
  | 21 => 0x8000000000008080 | 22 => 0x0000000080000001 | _ => 0x8000000080008008

/-- Where lane `i` lands under pi. -/
@[inline] def piDst (i : UInt32) : UInt32 := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- A property of every lane index, checked on the 25 of them. -/
theorem all25 {P : UInt32 → Prop} (hP : ∀ n : Fin 25, P (UInt32.ofNat n)) (i : UInt32)
    (h : i < 25) : P i := by
  have hi := UInt32.lt_iff_toNat_lt.mp h
  have := hP ⟨i.toNat, by simpa using hi⟩
  simpa using this

theorem piDst_lt : ∀ i : UInt32, i < 25 → 25 + piDst i < 50 :=
  all25 (P := fun i => 25 + piDst i < 50) (by decide)

theorem nb1_lt : ∀ i : UInt32, i < 25 → 25 + 5 * (i / 5) + (i + 1) % 5 < 50 :=
  all25 (P := fun i => 25 + 5 * (i / 5) + (i + 1) % 5 < 50) (by decide)

theorem nb2_lt : ∀ i : UInt32, i < 25 → 25 + 5 * (i / 5) + (i + 2) % 5 < 50 :=
  all25 (P := fun i => 25 + 5 * (i / 5) + (i + 2) % 5 < 50) (by decide)

/-- The parity of column `x`. -/
@[inline] def col (s : Buf) (x : UInt32) (h : x < 5) : UInt64 :=
  ld s x (by idx) ^^^ ld s (x + 5) (by idx) ^^^ ld s (x + 10) (by idx) ^^^
    ld s (x + 15) (by idx) ^^^ ld s (x + 20) (by idx)

/-- Theta of lane `i`. -/
@[inline] def theta (s : Buf) (i : UInt32) (h : i < 25) : UInt64 :=
  ld s i (by idx) ^^^ col s ((i + 4) % 5) (by idx) ^^^ rotF (col s ((i + 1) % 5) (by idx)) 1

/-- Theta, rho and pi of lanes `i` to 24, into the scratch lanes. -/
def trp (s : Buf) (i : UInt32) : Buf :=
  if h : i < 25 then
    trp (st s (25 + piDst i) (rotF (theta s i h) (rhoF i)) (piDst_lt i h)) (i + 1)
  else s
termination_by 25 - i.toNat
decreasing_by idx

/-- Chi of lanes `i` to 24, from the scratch lanes back into the state. -/
def chiF (s : Buf) (i : UInt32) : Buf :=
  if h : i < 25 then
    chiF (st s i (ld s (25 + i) (by idx) ^^^
      (~~~ ld s (25 + 5 * (i / 5) + (i + 1) % 5) (nb1_lt i h) &&&
        ld s (25 + 5 * (i / 5) + (i + 2) % 5) (nb2_lt i h)))
      (by idx)) (i + 1)
  else s
termination_by 25 - i.toNat
decreasing_by idx

/-- Rounds `r` to 23. -/
def roundsF (s : Buf) (r : UInt32) : Buf :=
  if r < 24 then
    let s := chiF (trp s 0) 0
    roundsF (st s 0 (ld s 0 (by decide) ^^^ rcF r) (by decide)) (r + 1)
  else s
termination_by 24 - r.toNat
decreasing_by idx

def permute (s : Buf) : Buf := roundsF s 0

end LeanKey.Fast
