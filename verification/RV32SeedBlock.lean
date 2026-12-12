import verification.RV32CopyBlock

namespace LeanKey.Machine.SeedBlock

open LeanNative.RV32Leaf

def start (index : Nat) : UInt32 :=
  if index = 32 then 0x60070dbc else 0x600709c8 + UInt32.ofNat (32 * index)

abbrev Code (fetch : Fetch) (index : Nat) :=
  CopyBlock.Block fetch (start index) (start (index + 1)) (400 + UInt32.ofNat index)
    (740 + UInt32.ofNat index) (decide (index < 31))

theorem last_short : start 32 = start 31 + 20 ∧ start 32 ≠ start 31 + 32 := by decide

end LeanKey.Machine.SeedBlock

#print axioms LeanKey.Machine.SeedBlock.last_short
