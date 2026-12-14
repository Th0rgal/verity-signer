import Init

namespace LeanKey.ResidentTemplate

abbrev Region := Fin 58 → UInt8
abbrev Block := Fin 200 → UInt8
abbrev Words (count : Nat) := Fin count → Fin 4 → UInt8

def beByte (step index : Nat) : UInt8 :=
  UInt8.ofNat (step >>> (8 * (39 - index)))

def full (region : Region) (step : Nat) : Block := fun index =>
  if valid : index.val < 58 then
    if 36 ≤ index.val ∧ index.val < 40 then beByte step index.val
    else region ⟨index.val, valid⟩
  else if index.val = 58 then 1 else if index.val = 135 then 128 else 0

def publish (region : Region) (step : Nat) (digest : Fin 18 → UInt8) : Region :=
  fun index => if index.val < 36 then region index
    else if index.val < 40 then beByte step index.val
    else digest ⟨index.val - 40, by omega⟩

def pack (block : Block) : Words 50 := fun word byte =>
  block ⟨4 * word.val + byte.val, by omega⟩

def unpack (words : Words 50) : Block := fun index =>
  words ⟨index.val / 4, by omega⟩ ⟨index.val % 4, by omega⟩

theorem unpack_pack (block : Block) : unpack (pack block) = block := by
  funext index
  exact congrArg block (Fin.ext (Nat.div_add_mod index.val 4))

def rewrite (word : Fin 50) : Prop := 9 ≤ word.val ∧ word.val < 15

theorem rewrite_bytes (word : Fin 50) (byte : Fin 4) :
    rewrite word ↔ 36 ≤ 4 * word.val + byte.val ∧ 4 * word.val + byte.val < 60 := by
  unfold rewrite
  revert word byte
  decide +kernel

def patch (old : Words 50) (region : Region) (step : Nat) : Words 50 :=
  fun word byte =>
    let index := 4 * word.val + byte.val
    if 9 ≤ word.val ∧ word.val < 15 then
      if index < 40 then beByte step index
      else if valid : index < 58 then region ⟨index, valid⟩
      else if index = 58 then 1 else 0
    else old word byte

def Retains (between : Nat → Words 50 → Words 50) : Prop :=
  ∀ step words word, ¬rewrite word → between step words word = words word

def initial (region : Region) (step : Nat) : Words 50 := pack fun index =>
  if 36 ≤ index.val ∧ index.val < 40 then beByte step index.val
  else if valid : index.val < 58 then region ⟨index.val, valid⟩
  else if index.val = 135 then 0x80 else if index.val = 58 then 0x01 else 0

theorem initial_full (region : Region) (step : Nat) :
    initial region step = pack (full region step) := by
  apply congrArg pack
  funext index
  unfold full
  by_cases valid : index.val < 58
  · simp [valid]
  · have late : ¬(36 ≤ index.val ∧ index.val < 40) := fun inside =>
      valid (Nat.lt_trans inside.2 (by decide))
    by_cases last : index.val = 135 <;> simp [valid, late, last]

theorem restage (between : Nat → Words 50 → Words 50) (kept : Retains between)
    (region : Region) (step : Nat) (digest : Fin 18 → UInt8) :
    patch (between step (pack (full region step))) (publish region step digest) (step + 1) =
      pack (full (publish region step digest) (step + 1)) := by
  funext word byte
  by_cases changed : 9 ≤ word.val ∧ word.val < 15
  · have bounds := (rewrite_bytes word byte).mp changed
    have notEnd : 4 * word.val + byte.val ≠ 135 := by omega
    simp only [patch, ite_eq_left changed, pack, full, bounds.1, true_and, ite_eq_right notEnd]
    by_cases valid : 4 * word.val + byte.val < 58
    · simp [valid]
    · have late : ¬4 * word.val + byte.val < 40 := by omega
      simp [valid, late]
  · have bounds := mt (rewrite_bytes word byte).mpr changed
    simp only [patch, changed, ↓reduceIte, kept step _ word changed, pack, full]
    split
    · rename_i valid
      have low := Nat.lt_of_not_ge (fun ge => bounds ⟨ge, Nat.lt_trans valid (by decide)⟩)
      simp [publish, low, Nat.not_le.mpr low]
    · rfl

def readFive (output : Block) : Words 5 := fun word byte =>
  output ⟨4 * word.val + byte.val, by omega⟩

def trim (words : Words 5) : Fin 18 → UInt8 := fun index =>
  words ⟨index.val / 4, by omega⟩ ⟨index.val % 4, by omega⟩

def first18 (output : Block) : Fin 18 → UInt8 := fun index =>
  output ⟨index.val, by omega⟩

theorem trim_readFive (output : Block) : trim (readFive output) = first18 output := by
  funext index
  exact congrArg output (Fin.ext (Nat.div_add_mod index.val 4))

abbrev Trace := List Block × Region

def reference (permute : Block → Block) (region : Region) (step : Nat) : Nat → Trace
  | 0 => ([], region)
  | count + 1 =>
    let input := full region step
    let next := publish region step (first18 (permute input))
    let tail := reference permute next (step + 1) count
    (input :: tail.1, tail.2)

def resident (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (region : Region) (step : Nat) (staged : Words 50) : Nat → Trace
  | 0 => ([], region)
  | count + 1 =>
    let input := unpack staged
    let next := publish region step (trim (readFive (permute input)))
    let fresh := patch (between step staged) next (step + 1)
    let tail := resident permute between next (step + 1) fresh count
    (input :: tail.1, tail.2)

theorem all_steps (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (kept : Retains between) (region : Region) (step count : Nat) :
    resident permute between region step (initial region step) count =
      reference permute region step count := by
  simp only [initial_full]
  induction count generalizing region step with
  | zero => rfl
  | succ count previous =>
    simp only [resident, reference, unpack_pack, trim_readFive, restage between kept, previous]

theorem lost_padding_changes_second_input :
    let region : Region := fun _ => 0
    let loseEnd := fun (_ : Nat) (words : Words 50) (word : Fin 50) =>
      if word.val = 33 then fun _ => (0 : UInt8) else words word
    resident id loseEnd region 0 (initial region 0) 2 ≠ reference id region 0 2 := by
  dsimp only
  apply mt (congrArg (fun trace : Trace => (trace.1[1]?.getD (fun _ => 0)) 135))
  decide +kernel

#print axioms initial_full
#print axioms unpack_pack
#print axioms rewrite_bytes
#print axioms restage
#print axioms trim_readFive
#print axioms all_steps
#print axioms lost_padding_changes_second_input

end LeanKey.ResidentTemplate
