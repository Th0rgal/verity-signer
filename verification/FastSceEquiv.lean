import Init
import Lean
namespace LeanKey.FastSceEquiv
abbrev Block := Fin 200 → UInt8
abbrev Words (count : Nat) := Fin count → Fin 4 → UInt8
def be32Byte (val index : Nat) : UInt8 := UInt8.ofNat (val >>> (8 * (3 - index)))
def pack (block : Block) : Words 50 := fun word byte => block ⟨4 * word.val + byte.val, by omega⟩
def unpack (words : Words 50) : Block := fun index => words ⟨index.val / 4, by omega⟩ ⟨index.val % 4, by omega⟩
theorem unpack_pack (block : Block) : unpack (pack block) = block := by
  funext index; exact congrArg block (Fin.ext (Nat.div_add_mod index.val 4))
def readFive (output : Block) : Words 5 := fun word byte => output ⟨4 * word.val + byte.val, by omega⟩
def trim (words : Words 5) : Fin 18 → UInt8 := fun index => words ⟨index.val / 4, by omega⟩ ⟨index.val % 4, by omega⟩
def first18 (output : Block) : Fin 18 → UInt8 := fun index => output ⟨index.val, by omega⟩
theorem trim_readFive (output : Block) : trim (readFive output) = first18 output := by
  funext index; exact congrArg output (Fin.ext (Nat.div_add_mod index.val 4))
def first32 (block : Block) : Fin 32 → UInt8 := fun idx => block ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩
def readEight (block : Block) : Words 8 := fun word byte => block ⟨4 * word.val + byte.val, by omega⟩
def trim32 (words : Words 8) : Fin 32 → UInt8 := fun idx => words ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
theorem trim32_readEight (block : Block) : trim32 (readEight block) = first32 block := by
  funext idx; exact congrArg block (Fin.ext (Nat.div_add_mod idx.val 4))
def RetainsRange (lo hi : Nat) (between : Nat → Words 50 → Words 50) : Prop :=
  ∀ step words (word : Fin 50), ¬(lo ≤ word.val ∧ word.val < hi) → between step words word = words word
abbrev Retains6 := RetainsRange 9 15
abbrev Retains10 := RetainsRange 9 19
abbrev Retains2 := RetainsRange 14 16
theorem retains6_implies_10 {between : Nat → Words 50 → Words 50}
    (h : Retains6 between) : Retains10 between := fun step words word out =>
  h step words word (fun inside => out ⟨inside.1, Nat.lt_trans inside.2 (by decide)⟩)
theorem outside_bounds {lo hi : Nat} (word : Fin 50) (byte : Fin 4)
    (out : ¬(lo ≤ word.val ∧ word.val < hi)) :
    4 * word.val + byte.val < 4 * lo ∨ 4 * hi ≤ 4 * word.val + byte.val := by
  cases Nat.lt_or_ge word.val lo with
  | inl h => exact Or.inl (by omega)
  | inr h =>
    have hhi : hi ≤ word.val := Nat.le_of_not_lt (fun lt => out ⟨h, lt⟩)
    exact Or.inr (by omega)
def patchRange (lo hi : Nat) (old fresh : Words 50) : Words 50 := fun word byte =>
  if lo ≤ word.val ∧ word.val < hi then fresh word byte else old word byte
theorem restageRange (lo hi : Nat) (between : Nat → Words 50 → Words 50)
    (kept : RetainsRange lo hi between) (step : Nat) (prev next : Block)
    (agree : ∀ (word : Fin 50) (byte : Fin 4),
      ¬(lo ≤ word.val ∧ word.val < hi) → pack next word byte = pack prev word byte) :
    patchRange lo hi (between step (pack prev)) (pack next) = pack next := by
  funext word byte
  by_cases changed : lo ≤ word.val ∧ word.val < hi
  · simp [patchRange, changed]
  · simp [patchRange, changed, kept step _ word changed, agree word byte changed]

-- Layer C1a: FORS leaf level (58 bytes: 36-byte prefix, 4-byte index, 18-byte leaf, 0x01 @ 58, 0x80 @ 135)
def forsLeafFull (pfx : Fin 36 → UInt8) (base pos : Nat) (payload : Fin 18 → UInt8) : Block :=
  fun index =>
    if h36 : index.val < 36 then pfx ⟨index.val, h36⟩
    else if index.val < 40 then be32Byte (base + pos) (index.val - 36)
    else if h58 : index.val < 58 then payload ⟨index.val - 40, by omega⟩
    else if index.val = 58 then 1 else if index.val = 135 then 128 else 0

theorem forsLeaf_agree (pfx : Fin 36 → UInt8) (base pos1 pos2 : Nat) (p1 p2 : Fin 18 → UInt8)
    (word : Fin 50) (byte : Fin 4) (out : ¬(9 ≤ word.val ∧ word.val < 15)) :
    pack (forsLeafFull pfx base pos2 p2) word byte =
      pack (forsLeafFull pfx base pos1 p1) word byte := by
  simp only [pack, forsLeafFull]
  cases outside_bounds word byte out with
  | inl low => simp [low]
  | inr high =>
    have n36 : ¬4 * word.val + byte.val < 36 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    have n40 : ¬4 * word.val + byte.val < 40 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    have n58 : ¬4 * word.val + byte.val < 58 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    simp [n36, n40, n58]

def forsLeafRef (permute : Block → Block) (pfx : Fin 36 → UInt8) (base : Nat)
    (inputs : Nat → Fin 18 → UInt8) : Nat → Nat → List Block × List (Fin 18 → UInt8)
  | _, 0 => ([], [])
  | pos, count + 1 =>
    let input := forsLeafFull pfx base pos (inputs pos)
    let tail := forsLeafRef permute pfx base inputs (pos + 1) count
    (input :: tail.1, first18 (permute input) :: tail.2)

def forsLeafRes (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (pfx : Fin 36 → UInt8) (base : Nat) (inputs : Nat → Fin 18 → UInt8)
    (staged : Words 50) : Nat → Nat → List Block × List (Fin 18 → UInt8)
  | _, 0 => ([], [])
  | pos, count + 1 =>
    let input := unpack staged
    let next := patchRange 9 15 (between pos staged)
      (pack (forsLeafFull pfx base (pos + 1) (inputs (pos + 1))))
    let tail := forsLeafRes permute between pfx base inputs next (pos + 1) count
    (input :: tail.1, trim (readFive (permute input)) :: tail.2)

theorem forsLeaf_all_steps (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (kept : Retains6 between) (pfx : Fin 36 → UInt8) (base pos count : Nat)
    (inputs : Nat → Fin 18 → UInt8) :
    forsLeafRes permute between pfx base inputs
        (pack (forsLeafFull pfx base pos (inputs pos))) pos count =
      forsLeafRef permute pfx base inputs pos count := by
  induction count generalizing pos with
  | zero => rfl
  | succ count ih =>
    have agree := forsLeaf_agree pfx base pos (pos + 1) (inputs pos) (inputs (pos + 1))
    simp only [forsLeafRes, forsLeafRef, unpack_pack, trim_readFive,
      restageRange 9 15 between kept pos _ _ agree, ih]

-- Layer C1b: FORS parent level (76 bytes: 36-byte prefix, 4-byte index, 36-byte pair, 0x01 @ 76, 0x80 @ 135)
def forsParentFull (pfx : Fin 36 → UInt8) (base pos : Nat) (payload : Fin 36 → UInt8) : Block :=
  fun index =>
    if h36 : index.val < 36 then pfx ⟨index.val, h36⟩
    else if index.val < 40 then be32Byte (base + pos) (index.val - 36)
    else if h76 : index.val < 76 then payload ⟨index.val - 40, by omega⟩
    else if index.val = 76 then 1 else if index.val = 135 then 128 else 0

theorem forsParent_agree (pfx : Fin 36 → UInt8) (base pos1 pos2 : Nat) (p1 p2 : Fin 36 → UInt8)
    (word : Fin 50) (byte : Fin 4) (out : ¬(9 ≤ word.val ∧ word.val < 19)) :
    pack (forsParentFull pfx base pos2 p2) word byte =
      pack (forsParentFull pfx base pos1 p1) word byte := by
  simp only [pack, forsParentFull]
  cases outside_bounds word byte out with
  | inl low => simp [low]
  | inr high =>
    have n36 : ¬4 * word.val + byte.val < 36 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    have n40 : ¬4 * word.val + byte.val < 40 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    have n76 : ¬4 * word.val + byte.val < 76 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    simp [n36, n40, n76]

def forsParentRef (permute : Block → Block) (pfx : Fin 36 → UInt8) (base : Nat)
    (inputs : Nat → Fin 36 → UInt8) : Nat → Nat → List Block × List (Fin 18 → UInt8)
  | _, 0 => ([], [])
  | pos, count + 1 =>
    let input := forsParentFull pfx base pos (inputs pos)
    let tail := forsParentRef permute pfx base inputs (pos + 1) count
    (input :: tail.1, first18 (permute input) :: tail.2)

def forsParentRes (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (pfx : Fin 36 → UInt8) (base : Nat) (inputs : Nat → Fin 36 → UInt8)
    (staged : Words 50) : Nat → Nat → List Block × List (Fin 18 → UInt8)
  | _, 0 => ([], [])
  | pos, count + 1 =>
    let input := unpack staged
    let next := patchRange 9 19 (between pos staged)
      (pack (forsParentFull pfx base (pos + 1) (inputs (pos + 1))))
    let tail := forsParentRes permute between pfx base inputs next (pos + 1) count
    (input :: tail.1, trim (readFive (permute input)) :: tail.2)

theorem forsParent_all_steps (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (kept : Retains10 between) (pfx : Fin 36 → UInt8) (base pos count : Nat)
    (inputs : Nat → Fin 36 → UInt8) :
    forsParentRes permute between pfx base inputs
        (pack (forsParentFull pfx base pos (inputs pos))) pos count =
      forsParentRef permute pfx base inputs pos count := by
  induction count generalizing pos with
  | zero => rfl
  | succ count ih =>
    have agree := forsParent_agree pfx base pos (pos + 1) (inputs pos) (inputs (pos + 1))
    simp only [forsParentRes, forsParentRef, unpack_pack, trim_readFive,
      restageRange 9 19 between kept pos _ _ agree, ih]

-- Layer C2: Counter search (62 bytes: 58-byte prefix, 4-byte counter @ 58..61, 0x01 @ 62, 0x80 @ 135; 32-byte HOUT[0..7])
def counterFull (pfx : Fin 58 → UInt8) (counter : Nat) : Block := fun index =>
  if h58 : index.val < 58 then pfx ⟨index.val, h58⟩
  else if index.val < 62 then be32Byte counter (index.val - 58)
  else if index.val = 62 then 1 else if index.val = 135 then 128 else 0

theorem counter_agree (pfx : Fin 58 → UInt8) (c1 c2 : Nat)
    (word : Fin 50) (byte : Fin 4) (out : ¬(14 ≤ word.val ∧ word.val < 16)) :
    pack (counterFull pfx c2) word byte = pack (counterFull pfx c1) word byte := by
  simp only [pack, counterFull]
  cases outside_bounds word byte out with
  | inl low =>
    have h58 : 4 * word.val + byte.val < 58 := Nat.lt_trans low (by decide)
    simp [h58]
  | inr high =>
    have n58 : ¬4 * word.val + byte.val < 58 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    have n62 : ¬4 * word.val + byte.val < 62 := Nat.not_lt_of_le (Nat.le_trans (by decide) high)
    simp [n58, n62]

def nibbleSum18 (digest : Fin 32 → UInt8) : Nat :=
  (List.finRange 18).foldl
    (fun acc i =>
      let b := (digest ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).toNat
      acc + b / 16 + b % 16) 0

def counterSearchRef (permute : Block → Block) (pfx : Fin 58 → UInt8) :
    Nat → Nat → Option (Nat × (Fin 32 → UInt8))
  | _, 0 => none
  | counter, fuel + 1 =>
    let digest := first32 (permute (counterFull pfx counter))
    if nibbleSum18 digest = 340 then some (counter, digest)
    else counterSearchRef permute pfx (counter + 1) fuel

def counterSearchRes (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (pfx : Fin 58 → UInt8) (staged : Words 50) :
    Nat → Nat → Option (Nat × (Fin 32 → UInt8))
  | _, 0 => none
  | counter, fuel + 1 =>
    let digest := trim32 (readEight (permute (unpack staged)))
    if nibbleSum18 digest = 340 then some (counter, digest)
    else
      let next := patchRange 14 16 (between counter staged) (pack (counterFull pfx (counter + 1)))
      counterSearchRes permute between pfx next (counter + 1) fuel

theorem counterSearch_all_steps (permute : Block → Block) (between : Nat → Words 50 → Words 50)
    (kept : Retains2 between) (pfx : Fin 58 → UInt8) (counter fuel : Nat) :
    counterSearchRes permute between pfx (pack (counterFull pfx counter)) counter fuel =
      counterSearchRef permute pfx counter fuel := by
  induction fuel generalizing counter with
  | zero => rfl
  | succ fuel ih =>
    have agree := counter_agree pfx counter (counter + 1)
    simp only [counterSearchRes, counterSearchRef, unpack_pack, trim32_readEight,
      restageRange 14 16 between kept counter _ _ agree, ih]

-- Hardware MSG SRAM retention state-machine model & boot check soundness + mutant refutations
structure HwModel where
  retains : Fin 50 → Bool
  resetWord : Fin 50 → Fin 4 → UInt8
def HwModel.between (hw : HwModel) (_step : Nat) (words : Words 50) : Words 50 :=
  fun word => if hw.retains word then words word else hw.resetWord word
def katVec (salt : UInt8) : Words 50 := fun word byte =>
  salt + UInt8.ofNat (4 * word.val + byte.val + 1)
theorem katVec_diff (word : Fin 50) : katVec 0 word ≠ katVec 0x80 word := by
  intro h; have h0 : katVec 0 word 0 = katVec 0x80 word 0 := congrArg (fun f => f 0) h
  clear h; revert word h0; decide +kernel
def katPatch : Words 50 := fun word byte => UInt8.ofNat (4 * word.val + byte.val + 97)
def NoBootCollision (readout : Words 50 → Fin 18 → UInt8) (lo hi : Nat)
    (hw : HwModel) (base : Words 50) : Prop :=
  let actual := patchRange lo hi (hw.between 0 base) katPatch
  let expected := patchRange lo hi base katPatch
  readout actual = readout expected → actual = expected
def eq18Loop (a b : Fin 18 → UInt8) : (i : Nat) → i ≤ 18 → Bool
  | 0, _ => true
  | i + 1, h => decide (a ⟨i, h⟩ = b ⟨i, h⟩) && eq18Loop a b i (Nat.le_of_lt h)
def eq18 (a b : Fin 18 → UInt8) : Bool := eq18Loop a b 18 (Nat.le_refl 18)
theorem eq18Loop_true {a b : Fin 18 → UInt8} :
    ∀ n (hn : n ≤ 18), eq18Loop a b n hn = true → ∀ (i : Fin 18), i.val < n → a i = b i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hn, h, i, hi => by
    simp only [eq18Loop, Bool.and_eq_true, decide_eq_true_eq] at h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl eq => subst eq; exact h.1
    | inr lt => exact eq18Loop_true n (Nat.le_of_lt hn) h.2 i lt
theorem eq18_true {a b : Fin 18 → UInt8} (h : eq18 a b = true) : a = b :=
  funext fun i => eq18Loop_true 18 (Nat.le_refl 18) h i i.isLt
def bootCheckRun (readout : Words 50 → Fin 18 → UInt8) (lo hi : Nat)
    (hw : HwModel) (base : Words 50) : Bool :=
  eq18 (readout (patchRange lo hi (hw.between 0 base) katPatch))
    (readout (patchRange lo hi base katPatch))
def bootRetentionCheck (readout : Words 50 → Fin 18 → UInt8) (hw : HwModel) : Bool :=
  bootCheckRun readout 9 15 hw (katVec 0) && bootCheckRun readout 9 15 hw (katVec 0x80) &&
  bootCheckRun readout 15 16 hw (katVec 0) && bootCheckRun readout 15 16 hw (katVec 0x80)

theorem bootCheck_sound (readout : Words 50 → Fin 18 → UInt8) (hw : HwModel)
    (dA6 : NoBootCollision readout 9 15 hw (katVec 0))
    (dB6 : NoBootCollision readout 9 15 hw (katVec 0x80))
    (dA1 : NoBootCollision readout 15 16 hw (katVec 0))
    (dB1 : NoBootCollision readout 15 16 hw (katVec 0x80))
    (ok : bootRetentionCheck readout hw = true) :
    (∀ w : Fin 50, hw.retains w = true) ∧
      Retains6 hw.between ∧ Retains10 hw.between ∧ Retains2 hw.between := by
  simp only [bootRetentionCheck, bootCheckRun, Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨hA6, hB6⟩, hA1⟩, hB1⟩
  have eA6 := dA6 (eq18_true hA6); have eB6 := dB6 (eq18_true hB6)
  have eA1 := dA1 (eq18_true hA1); have eB1 := dB1 (eq18_true hB1)
  have retainsOut : ∀ {lo hi : Nat}
      (eA : patchRange lo hi (hw.between 0 (katVec 0)) katPatch = patchRange lo hi (katVec 0) katPatch)
      (eB : patchRange lo hi (hw.between 0 (katVec 0x80)) katPatch = patchRange lo hi (katVec 0x80) katPatch)
      (word : Fin 50), ¬(lo ≤ word.val ∧ word.val < hi) → hw.retains word = true := by
    intro lo hi eA eB word out
    cases hr : hw.retains word with
    | true => rfl
    | false =>
      have eqW : katVec 0 word = katVec 0x80 word := by
        funext byte
        have bA := congrArg (fun g => g byte) (congrArg (fun f => f word) eA)
        have bB := congrArg (fun g => g byte) (congrArg (fun f => f word) eB)
        simp only [patchRange, out, ↓reduceIte, HwModel.between, hr] at bA bB
        exact bA.symm.trans bB
      exact False.elim (katVec_diff word eqW)
  have hAll : ∀ w : Fin 50, hw.retains w = true := fun w =>
    if h6 : 9 ≤ w.val ∧ w.val < 15 then retainsOut eA1 eB1 w (by omega)
    else retainsOut eA6 eB6 w h6
  have rAll : ∀ {lo hi}, RetainsRange lo hi hw.between :=
    fun _ _ word _ => by simp [HwModel.between, hAll word]
  exact ⟨hAll, rAll, rAll, rAll⟩

def xorDigest (words : Words 50) : Fin 18 → UInt8 := fun i =>
  let b := fun w : Fin 50 => words w ⟨i.val % 4, by omega⟩
  (List.finRange 50).foldl (fun acc w => acc ^^^ (b w * UInt8.ofNat (w.val + 1)))
    (words ⟨i.val, by omega⟩ ⟨0, by decide⟩)

def fullRetainHw : HwModel := ⟨fun _ => true, fun _ _ => 0⟩

theorem bootCheck_sound_nonvacuous :
    bootRetentionCheck xorDigest fullRetainHw = true ∧
    ((∀ w : Fin 50, fullRetainHw.retains w = true) ∧
      Retains6 fullRetainHw.between ∧ Retains10 fullRetainHw.between ∧ Retains2 fullRetainHw.between) := by
  have ok : bootRetentionCheck xorDigest fullRetainHw = true := by decide +kernel
  have same : ∀ base : Words 50, fullRetainHw.between 0 base = base := fun _ => rfl
  exact ⟨ok, bootCheck_sound xorDigest fullRetainHw
    (fun _ => by rw [same]) (fun _ => by rw [same]) (fun _ => by rw [same]) (fun _ => by rw [same]) ok⟩

def clobberPad33 : HwModel := ⟨fun word => word.val ≠ 33, fun _ _ => 0⟩
def clobberWord14 : HwModel := ⟨fun word => word.val ≠ 14, fun _ _ => 0⟩

theorem bootRetentionCheck_clobberPad33_false :
    bootRetentionCheck xorDigest clobberPad33 = false := by decide +kernel

theorem bootCheck_rejects_partial_wipe :
    bootRetentionCheck xorDigest clobberWord14 = false := by decide +kernel

theorem forsParent_clobber19_ne :
    let pfx : Fin 36 → UInt8 := fun _ => 0
    let inputs : Nat → Fin 36 → UInt8 := fun _ _ => 0
    let clobber19 : Nat → Words 50 → Words 50 := fun _ words word =>
      if word.val = 19 then fun _ => 0 else words word
    forsParentRes id clobber19 pfx 0 inputs (pack (forsParentFull pfx 0 0 (inputs 0))) 0 2 ≠
      forsParentRef id pfx 0 inputs 0 2 := by
  dsimp only
  apply mt (congrArg (fun trace : List Block × List (Fin 18 → UInt8) => (trace.1[1]?.getD (fun _ => 0)) 76))
  decide +kernel

theorem forsParent_offByOne_ne :
    let pfx : Fin 36 → UInt8 := fun _ => 0
    let inputs : Nat → Fin 36 → UInt8 := fun pos i => if pos = 1 ∧ i.val = 32 then 0x5a else 0
    let drop18 : Nat → Words 50 → Words 50 := fun _ words word => words word
    let buggyRes :=
      let input0 := forsParentFull pfx 0 0 (inputs 0)
      [input0, unpack (patchRange 9 18 (drop18 0 (pack input0)) (pack (forsParentFull pfx 0 1 (inputs 1))))]
    buggyRes ≠ (forsParentRef id pfx 0 inputs 0 2).1 := by
  dsimp only
  apply mt (congrArg (fun blocks : List Block => (blocks[1]?.getD (fun _ => 0)) 72))
  decide +kernel

open Lean Elab Command in
run_cmd do
  for root in [``unpack_pack, ``trim_readFive, ``trim32_readEight, ``retains6_implies_10,
      ``restageRange, ``forsLeaf_all_steps, ``forsParent_all_steps, ``counterSearch_all_steps,
      ``bootCheck_sound, ``bootCheck_sound_nonvacuous, ``bootRetentionCheck_clobberPad33_false,
      ``bootCheck_rejects_partial_wipe, ``forsParent_clobber19_ne, ``forsParent_offByOne_ne] do
    let deps ← liftCoreM <| Lean.collectAxioms root
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {root}"
    logInfo m!"{root}: {deps}"
end LeanKey.FastSceEquiv
