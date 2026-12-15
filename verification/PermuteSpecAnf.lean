import LeanNative.Semantics.RV32SymEval
import Spec.Fast.Permute

set_option autoImplicit false

namespace LeanKey.CheckedPermute

open LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Anf LeanKey.Fast Spec.Fast

/-! ### Constructive ANF Specification and `Buf` Bridge -/

theorem toUSize_toNat_lt {n : Nat} (h : n < arena) : n.toUSize.toNat = n := by
  have h1 : n < USize.size := Nat.lt_of_lt_of_le (by unfold arena at h; omega) USize.le_size
  rw [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt h1

def bufByte (s : Buf) (p : Nat) (hp : p < arena) : UInt8 :=
  s.data.uget p.toUSize (by rw [s.size_eq, toUSize_toNat_lt hp]; exact hp)

def bufEnv (s : Buf) (v : Nat) : Bool :=
  if h : v / 8 < arena then (bufByte s (v / 8) h).toBitVec.getLsbD (v % 8) else false

def laneBitAnf (lane b : Nat) : Anf := Anf.var (64 * lane + b)

def colBitAnf (x b : Nat) : Anf :=
  ((((laneBitAnf x b).xor (laneBitAnf (x + 5) b)).xor (laneBitAnf (x + 10) b)).xor
    (laneBitAnf (x + 15) b)).xor (laneBitAnf (x + 20) b)

def thetaBitAnf (i b : Nat) : Anf :=
  ((laneBitAnf i b).xor (colBitAnf ((i + 4) % 5) b)).xor (colBitAnf ((i + 1) % 5) ((b + 63) % 64))

def trpSpecBit (i b : Nat) : Anf :=
  let r := (rhoF (UInt32.ofNat i)).toNat
  thetaBitAnf i ((b + 64 - r) % 64)

def trpSpecByte (i k : Nat) : SymByte :=
  SymByte.ofBits
    (trpSpecBit i (8 * k + 0)) (trpSpecBit i (8 * k + 1))
    (trpSpecBit i (8 * k + 2)) (trpSpecBit i (8 * k + 3))
    (trpSpecBit i (8 * k + 4)) (trpSpecBit i (8 * k + 5))
    (trpSpecBit i (8 * k + 6)) (trpSpecBit i (8 * k + 7))

def chiSpecBit (i b : Nat) : Anf :=
  let row := 5 * (i / 5)
  let a := laneBitAnf (25 + i) b
  let b1 := laneBitAnf (25 + row + (i + 1) % 5) b
  let b2 := laneBitAnf (25 + row + (i + 2) % 5) b
  match b1.not.and? b2 with
  | some prod => a.xor prod
  | none => Anf.zero

def chiSpecByte (i k : Nat) : SymByte :=
  SymByte.ofBits
    (chiSpecBit i (8 * k + 0)) (chiSpecBit i (8 * k + 1))
    (chiSpecBit i (8 * k + 2)) (chiSpecBit i (8 * k + 3))
    (chiSpecBit i (8 * k + 4)) (chiSpecBit i (8 * k + 5))
    (chiSpecBit i (8 * k + 6)) (chiSpecBit i (8 * k + 7))

def iotaSpecByte (r k : Nat) : SymByte :=
  let rcByte : UInt8 := (rcF (UInt32.ofNat r) >>> UInt64.ofNat (8 * k)).toUInt8
  (SymByte.var (8 * k)).xor (.const rcByte)

/-! ### Memory-to-`Buf` Bridge and `st` Byte Semantics -/

def ArenaMatchesBuf (data : Bytes) (s : Buf) : Prop :=
  ∀ p : Nat, (hp : p < 400) →
    data (0x40000 + UInt32.ofNat p) = bufByte s p (by unfold arena; omega)

theorem symByte_var_eval_buf (s : Buf) (p : Nat) (hp : p < arena) :
    (SymByte.var (8 * p)).eval (bufEnv s) = bufByte s p hp := by
  have hb (m : Nat) (hm : m < 8) : Anf.eval (bufEnv s) (Anf.var (8 * p + m)) = (bufByte s p hp).toBitVec.getLsbD m := by
    simp only [Anf.eval_var, bufEnv]
    have hd : (8 * p + m) / 8 = p := by omega
    have hm' : (8 * p + m) % 8 = m := by omega
    simp only [hd, hp, dite_true, hm']
  unfold SymByte.var SymByte.eval
  exact pack8_eq_of_bits _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.add_zero] using hb 0 (by decide))
    (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
    (hb 4 (by decide)) (hb 5 (by decide)) (hb 6 (by decide)) (hb 7 (by decide))

theorem bufByte_put (s : Buf) (lane k : UInt32) (v : UInt64) (hl : lane < 50) (hk : k < 8)
    (p : Nat) (hp : p < arena) :
    bufByte (LeanKey.Fast.put s lane k v hl hk) p hp =
      if p = 8 * lane.toNat + k.toNat then (v >>> (8 * k.toUInt64)).toUInt8 else bufByte s p hp := by
  unfold bufByte LeanKey.Fast.put
  rw [uget_uset]
  have heq : ((8 * lane + k).toUSize = p.toUSize) ↔ p = 8 * lane.toNat + k.toNat := by
    constructor
    · intro h
      have h1 := congrArg USize.toNat h
      rw [off hl hk, toUSize_toNat_lt hp] at h1; exact h1.symm
    · intro h; apply USize.toNat_inj.mp; rw [off hl hk, toUSize_toNat_lt hp]; exact h.symm
  by_cases h : p = 8 * lane.toNat + k.toNat
  · have h1 : (8 * lane + k).toUSize = p.toUSize := heq.mpr h
    simp only [h1, h, ite_true]
  · have h1 : (8 * lane + k).toUSize ≠ p.toUSize := fun e => h (heq.mp e)
    simp only [h1, h, ite_false]

theorem bufByte_st (s : Buf) (lane : UInt32) (v : UInt64) (hl : lane < 50) (p : Nat) (hp : p < arena) :
    bufByte (st s lane v hl) p hp =
      if 8 * lane.toNat ≤ p ∧ p < 8 * lane.toNat + 8 then
        (v >>> UInt64.ofNat (8 * (p - 8 * lane.toNat))).toUInt8
      else bufByte s p hp := by
  unfold st
  simp only [bufByte_put, UInt32.reduceToNat]
  by_cases hr : 8 * lane.toNat ≤ p ∧ p < 8 * lane.toNat + 8
  · simp only [hr]
    have hne {a b : Nat} (h : a ≠ b) : ¬(8 * lane.toNat + a = 8 * lane.toNat + b) := by omega
    have hsub (k : Nat) : 8 * lane.toNat + k - 8 * lane.toNat = k := by omega
    have hcases : p = 8 * lane.toNat + 0 ∨ p = 8 * lane.toNat + 1 ∨ p = 8 * lane.toNat + 2 ∨
        p = 8 * lane.toNat + 3 ∨ p = 8 * lane.toNat + 4 ∨ p = 8 * lane.toNat + 5 ∨
        p = 8 * lane.toNat + 6 ∨ p = 8 * lane.toNat + 7 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · subst h0; simp only [hne (by decide : 0 ≠ 7), hne (by decide : 0 ≠ 6), hne (by decide : 0 ≠ 5), hne (by decide : 0 ≠ 4), hne (by decide : 0 ≠ 3), hne (by decide : 0 ≠ 2), hne (by decide : 0 ≠ 1), ite_false, ite_true, hsub]; rfl
    · subst h1; simp only [hne (by decide : 1 ≠ 7), hne (by decide : 1 ≠ 6), hne (by decide : 1 ≠ 5), hne (by decide : 1 ≠ 4), hne (by decide : 1 ≠ 3), hne (by decide : 1 ≠ 2), ite_false, ite_true, hsub]; rfl
    · subst h2; simp only [hne (by decide : 2 ≠ 7), hne (by decide : 2 ≠ 6), hne (by decide : 2 ≠ 5), hne (by decide : 2 ≠ 4), hne (by decide : 2 ≠ 3), ite_false, ite_true, hsub]; rfl
    · subst h3; simp only [hne (by decide : 3 ≠ 7), hne (by decide : 3 ≠ 6), hne (by decide : 3 ≠ 5), hne (by decide : 3 ≠ 4), ite_false, ite_true, hsub]; rfl
    · subst h4; simp only [hne (by decide : 4 ≠ 7), hne (by decide : 4 ≠ 6), hne (by decide : 4 ≠ 5), ite_false, ite_true, hsub]; rfl
    · subst h5; simp only [hne (by decide : 5 ≠ 7), hne (by decide : 5 ≠ 6), ite_false, ite_true, hsub]; rfl
    · subst h6; simp only [hne (by decide : 6 ≠ 7), ite_false, ite_true, hsub]; rfl
    · subst h7; simp only [ite_true, hsub]; rfl
  · simp only [hr, ite_false]
    have ho (k : Nat) (hk : k < 8) : p ≠ 8 * lane.toNat + k := fun heq => hr ⟨by omega, by omega⟩
    simp only [ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide),
      ho 4 (by decide), ho 5 (by decide), ho 6 (by decide), ho 7 (by decide), ite_false]

/-! ### Bit-level Lemmas Connecting `Buf` and `ld` to `bufEnv` -/

private theorem uint64_shr_byte_lsb (v : UInt64) (k m : Nat) (hk : k < 8) (hm : m < 8) :
    ((v >>> UInt64.ofNat (8 * k)).toUInt8).toBitVec.getLsbD m = v.toBitVec.getLsbD (8 * k + m) := by
  have hmod : ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat = 8 * k := by
    simp only [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
    change (8 * k % 2 ^ 64) % 64 = 8 * k; omega
  change ((v >>> UInt64.ofNat (8 * k)).toBitVec.setWidth 8).getLsbD m = _
  rw [BitVec.getLsbD_setWidth, decide_eq_true hm, Bool.true_and, UInt64.toBitVec_shiftRight]
  change (v.toBitVec >>> ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat).getLsbD m = _
  rw [BitVec.getLsbD_ushiftRight, hmod]

private theorem uint64_shl_lsb (x sh : UInt64) (b : Nat) (hb : b < 64) :
    (x <<< sh).toBitVec.getLsbD b =
      (decide (sh.toNat % 64 ≤ b) && x.toBitVec.getLsbD (b - sh.toNat % 64)) := by
  rw [UInt64.toBitVec_shiftLeft]
  have hmod : (sh.toBitVec % 64).toNat = sh.toNat % 64 := by simp [BitVec.toNat_umod]
  change (x.toBitVec <<< (sh.toBitVec % 64).toNat).getLsbD b = _
  rw [BitVec.getLsbD_shiftLeft, hmod]
  by_cases hlt : b < sh.toNat % 64
  · simp [hb, hlt, show ¬(sh.toNat % 64 ≤ b) by omega]
  · simp [hb, hlt, show sh.toNat % 64 ≤ b by omega]

private theorem uint64_shr_lsb (x sh : UInt64) (b : Nat) :
    (x >>> sh).toBitVec.getLsbD b = x.toBitVec.getLsbD (sh.toNat % 64 + b) := by
  rw [UInt64.toBitVec_shiftRight]
  have hmod : (sh.toBitVec % 64).toNat = sh.toNat % 64 := by simp [BitVec.toNat_umod]
  change (x.toBitVec >>> (sh.toBitVec % 64).toNat).getLsbD b = _
  rw [BitVec.getLsbD_ushiftRight, hmod]

theorem bufEnv_lane (s : Buf) (j : Nat) (hj : j < 50) (b : Nat) (hb : b < 64) :
    bufEnv s (64 * j + b) = (ld s (UInt32.ofNat j) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega)).toBitVec.getLsbD b := by
  have hj50 : UInt32.ofNat j < 50 := by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega
  have hbyte (k : UInt32) (hk' : k < 8) :
      (byte s (UInt32.ofNat j) k hj50 hk').toBitVec.getLsbD b =
        (decide (8 * k.toNat ≤ b) && decide (b - 8 * k.toNat < 8) &&
          (bufByte s (8 * j + k.toNat) (by have hk : k.toNat < 8 := UInt32.lt_iff_toNat_lt.mp hk'; unfold arena; omega)).toBitVec.getLsbD (b - 8 * k.toNat)) := by
    have hk : k.toNat < 8 := UInt32.lt_iff_toNat_lt.mp hk'
    unfold byte bufByte
    have hidx : (8 * UInt32.ofNat j + k).toUSize = (8 * j + k.toNat).toUSize := by
      apply USize.toNat_inj.mp; rw [UInt32.toNat_toUSize, toUSize_toNat_lt (by unfold arena; omega)]
      simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat', UInt32.reduceToNat]; omega
    have hsh : (8 * k.toUInt64).toNat % 64 = 8 * k.toNat := by
      simp only [UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt64.reduceToNat]; omega
    rw [uint64_shl_lsb _ _ b hb, hsh]; simp only [hidx]
    have hx (x : UInt8) (i : Nat) (hi : i < 64) : x.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
      have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := rfl
      rw [h, BitVec.getLsbD_setWidth]; by_cases h8 : i < 8
      · simp [hi, h8]
      · have hge : x.toBitVec.getLsbD i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, h8, hge]
    rw [hx _ (b - 8 * k.toNat) (by omega), Bool.and_assoc]
  simp only [ld, UInt64.toBitVec_or, BitVec.getLsbD_or,
    hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide),
    UInt32.reduceToNat]
  unfold bufEnv
  have hdiv : (64 * j + b) / 8 = 8 * j + b / 8 := by omega
  have hmod : (64 * j + b) % 8 = b % 8 := by omega
  have hlt : 8 * j + b / 8 < arena := by unfold arena; omega
  simp only [hdiv, hmod, hlt, dite_true]
  have hhit (k : Nat) : (decide (8 * k ≤ b) && decide (b - 8 * k < 8)) = decide (k = b / 8) := by
    by_cases heq : k = b / 8
    · subst heq; simp [show 8 * (b / 8) ≤ b by omega, show b - 8 * (b / 8) < 8 by omega]
    · by_cases hle : 8 * k ≤ b
      · simp [heq, hle, show ¬(b - 8 * k < 8) by omega]
      · simp [heq, hle]
  simp only [hhit 0, hhit 1, hhit 2, hhit 3, hhit 4, hhit 5, hhit 6, hhit 7]
  have hq : b / 8 = 0 ∨ b / 8 = 1 ∨ b / 8 = 2 ∨ b / 8 = 3 ∨ b / 8 = 4 ∨ b / 8 = 5 ∨ b / 8 = 6 ∨ b / 8 = 7 := by omega
  rcases hq with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp [h0, show b % 8 = b - 8 * 0 by omega]
  · simp [h1, show b % 8 = b - 8 * 1 by omega]
  · simp [h2, show b % 8 = b - 8 * 2 by omega]
  · simp [h3, show b % 8 = b - 8 * 3 by omega]
  · simp [h4, show b % 8 = b - 8 * 4 by omega]
  · simp [h5, show b % 8 = b - 8 * 5 by omega]
  · simp [h6, show b % 8 = b - 8 * 6 by omega]
  · simp [h7, show b % 8 = b - 8 * 7 by omega]

theorem rotF_getLsbD (x : UInt64) (r : Nat) (hr : r < 64) (b : Nat) (hb : b < 64) :
    (rotF x (UInt64.ofNat r)).toBitVec.getLsbD b = x.toBitVec.getLsbD ((b + 64 - r) % 64) := by
  have hr_toNat : (UInt64.ofNat r).toNat = r := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold rotF
  by_cases h0 : r = 0
  · subst h0; simp [show (b + 64) % 64 = b by omega]
  · have hne : UInt64.ofNat r ≠ 0 := by intro heq; apply h0; have := congrArg UInt64.toNat heq; rw [hr_toNat] at this; exact this
    simp only [hne, ite_false, UInt64.toBitVec_or, BitVec.getLsbD_or, uint64_shl_lsb _ _ b hb, uint64_shr_lsb]
    have h64 : (64 - UInt64.ofNat r).toNat = 64 - r := by
      have hle : UInt64.ofNat r ≤ 64 := UInt64.le_iff_toNat_le.mpr (by rw [hr_toNat]; change r ≤ 64; omega)
      rw [UInt64.toNat_sub_of_le _ _ hle, hr_toNat]; rfl
    rw [hr_toNat, h64, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega : 64 - r < 64)]
    by_cases hlt : b < r
    · have hge : x.toBitVec.getLsbD (64 - r + b) = x.toBitVec.getLsbD ((b + 64 - r) % 64) := by congr 1; omega
      simp [show ¬(r ≤ b) by omega, hge]
    · have hge : x.toBitVec.getLsbD (64 - r + b) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have heq : (b + 64 - r) % 64 = b - r := by omega
      simp [show r ≤ b by omega, hge, heq]

theorem colBitAnf_eval (s : Buf) (x : Nat) (hx : x < 5) (b : Nat) (hb : b < 64) :
    (colBitAnf x b).eval (bufEnv s) = (col s (UInt32.ofNat x) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega)).toBitVec.getLsbD b := by
  simp only [colBitAnf, laneBitAnf, Anf.eval_xor, Anf.eval_var, col, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  rw [bufEnv_lane s x (by omega) b hb, bufEnv_lane s (x + 5) (by omega) b hb,
      bufEnv_lane s (x + 10) (by omega) b hb, bufEnv_lane s (x + 15) (by omega) b hb,
      bufEnv_lane s (x + 20) (by omega) b hb]
  have add_eq (c : Nat) : UInt32.ofNat (x + c) = UInt32.ofNat x + UInt32.ofNat c := UInt32.ofNat_add x c
  simp only [add_eq]; rfl

theorem thetaBitAnf_eval (s : Buf) (i : Nat) (hi : i < 25) (b : Nat) (hb : b < 64) :
    (thetaBitAnf i b).eval (bufEnv s) = (theta s (UInt32.ofNat i) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega)).toBitVec.getLsbD b := by
  simp only [thetaBitAnf, laneBitAnf, Anf.eval_xor, Anf.eval_var, theta, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  rw [bufEnv_lane s i (by omega) b hb,
      colBitAnf_eval s ((i + 4) % 5) (by omega) b hb,
      colBitAnf_eval s ((i + 1) % 5) (by omega) ((b + 63) % 64) (by omega),
      show (1 : UInt64) = UInt64.ofNat 1 from rfl, rotF_getLsbD _ 1 (by decide) b hb]
  have e4 : UInt32.ofNat ((i + 4) % 5) = (UInt32.ofNat i + 4) % 5 := by
    apply UInt32.toNat_inj.mp; simp [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_mod]; omega
  have e1 : UInt32.ofNat ((i + 1) % 5) = (UInt32.ofNat i + 1) % 5 := by
    apply UInt32.toNat_inj.mp; simp [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_mod]; omega
  simp only [e4, e1]; rfl

theorem rhoF_lt64 (i : Nat) (hi : i < 25) : (rhoF (UInt32.ofNat i)).toNat < 64 := by
  have h : ∀ k : Fin 25, (rhoF (UInt32.ofNat k.val)).toNat < 64 := by decide
  exact h ⟨i, hi⟩

theorem trpSpecByte_eval (s : Buf) (i k : Nat) (hi : i < 25) (hk : k < 8) :
    (trpSpecByte i k).eval (bufEnv s) =
      ((rotF (theta s (UInt32.ofNat i) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega))
             (rhoF (UInt32.ofNat i))) >>> UInt64.ofNat (8 * k)).toUInt8 := by
  unfold trpSpecByte; rw [SymByte.eval_ofBits]
  have hbit (m : Nat) (hm : m < 8) :
      (trpSpecBit i (8 * k + m)).eval (bufEnv s) =
        (((rotF (theta s (UInt32.ofNat i) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega))
                (rhoF (UInt32.ofNat i))) >>> UInt64.ofNat (8 * k)).toUInt8).toBitVec.getLsbD m := by
    have hr := rhoF_lt64 i hi
    simp only [trpSpecBit]
    rw [thetaBitAnf_eval s i hi _ (by omega), uint64_shr_byte_lsb _ k m hk hm]
    have hrot := rotF_getLsbD (theta s (UInt32.ofNat i) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega))
      (rhoF (UInt32.ofNat i)).toNat hr (8 * k + m) (by omega)
    rw [UInt64.ofNat_toNat] at hrot; exact hrot.symm
  exact pack8_eq_of_bits _ _ _ _ _ _ _ _ _
    (hbit 0 (by decide)) (hbit 1 (by decide)) (hbit 2 (by decide)) (hbit 3 (by decide))
    (hbit 4 (by decide)) (hbit 5 (by decide)) (hbit 6 (by decide)) (hbit 7 (by decide))

private theorem anf_not_var_and_var (u v : Nat) (hne : u ≠ v) :
    (Anf.var u).not.and? (Anf.var v) = some ⟨false, [v], [mkPair u v]⟩ := by
  have hbeq : (u == v) = false := by
    cases hq : (u == v) with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hq))
  unfold Anf.and? Anf.isConst Anf.not Anf.var
  simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.and_true, Bool.false_eq_true, ite_false,
    ite_true, xorNatList, mulLin, mulLinOne, List.foldl_cons, List.foldl_nil, hbeq, togglePair]
  rfl

private theorem uint64_not_lsb (x : UInt64) (b : Nat) (hb : b < 64) :
    (~~~x).toBitVec.getLsbD b = !(x.toBitVec.getLsbD b) := by
  have hall : (BitVec.allOnes 64).getLsbD b = true := by
    have : ∀ k : Fin 64, (BitVec.allOnes 64).getLsbD k.val = true := by decide
    exact this ⟨b, hb⟩
  have hdef : (~~~x).toBitVec = BitVec.allOnes 64 ^^^ x.toBitVec := rfl
  rw [hdef, BitVec.getLsbD_xor, hall]; cases x.toBitVec.getLsbD b <;> rfl

theorem chiSpecByte_eval (s : Buf) (i k : Nat) (hi : i < 25) (hk : k < 8) :
    (chiSpecByte i k).eval (bufEnv s) =
      ((ld s (25 + UInt32.ofNat i) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat', UInt32.toNat_add]; omega) ^^^
        (~~~ ld s (25 + 5 * (UInt32.ofNat i / 5) + (UInt32.ofNat i + 1) % 5) (nb1_lt _ (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega)) &&&
          ld s (25 + 5 * (UInt32.ofNat i / 5) + (UInt32.ofNat i + 2) % 5) (nb2_lt _ (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega)))) >>> UInt64.ofNat (8 * k)).toUInt8 := by
  unfold chiSpecByte; rw [SymByte.eval_ofBits]
  have hbit (m : Nat) (hm : m < 8) :
      (chiSpecBit i (8 * k + m)).eval (bufEnv s) =
        (((ld s (25 + UInt32.ofNat i) (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat', UInt32.toNat_add]; omega) ^^^
          (~~~ ld s (25 + 5 * (UInt32.ofNat i / 5) + (UInt32.ofNat i + 1) % 5) (nb1_lt _ (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega)) &&&
            ld s (25 + 5 * (UInt32.ofNat i / 5) + (UInt32.ofNat i + 2) % 5) (nb2_lt _ (by rw [UInt32.lt_iff_toNat_lt]; simp [UInt32.toNat_ofNat']; omega)))) >>> UInt64.ofNat (8 * k)).toUInt8).toBitVec.getLsbD m := by
    rw [uint64_shr_byte_lsb _ k m hk hm]
    unfold chiSpecBit laneBitAnf; dsimp only
    have hne : 64 * (25 + 5 * (i / 5) + (i + 1) % 5) + (8 * k + m) ≠ 64 * (25 + 5 * (i / 5) + (i + 2) % 5) + (8 * k + m) := by omega
    have hnot_and := anf_not_var_and_var _ _ hne
    rw [hnot_and]; dsimp only
    rw [Anf.eval_xor, Anf.eval_and? (bufEnv s) hnot_and, Anf.eval_not]
    simp only [Anf.eval_var, UInt64.toBitVec_xor, UInt64.toBitVec_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_and, uint64_not_lsb _ (8 * k + m) (by omega)]
    rw [bufEnv_lane s (25 + i) (by omega) (8 * k + m) (by omega),
        bufEnv_lane s (25 + 5 * (i / 5) + (i + 1) % 5) (by omega) (8 * k + m) (by omega),
        bufEnv_lane s (25 + 5 * (i / 5) + (i + 2) % 5) (by omega) (8 * k + m) (by omega)]
    have ea : UInt32.ofNat (25 + i) = 25 + UInt32.ofNat i := UInt32.ofNat_add 25 i
    have eb1 : UInt32.ofNat (25 + 5 * (i / 5) + (i + 1) % 5) = 25 + 5 * (UInt32.ofNat i / 5) + (UInt32.ofNat i + 1) % 5 := by
      apply UInt32.toNat_inj.mp; simp [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, UInt32.toNat_mod]; omega
    have eb2 : UInt32.ofNat (25 + 5 * (i / 5) + (i + 2) % 5) = 25 + 5 * (UInt32.ofNat i / 5) + (UInt32.ofNat i + 2) % 5 := by
      apply UInt32.toNat_inj.mp; simp [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, UInt32.toNat_mod]; omega
    simp only [ea, eb1, eb2]
  exact pack8_eq_of_bits _ _ _ _ _ _ _ _ _
    (hbit 0 (by decide)) (hbit 1 (by decide)) (hbit 2 (by decide)) (hbit 3 (by decide))
    (hbit 4 (by decide)) (hbit 5 (by decide)) (hbit 6 (by decide)) (hbit 7 (by decide))

theorem iotaSpecByte_eval (s : Buf) (r k : Nat) (hk : k < 8) :
    (iotaSpecByte r k).eval (bufEnv s) =
      ((ld s 0 (by decide) ^^^ rcF (UInt32.ofNat r)) >>> UInt64.ofNat (8 * k)).toUInt8 := by
  unfold iotaSpecByte; rw [SymByte.eval_xor]
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro m hm
  rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
  have hvar : ((SymByte.var (8 * k)).eval (bufEnv s)).toBitVec.getLsbD m =
      (ld s 0 (by decide)).toBitVec.getLsbD (8 * k + m) := by
    rw [← SymByte.eval_bit (bufEnv s) (SymByte.var (8 * k)) m hm]
    have hb : (SymByte.var (8 * k)).bit m = Anf.var (8 * k + m) := by
      unfold SymByte.var SymByte.bit
      match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [hb, Anf.eval_var]
    have hl := bufEnv_lane s 0 (by decide) (8 * k + m) (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at hl; exact hl
  rw [hvar, SymByte.eval, uint64_shr_byte_lsb _ k m hk hm, uint64_shr_byte_lsb _ k m hk hm,
      UInt64.toBitVec_xor, BitVec.getLsbD_xor]

end LeanKey.CheckedPermute
