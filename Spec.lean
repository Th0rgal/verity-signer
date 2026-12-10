/-
  Spec.lean: the observable contract of the LeanKey signer at the pinned revision.

  Four clauses: the signature layout, the typed address, the signer pair, and the mapping of an
  application intent to the 36 bytes that are signed. Each clause is a plain predicate over
  functions. `Tests.Mutants` holds a mutant of each clause that does not satisfy it.
-/

import Spec.Correct

namespace LeanKey.Spec

open LeanKey

/-! ### 1. The signature layout, derived from its parts -/

/-- The offset of the FORS part of a signature: after the randomizer. -/
def offFors : Nat := N

/-- The offset of a hypertree layer: the randomizer, FORS and the layers below it. -/
def offLayer (layer : Nat) : Nat :=
  N + K * (A + 1) * N + ((LAYERS.take layer).map fun h => 4 + V * N + h * N).sum

/-- 5,646 bytes: the randomizer, 16 FORS openings of 11 nodes, then three layers of a four-byte
    counter, 36 WOTS+C nodes and a path of 5, 5 and 18 nodes. -/
theorem sig_layout :
    SIG = N + K * (A + 1) * N + (4 + V * N + 5 * N) + (4 + V * N + 5 * N) + (4 + V * N + 18 * N) := by
  decide

theorem sig_offsets :
    offFors = 18 ∧ offLayer 0 = 3186 ∧ offLayer 1 = 3928 ∧ offLayer 2 = 4670 := by decide

/-! ### 2. Profiles: the pruning exponent, the lifetime and the kept tree -/

/-- The nodes of the top tree a key keeps: `2 ^ (b + 1) - 1`, leaves and inner nodes. -/
def keptNodes (p : Profile) : Nat := 2 ^ (p.b + 1) - 1

theorem profile_standard :
    Profile.standard.b = 10 ∧ Profile.standard.limit = 340000 ∧
      keptNodes .standard * N = 36846 := by decide

theorem profile_automated :
    Profile.automated.b = 18 ∧ Profile.automated.limit = 32610000 ∧
      keptNodes .automated * N = 9437166 := by decide

/-! ### 3. Typed addresses and scoped collision freedom -/

/-- A typed address is 22 bytes laid out as FIPS 205 `ADRSc`: the layer on byte 0, the tree on
    bytes 1 to 8, the type on byte 9, then the key pair and two words on four bytes each, every
    field big-endian. Two calls with different fields therefore never hash the same input. -/
def AddressSpec (address : Nat → Nat → Nat → Nat → Nat → Nat → Bytes) : Prop :=
  ∀ l t y k a b, l < 256 → t < 256 ^ 8 → y < 256 → k < 256 ^ 4 → a < 256 ^ 4 → b < 256 ^ 4 →
    let x := address l t y k a b
    x.length = 22 ∧ toNat (x.take 1) = l ∧ toNat ((x.drop 1).take 8) = t ∧
    toNat ((x.drop 9).take 1) = y ∧ toNat ((x.drop 10).take 4) = k ∧
    toNat ((x.drop 14).take 4) = a ∧ toNat (x.drop 18) = b

private theorem field (w x : Nat) (rest : Bytes) (h : x < 256 ^ w) :
    toNat ((be w x ++ rest).take w) = x := by
  rw [take_left_be, toNat_be, Nat.mod_eq_of_lt h]

theorem address_spec : AddressSpec (fun l t y k a b => adrs l t y k a b) := by
  intro l t y k a b hl ht hy hk ha hb
  refine ⟨adrs_length _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [adrs, List.append_assoc] <;>
    first
    | exact field 1 l _ (by simpa using hl)
    | exact field 8 t _ ht
    | exact field 1 y _ (by simpa using hy)
    | exact field 4 k _ hk
    | exact field 4 a _ ha
    | exact (show toNat (be 4 b) = b by rw [toNat_be]; exact Nat.mod_eq_of_lt hb)

/-- Distinct fields in range give distinct addresses. -/
theorem address_injective : ∀ {l₁ t₁ y₁ k₁ a₁ b₁ l₂ t₂ y₂ k₂ a₂ b₂ : Nat},
    l₁ < 256 → l₂ < 256 → t₁ < 256 ^ 8 → t₂ < 256 ^ 8 → y₁ < 256 → y₂ < 256 →
    k₁ < 256 ^ 4 → k₂ < 256 ^ 4 → a₁ < 256 ^ 4 → a₂ < 256 ^ 4 → b₁ < 256 ^ 4 → b₂ < 256 ^ 4 →
    adrs l₁ t₁ y₁ k₁ a₁ b₁ = adrs l₂ t₂ y₂ k₂ a₂ b₂ →
    l₁ = l₂ ∧ t₁ = t₂ ∧ y₁ = y₂ ∧ k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ :=
  adrs_injective

/-- Collision freedom of Keccak-256 on a finite set of inputs. This is an assumption about the
    hash on the footprint of a run, never a theorem of this development. -/
def CollisionFreeOn (inputs : List Bytes) : Prop :=
  ∀ x ∈ inputs, ∀ y ∈ inputs, x ≠ y → keccak256 x ≠ keccak256 y

/-! ### 4. The signer pair -/

theorem sign_message_length {sk : SecretKey} {m sig : Bytes} (h : sign sk m = some sig) :
    m.length = MSG_LEN := by
  by_cases hm : m.length = MSG_LEN
  · exact hm
  · simp [sign, hm] at h

theorem verify_true_lengths {pk m sig : Bytes} (h : verify pk m sig = true) :
    pk.length = 2 * N ∧ m.length = MSG_LEN ∧ sig.length = SIG := by
  unfold verify at h
  by_cases h1 : pk.length = 2 * N
  · by_cases h2 : m.length = MSG_LEN
    · by_cases h3 : sig.length = SIG
      · exact ⟨h1, h2, h3⟩
      · simp [h1, h2, h3] at h
    · simp [h1, h2] at h
  · simp [h1] at h

/-- What the signer pair must satisfy on its observable outputs: a public key of `2 N` bytes
    with a well-formed key behind it, signatures of `SIG` bytes for messages of `MSG_LEN` bytes, a
    verifier that accepts nothing else, every signature of a key of `keygen` accepted under its
    public key, and (the pin) the three functions equal the port of upstream `formal/Scheme/Spec.lean`
    on every input, so the signer cannot pick another scheme that happens to meet the clauses
    above. -/
def SignerSpec (keygen : Bytes → Nat → Bytes × SecretKey)
    (sign : SecretKey → Bytes → Option Bytes)
    (verify : Bytes → Bytes → Bytes → Bool) : Prop :=
  (∀ S b, (keygen S b).1.length = 2 * N ∧ ((keygen S b).2).b = b ∧ KeyWellFormed (keygen S b).2 ∧
    ((keygen S b).2).prf.length = 32) ∧
  (∀ sk m sig, KeyWellFormed sk → sk.b ≤ 18 → sign sk m = some sig →
    sig.length = SIG ∧ m.length = MSG_LEN) ∧
  (∀ pk m sig, verify pk m sig = true → pk.length = 2 * N ∧ m.length = MSG_LEN ∧ sig.length = SIG) ∧
  (∀ S b m sig, b ≤ 18 → sign (keygen S b).2 m = some sig → verify (keygen S b).1 m sig = true) ∧
  (∀ S b, keygen S b = LeanKey.keygen S b) ∧ (∀ sk m, sign sk m = LeanKey.sign sk m) ∧
  (∀ pk m sig, verify pk m sig = LeanKey.verify pk m sig)

theorem signer_spec : SignerSpec keygen sign verify :=
  ⟨fun S b => ⟨publicKey_length S b, rfl, keygen_wellFormed S b, keygen_prf_length S b⟩,
   fun _ _ _ hw hb h => ⟨sign_length hw hb h, sign_message_length h⟩,
   fun _ _ _ h => verify_true_lengths h,
   fun S b m sig hb h => Correct.verify_sign S b hb m sig h,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- WOTS+C digit validity: a one-time public key is recovered from a signature only when the 36
    digits of the signed bytes under the signature's counter sum to `T` (`digits_lt`: they are
    base-16 digits by construction). -/
def WotsDigitSpec (pkFromSig : Bytes → Nat → Nat → Nat → Bytes → Bytes → Option Bytes) : Prop :=
  ∀ P layer tree leaf M sig pk, pkFromSig P layer tree leaf M sig = some pk →
    (digits P layer tree leaf M (sig.take 4)).sum = T

theorem digits_lt (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) :
    ∀ d ∈ digits P layer tree leaf M counter, d < W := by
  intro d hd
  simp only [digits, List.mem_map] at hd
  obtain ⟨_, _, rfl⟩ := hd
  exact Nat.mod_lt _ (by decide)

theorem wots_digit_spec : WotsDigitSpec wotsPkFromSig := by
  intro P layer tree leaf M sig pk h
  by_cases hs : (digits P layer tree leaf M (sig.take 4)).sum = T
  · exact hs
  · unfold wotsPkFromSig at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    exact absurd h (by simp)

/-! ### 5. From an application intent to the 36 signed bytes -/

/-- What the host asks the wallet to sign. -/
structure Intent where
  chainId : Nat
  to : Bytes
  value : Nat
  nonce : Nat
  data : Bytes
  deriving DecidableEq, Repr

/-- An intent is admitted when every field fits its wire width. -/
def Admitted (tx : Intent) : Prop :=
  tx.chainId < 2 ^ 32 ∧ tx.to.length = 20 ∧ tx.value < 2 ^ 256 ∧ tx.nonce < 2 ^ 64

/-- The canonical encoding of an intent: every field at its fixed width, in order. -/
def intentBytes (tx : Intent) : Bytes :=
  tx.to ++ be 32 tx.value ++ be 8 tx.nonce ++ tx.data

/-- The 36 bytes the wallet signs: the chain id, then the Keccak-256 digest of the intent. -/
def appMessage (tx : Intent) : Bytes := be 4 tx.chainId ++ keccak256 (intentBytes tx)

theorem appMessage_length (tx : Intent) : (appMessage tx).length = MSG_LEN := by
  simp [appMessage, be_length, keccak256_length, MSG_LEN]

theorem appMessage_chainId (tx : Intent) :
    toNat ((appMessage tx).take 4) = tx.chainId % 2 ^ 32 := by
  rw [appMessage, take_left_be, toNat_be]

/-- Two admitted intents on different chains sign different bytes, with no assumption on the
    hash: the first four bytes carry the chain id. -/
theorem appMessage_ne_of_chainId {c₁ c₂ : Nat} (h₁ : c₁ < 2 ^ 32) (h₂ : c₂ < 2 ^ 32)
    (hne : c₁ ≠ c₂) (i₁ i₂ : Bytes) :
    be 4 c₁ ++ keccak256 i₁ ≠ be 4 c₂ ++ keccak256 i₂ := by
  intro h
  have h' := congrArg (fun xs => toNat (xs.take 4)) h
  simp only [take_left_be, toNat_be, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h'
  exact hne h'

private theorem pow256_32 : 256 ^ 32 = 2 ^ 256 := by decide

private theorem pow256_8 : 256 ^ 8 = 2 ^ 64 := by decide

/-- The encoding of an intent fixes its four hashed fields. -/
theorem intentBytes_injective {tx₁ tx₂ : Intent} (h₁ : Admitted tx₁) (h₂ : Admitted tx₂)
    (h : intentBytes tx₁ = intentBytes tx₂) :
    tx₁.to = tx₂.to ∧ tx₁.value = tx₂.value ∧ tx₁.nonce = tx₂.nonce ∧ tx₁.data = tx₂.data := by
  have hto : tx₁.to = tx₂.to := by
    have h' := congrArg (fun xs => xs.take 20) h
    simpa [intentBytes, List.take_left, h₁.2.1, h₂.2.1] using h'
  have hrest : be 32 tx₁.value ++ be 8 tx₁.nonce ++ tx₁.data =
      be 32 tx₂.value ++ be 8 tx₂.nonce ++ tx₂.data := by
    have h' := congrArg (fun xs => xs.drop 20) h
    simpa [intentBytes, List.drop_left, h₁.2.1, h₂.2.1] using h'
  obtain ⟨hvn, hd⟩ := List.append_inj hrest (by simp [be_length])
  obtain ⟨hv, hn⟩ := List.append_inj hvn (by simp [be_length])
  have hvalue : tx₁.value = tx₂.value :=
    be_injective (by rw [← pow256_32]; exact h₁.2.2.1) (by rw [← pow256_32]; exact h₂.2.2.1) hv
  have hnonce : tx₁.nonce = tx₂.nonce :=
    be_injective (by rw [← pow256_8]; exact h₁.2.2.2) (by rw [← pow256_8]; exact h₂.2.2.2) hn
  exact ⟨hto, hvalue, hnonce, hd⟩

/-- A mapping of intents to signed bytes must fix the length, let the host read the chain id back
    from the first four bytes (so two chains never sign the same bytes, `appMessage_ne_of_chainId`),
    and be injective
    on a footprint of intents whose encodings are collision free. -/
def MappingSpec (message : Intent → Bytes) : Prop :=
  (∀ tx, Admitted tx → (message tx).length = MSG_LEN) ∧
  (∀ tx, Admitted tx → toNat ((message tx).take 4) = tx.chainId) ∧
  (∀ txs : List Intent, (∀ tx ∈ txs, Admitted tx) → CollisionFreeOn (txs.map intentBytes) →
    ∀ tx₁ ∈ txs, ∀ tx₂ ∈ txs, tx₁ ≠ tx₂ → message tx₁ ≠ message tx₂)

theorem mapping_spec : MappingSpec appMessage := by
  refine ⟨fun tx _ => appMessage_length tx, ?_, ?_⟩
  · intro tx h
    rw [appMessage_chainId, Nat.mod_eq_of_lt h.1]
  · intro txs hadm hcf tx₁ hx₁ tx₂ hx₂ hne heq
    by_cases hc : tx₁.chainId = tx₂.chainId
    · obtain ⟨_, hk⟩ := List.append_inj heq (by simp [be_length])
      have hb₁ : intentBytes tx₁ ∈ txs.map intentBytes := List.mem_map.mpr ⟨tx₁, hx₁, rfl⟩
      have hb₂ : intentBytes tx₂ ∈ txs.map intentBytes := List.mem_map.mpr ⟨tx₂, hx₂, rfl⟩
      have hdiff : intentBytes tx₁ ≠ intentBytes tx₂ := fun h => by
        obtain ⟨hto, hv, hn, hd⟩ := intentBytes_injective (hadm tx₁ hx₁) (hadm tx₂ hx₂) h
        exact hne (by cases tx₁; cases tx₂; simp_all)
      exact hcf _ hb₁ _ hb₂ hdiff hk
    · exact appMessage_ne_of_chainId (hadm tx₁ hx₁).1 (hadm tx₂ hx₂).1 hc _ _ heq

/-! ### 6. The lane order of the hash core -/

/-- The 64-bit lanes of the `combohash` core are split into two 32-bit words; the order depends
    on the swap option, and it is not symmetric. -/
def ComboHashLaneSpec
    (packMsgLane : Bool → UInt64 → UInt32 × UInt32)
    (unpackHoutLane : Bool → UInt32 → UInt32 → UInt64) : Prop :=
  (∀ (opt3MsgSwap : Bool) (lane : UInt64),
    let hi32 : UInt32 := (lane >>> 32).toUInt32
    let lo32 : UInt32 := lane.toUInt32
    packMsgLane opt3MsgSwap lane = if opt3MsgSwap then (hi32, lo32) else (lo32, hi32)) ∧
  (∀ (opt3HoutSwap : Bool) (wEven wOdd : UInt32),
    unpackHoutLane opt3HoutSwap wEven wOdd =
      if opt3HoutSwap then (wOdd.toUInt64 <<< 32) ||| wEven.toUInt64
      else (wEven.toUInt64 <<< 32) ||| wOdd.toUInt64)

/-- The lane mapping of the firmware. -/
def packLane (swap : Bool) (lane : UInt64) : UInt32 × UInt32 :=
  if swap then ((lane >>> 32).toUInt32, lane.toUInt32) else (lane.toUInt32, (lane >>> 32).toUInt32)

def unpackLane (swap : Bool) (wEven wOdd : UInt32) : UInt64 :=
  if swap then (wOdd.toUInt64 <<< 32) ||| wEven.toUInt64
  else (wEven.toUInt64 <<< 32) ||| wOdd.toUInt64

theorem comboHash_lane_spec : ComboHashLaneSpec packLane unpackLane :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LeanKey.Spec
