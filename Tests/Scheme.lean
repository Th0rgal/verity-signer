/-
  Tests.Scheme: the port of the scheme on the vectors of the pinned upstream test file.

  The 24 checks of `formal/Tests/Spec.lean` of ethereum/lean-sphincs at
  86b9b9b59cb34ffb167fa28fb883d322c7a8bb67, run on `LeanKey.Scheme`, and the checks of this port: the
  key and the signature the port produces for the fixture, the parts of that key, and the rejections
  on malformed inputs. Each check is a `Bool`. The cheap ones are also `#guard`s, so `lake build`
  evaluates them; `main` runs every one of them natively, because key generation and signing are far
  too slow for the interpreter.

      lake build scheme-kat && .lake/build/bin/scheme-kat [--out-dir DIR]
-/

import LeanKey.Scheme
import Tests.SchemeVectors

namespace Tests.Scheme

open LeanKey Tests.SchemeVectors

/-- The secret key without the kept part of the top tree, which the randomizer does not read. -/
def secretKey : SecretKey := ⟨seed, P, prf, root, Profile.standard.b, [], []⟩

/-- `highSignature` with the one-time signature of layer 1 replaced: only the sum check rejects it. -/
def sum341Signature : Bytes :=
  let layer1 := N + K * (A + 1) * N + (4 + V * N + 5 * N)
  highSignature.take layer1 ++ sum341Wots ++ highSignature.drop (layer1 + 4 + V * N)

/-- The root that `verify` compares with the key's: its steps, without the lengths and the comparison. -/
def reachedRoot (pk m sig : Bytes) : Option Bytes :=
  let P := pk.take N
  let (index, indices) := digest (sig.take N) P (pk.drop N) m
  let (tree, leaf) := position index 0
  let M := forsPkFromSig P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
  let s0 := sig.drop (N + K * (A + 1) * N)
  match verifyLayer P index 0 M (s0.take (4 + V * N + 5 * N)) with
  | none => none
  | some M =>
    let s1 := s0.drop (4 + V * N + 5 * N)
    match verifyLayer P index 1 M (s1.take (4 + V * N + 5 * N)) with
    | none => none
    | some M => verifyLayer P index 2 M (s1.drop (4 + V * N + 5 * N))

/-! ### The 24 checks of the pinned file -/

/-- The signature is 5,646 bytes. -/
def sigLength : Bool := decide (signature.length = SIG ∧ SIG = 5646)

/-- The verifier accepts the signature of `sphincs.py`. -/
def verifyFixture : Bool := verify publicKey message signature

/-- ... and rejects it on the reversed message. -/
def rejectReversedMessage : Bool := !verify publicKey message.reverse signature

/-- ... and with its last bit flipped. -/
def rejectLastBitFlip : Bool :=
  !verify publicKey message (signature.dropLast ++ [signature.getLastD 0 ^^^ 1])

/-- The signatures at the last leaf of the top tree have the same length, and differ. -/
def highAndSum341Lengths : Bool :=
  decide (highSignature.length = SIG ∧ sum341Signature.length = SIG ∧
    sum341Signature ≠ highSignature)

/-- The index of `highSignature` has every bit of the top leaf set. -/
def highDigestIndex : Bool :=
  decide ((digest (highSignature.take N) (highPublicKey.take N) (highPublicKey.drop N) message).1 =
    0xffffe21)

/-- The verifier accepts the signature at the last leaf of the top tree. -/
def verifyHigh : Bool := verify highPublicKey message highSignature

/-- ... and rejects it with digit sum 341, one byte short, one byte long. -/
def rejectSum341 : Bool := !verify highPublicKey message sum341Signature

def rejectOneByteShort : Bool := !verify highPublicKey message highSignature.dropLast

def rejectOneByteLong : Bool := !verify highPublicKey message (highSignature ++ [0])

/-- The signature made for the key whose root has its last bit flipped has the same length. -/
def rootBitLengths : Bool :=
  decide (rootBitSignature.length = SIG ∧
    rootBitPublicKey = highPublicKey.dropLast ++ [highPublicKey.getLastD 0 ^^^ 1])

/-- The verifier rejects it, and only the comparison of the roots does: the root reached is one bit
away. -/
def rejectRootBit : Bool := !verify rootBitPublicKey message rootBitSignature

def reachedRootIsOneBitAway : Bool :=
  decide (reachedRoot rootBitPublicKey message rootBitSignature = some (highPublicKey.drop N))

/-- The public key is `P` and the root of the top tree. -/
def publicKeyIsPAndRoot : Bool := decide (publicKey = P ++ root)

/-- The key derivation: the first SHAKE256 call of `keygen`. -/
def keyDerivation : Bool :=
  decide (shake256 (TAG ++ List.replicate 6 0 ++ be 1 Profile.standard.b ++ adrs 0 0 KEYS ++ seed)
    (N + 32) = P ++ prf)

/-- The first chain start of the top leaf 0. -/
def firstWotsSecret : Bool := decide ((wotsSecrets P seed 2 0 0).head? = some wotsSecret0)

/-- The one-time public keys of the top leaves 0 and 1023. -/
def wotsPkLeaf0 : Bool := decide (wotsPk P seed 2 0 0 = wotsPk0)

def wotsPkLeaf1023 : Bool := decide (wotsPk P seed 2 0 1023 = wotsPk1023)

/-- The surrogates, which end the signature, and the root they give above the kept part. -/
def surrogatesDerivation : Bool := decide (secrets P seed 8 (adrs 2 0 SURROGATE) = surrogates)

def signatureEndsWithSurrogates : Bool :=
  decide (signature.drop (SIG - 8 * N) = surrogates.flatten)

def rootFromKeptRoot : Bool :=
  decide (surrogates.zipIdx.foldl
    (fun value (surrogate, j) => treeNode P 2 0 (10 + j + 1) 0 (value ++ surrogate)) keptRoot =
    root)

/-- The randomizer of the signature: the first from `R0` on whose index lands in the kept leaves. -/
def randomizerIsR : Bool := decide (signature.take N = R ∧ toNat R = toNat R0 + 52)

def randomizerBase : Bool :=
  decide (toNat ((keccak256 (prf ++ P ++ FRAME ++ message)).take N) = toNat R0)

/-- The search of `sign`: 53 attempts. -/
def randomizerSearch : Bool :=
  decide ((randomizer secretKey message ATTEMPTS (toNat R0)).map (·.1) = some R)

/-! ### The checks of this port -/

/-- The key of the seed `s`, the standard profile: the public key and the secret key. The call is a
function the compiler must not inline, so `main` measures key generation instead of a closed
constant that the program computes before `main` starts. -/
@[noinline] def fixtureKey (s : Bytes) : Bytes × SecretKey := keygen s Profile.standard.b

/-- The signature of `m` under `sk`, or the empty byte string if signing is refused. -/
@[noinline] def fixtureSignature (sk : SecretKey) (m : Bytes) : Bytes := (sign sk m).getD []

/-- The profiles of the pinned file. -/
def profileLimits : Bool :=
  decide (Profile.b .standard = 10 ∧ Profile.b .automated = 18 ∧
    Profile.limit .standard = 340_000 ∧ Profile.limit .automated = 32_610_000)

/-- The key generation of the port gives the public key of the fixture. -/
def producedKey (key : Bytes) : Bool := decide (key = publicKey)

/-- ... and each part of the secret key of the pinned file. -/
def producedKeyParts (sk : SecretKey) : Bool :=
  decide (sk.S = seed ∧ sk.P = P ∧ sk.prf = prf ∧ sk.root = root ∧ sk.b = Profile.standard.b ∧
    sk.surrogates = surrogates ∧ (sk.kept.getD Profile.standard.b []).getD 0 [] = keptRoot)

/-- The signing of the port gives the signature of the fixture. -/
def producedSignature (sig : Bytes) : Bool := decide (sig = signature)

/-- ... which the verifier of the port accepts under the key of the port. -/
def producedVerifies (key sig : Bytes) : Bool := verify key message sig

/-- Signing a message of the wrong length is refused. -/
def rejectWrongMessageLength (sk : SecretKey) : Bool := decide (sign sk (message ++ [0]) = none)

/-- A public key of the wrong length is refused. -/
def rejectWrongKeyLength : Bool := !verify (publicKey ++ [0]) message signature

/-! ### The build-time guards: every check that the interpreter evaluates in a few seconds -/

#guard sigLength
#guard highAndSum341Lengths
#guard highDigestIndex
#guard rootBitLengths
#guard publicKeyIsPAndRoot
#guard keyDerivation
#guard firstWotsSecret
#guard wotsPkLeaf0
#guard wotsPkLeaf1023
#guard surrogatesDerivation
#guard signatureEndsWithSurrogates
#guard rootFromKeptRoot
#guard randomizerIsR
#guard randomizerBase
#guard randomizerSearch
#guard profileLimits

/-! ### The native run: every check, with the key and the signature the port produces -/

/-- Every check, given the key, the secret key and the signature the port produces for the fixture. -/
def allChecks (key : Bytes) (sk : SecretKey) (sig : Bytes) : List (String × Bool) := [
  ("sig-length", sigLength),
  ("verify-fixture", verifyFixture),
  ("reject-reversed-message", rejectReversedMessage),
  ("reject-last-bit-flip", rejectLastBitFlip),
  ("high-and-sum341-lengths", highAndSum341Lengths),
  ("high-digest-index", highDigestIndex),
  ("verify-high", verifyHigh),
  ("reject-sum341", rejectSum341),
  ("reject-one-byte-short", rejectOneByteShort),
  ("reject-one-byte-long", rejectOneByteLong),
  ("root-bit-lengths", rootBitLengths),
  ("reject-root-bit", rejectRootBit),
  ("reached-root-is-one-bit-away", reachedRootIsOneBitAway),
  ("public-key-is-p-and-root", publicKeyIsPAndRoot),
  ("key-derivation", keyDerivation),
  ("first-wots-secret", firstWotsSecret),
  ("wots-pk-leaf-0", wotsPkLeaf0),
  ("wots-pk-leaf-1023", wotsPkLeaf1023),
  ("surrogates-derivation", surrogatesDerivation),
  ("signature-ends-with-surrogates", signatureEndsWithSurrogates),
  ("root-from-kept-root", rootFromKeptRoot),
  ("randomizer-is-r", randomizerIsR),
  ("randomizer-base", randomizerBase),
  ("randomizer-search", randomizerSearch),
  ("profile-limits", profileLimits),
  ("produced-public-key", producedKey key),
  ("produced-key-parts", producedKeyParts sk),
  ("produced-signature", producedSignature sig),
  ("produced-verifies", producedVerifies key sig),
  ("reject-wrong-message-length", rejectWrongMessageLength sk),
  ("reject-wrong-key-length", rejectWrongKeyLength)]

def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList [digits.getD (b.toNat / 16) '0', digits.getD (b.toNat % 16) '0']

/-- The lowercase hexadecimal string of a byte string. -/
def toHex (x : Bytes) : String := String.join (x.map hexByte)

/-- The directory of `--out-dir DIR`, if it is given. -/
def outDir : List String → Option String
  | "--out-dir" :: dir :: _ => some dir
  | _ :: rest => outDir rest
  | [] => none

end Tests.Scheme

open LeanKey Tests.SchemeVectors Tests.Scheme

/-- Run every check; with `--out-dir DIR`, write the produced key, signature, seed and message to
`DIR` as hexadecimal, for the cross-check with `refs/lean-sphincs/evm/sphincs.py`. -/
def main (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let (key, sk) := fixtureKey seed
  let t1 ← IO.monoMsNow
  let sig := fixtureSignature sk message
  let t2 ← IO.monoMsNow
  IO.println s!"host keygen {t1 - t0} ms, host sign {t2 - t1} ms"
  let checks := allChecks key sk sig
  let mut failed := 0
  for (name, ok) in checks do
    IO.println s!"{if ok then "PASS" else "FAIL"} {name}"
    if !ok then failed := failed + 1
  if let some dir := outDir args then
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir ++ "/public-key.hex") (toHex key)
    IO.FS.writeFile (dir ++ "/signature.hex") (toHex sig)
    IO.FS.writeFile (dir ++ "/seed.hex") (toHex seed)
    IO.FS.writeFile (dir ++ "/message.hex") (toHex message)
  IO.println s!"{checks.length} checks, {failed} failed"
  return if failed = 0 then 0 else 1
