import Tests.MutantsReply
import Spec.Fast.FixedRelease
import LeanKey.Fast.VerifySeal
import Tests.SchemeVectors

namespace Tests.Reply

open LeanKey.Fast Spec.Fast Tests.SchemeVectors Tests.MutantsReply

def stage (s : Buf) (offset : Nat) (bytes : LeanKey.Bytes) : Buf :=
  bytes.zipIdx.foldl (fun buffer pair => store buffer (offset + pair.2).toUInt32 pair.1) s

def request : Buf :=
  let scratch : Buf := ⟨⟨Array.replicate arena 0xa5⟩, by simp [ByteArray.size]⟩
  stage (stage (stage scratch 432 (publicKey.take 18)) 482 (publicKey.drop 18)) 500 message

def candidate : Buf := stage (store request 646 0) 23000 signature

def unchecked (s : Buf) : Buf :=
  if Journal.enters request 36 1 (0, 0) (1, 0) && skipVerify publicKey message (bytesAt s 23000 5646) s then sealReply s
  else refuseDemo s

def unsealed (s : Buf) : Buf :=
  if Journal.enters request 36 1 (0, 0) (1, 0) && checkReply publicKey message (bytesAt s 23000 5646) s
  then skipCleanup s else refuseDemo s

def cleanSuccess (s : Buf) : Bool :=
  replySize s == 5646 && signedBytes s == some signature &&
    (List.range arena).all fun pos => (23000 ≤ pos && pos < 28646) || at_ s pos == 0

def cleanRefusal (s : Buf) : Bool :=
  replySize s == 0 && (List.range arena).all fun pos => at_ s pos == (if pos = 646 then 1 else 0)

def run : IO Unit := do
  let release := fun buffer => Journal.releaseCandidate request buffer 36 1 (0, 0) (1, 0)
  unless signature.length == 5646 && cleanSuccess (release candidate) do
    throw (IO.userError "valid fixture did not release exactly the signature and clear all other bytes")
  let snapshot := publicSnapshot request
  let scratch : PublicBuf := ⟨⟨Array.replicate 72 0xa5⟩, by simp [ByteArray.size]⟩
  let captured := capturePublic request scratch
  let prepared := prepareFixed candidate captured
  unless checkDigestReply signature prepared do
    throw (IO.userError "arena digest rejected the pinned signature")
  let alteredR := store prepared 23000 (load prepared 23000 ^^^ 1)
  if checkDigestReply (bytesAt alteredR 23000 5646) alteredR then
    throw (IO.userError "arena digest accepted a changed serialized randomizer")
  let alteredPath := store prepared 26185 (load prepared 26185 ^^^ 1)
  unless cleanSuccess (verifySealF prepared) && cleanRefusal (verifySealF alteredPath) &&
      cleanRefusal (verifySealF (store prepared 646 255)) do
    throw (IO.userError "post-verification seal or refusal left incorrect arena bytes")
  if checkDigestReply (bytesAt alteredPath 23000 5646) alteredPath then
    throw (IO.userError "arena FORS accepted a changed final authentication node")
  for offset in [26186, 26838, 26928, 27580, 27670, 28322, 28645] do
    if verifyFullF (store prepared offset (load prepared offset ^^^ 1)) then
      throw (IO.userError s!"bounded verifier accepted changed layer byte {offset}")
  if verifyFullF (store prepared 646 255) then
    throw (IO.userError "bounded verifier ignored prior failure")
  let fixed := fun buffer => Journal.releaseFixed request buffer scratch 36 1 (0, 0) (1, 0)
  unless captured.data == snapshot && cleanSuccess (fixed candidate) do
    throw (IO.userError "fixed capture or admitted verification failed")
  unless snapshot.data.toList == publicKey ++ message do
    throw (IO.userError "public snapshot layout changed")
  for index in [0:72] do
    let offset := (publicOffset index).toUInt32
    let altered := store candidate offset (load candidate offset ^^^ 1)
    unless cleanRefusal (fixed altered) do
      throw (IO.userError s!"public byte {index} substitution did not wipe")
  unless cleanRefusal (prepareBound candidate (snapshot.extract 0 71)) &&
      cleanRefusal (prepareBound candidate (snapshot.push 0)) do
    throw (IO.userError "malformed snapshot length did not wipe")
  let cleared := (List.range arena).all fun pos =>
    if verificationInput pos then at_ prepared pos == at_ candidate pos else at_ prepared pos == 0
  unless cleared && cleanSuccess (release prepared) && cleanRefusal (prepareVerify (store candidate 646 255)) do
    throw (IO.userError "verification preparation changed retained bytes or failed to wipe scratch")
  let leaky := unsealed candidate
  unless signedBytes leaky == some signature && at_ leaky 400 == 0xa5 && !cleanSuccess leaky do
    throw (IO.userError "success cleanup mutant was not distinguished")
  let changed := store candidate 28645 (load candidate 28645 ^^^ 1)
  let zeroed := wipeLoop candidate 23000 28646
  unless replySize (unchecked zeroed) == 5646 && cleanRefusal (release (prepareVerify zeroed)) do
    throw (IO.userError "all-zero signature was not distinguished from skipped verification")
  unless replySize changed == 5646 && replySize (unchecked changed) == 5646 && cleanRefusal (fixed changed) do
    throw (IO.userError "full-length verification bypass was not distinguished")
  unless cleanRefusal (fixed (store candidate 646 1)) &&
      cleanRefusal (Journal.releaseFixed request candidate scratch 36 0 (0, 0) (1, 0)) &&
      cleanRefusal (Journal.releaseFixed request candidate scratch 36 1 (0, 0) (0, 0)) do
    throw (IO.userError "bad status, missing press or unchanged journal did not wipe")
  IO.println "PASS public reply, preparation, zeroed and altered signatures, cleanup, status, press and journal"

end Tests.Reply

def main : IO Unit := Tests.Reply.run
