import Tests.SchemeVectors
import Spec.Fast.Sign

open LeanKey.Fast

open Tests.SchemeVectors

/-- Replay the public hardware receipts with the List port, not the board verifier. -/
def main : IO Unit := do
  let mut s : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  for (b, i) in seed.zipIdx do s := store s (400 + i.toUInt32) b
  for (b, i) in message.zipIdx do s := store s (500 + i.toUInt32) b
  unless Spec.Fast.standardSign s == some signature do
    throw (IO.userError "compiled arena signer differs from standard fixture")
  IO.println "PASS standardSign: exact standard fixture"
  for name in ["live-sw2.sig", "live-sw2-fast.sig"] do
    let sig := (← IO.FS.readBinFile ("receipts/silicon/" ++ name)).toList
    unless sig == signature do throw (IO.userError s!"{name}: not the standard fixture")
    unless LeanKey.verify publicKey message sig do throw (IO.userError s!"{name}: rejected")
    if LeanKey.verify publicKey (List.replicate 36 0) sig then
      throw (IO.userError s!"{name}: accepted wrong message")
    IO.println s!"PASS {name}: exact fixture, Lean verify, wrong message rejected"
