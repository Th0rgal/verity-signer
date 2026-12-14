import LeanKey.Fast.Provision
import LeanKey.Fast.VerifySeal

namespace LeanKey.Fast

def completeCheckedF (s : Buf) (scratch : PublicBuf)
    (length pressed left right readLeft readRight : UInt32) : Buf :=
  let ticket := prepareDemo s length pressed left right
  if ticket ≠ 0 ∧ Journal.acknowledge Journal.standardLimit left right readLeft readRight = ticket then
    let snapshot := capturePublic s scratch
    let candidate := signProvisionedF s
    verifySealF (prepareFixed candidate snapshot)
  else refuseDemo s

end LeanKey.Fast
