import LeanKey.Fast.VerifyFull
import LeanKey.Fast.Verify

namespace LeanKey.Fast

def verifyArenaF (s : Buf) : Buf :=
  let hashed := verifyDigestF s
  let index := indexF hashed
  let mid := verifyForsF hashed (index >>> 5) (index &&& 31)
  let first := verifyLayerF mid 0 (index >>> 5) (index &&& 31) 26186 5
  let second := verifyLayerF first 1 ((index >>> 5) >>> 5) ((index >>> 5) &&& 31) 26928 5
  verifyLayerF second 2 0 (index >>> 10) 27670 18

def verifySealF (s : Buf) : Buf :=
  if load s 646 ≠ 0 then refuseDemo s else
    let last := verifyArenaF s
    if (if load last 646 = 0 then matchRoot last 0 else false) then sealReply last else refuseDemo last

end LeanKey.Fast
