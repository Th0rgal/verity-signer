import LeanKey.Fast.Device

namespace LeanKey.Fast

/-- Provision the standard profile from the 32-byte seed at 400. Retain bytes
    [400, 500), [3900, 4044), and [28648, 65494) of the resulting arena.
    The last range packs rows of 1024, 512, ..., 1 nodes of 18 bytes each. -/
def provisionF (s : Buf) : Buf := keygenF s

/-- The caller restores the provisioned ranges and stages the 36-byte request
    at 500. The signer reports status at 646 and writes the signature at 23000. -/
def signProvisionedF (s : Buf) : Buf :=
  signF (store s 646 0)

/-- Provisioning integrity ABI: Keccak-256 of the three retained ranges, in
    ascending address order, without gaps or padding between fields. The digest
    occupies [65494, 65526). Scratch is [0, 400) for Keccak and [28404, 28648)
    for the prefix, which is wiped after hashing. Run before signing. On restore,
    the caller compares all 32 bytes with a separately trusted provisioning digest. -/
def provisionDigestF (s : Buf) : Buf :=
  let staged := copy (copy s 400 28404 100) 3900 28504 144
  wipeLoop (digestAt staged 28404 37090 65494) 28404 28648

/-- Same request and journal-word ABI as completeDemo. Supply a verified image
    with the message at [500, 536), the original slot pair, and its readback.
    Refusal wipes the arena and sets byte 646 to one. Success preserves only
    the signature at [23000, 28646) and clears the rest, including the key. -/
def completeProvisionedDemo (s : Buf) (length pressed left right readLeft readRight : UInt32) : Buf :=
  let ticket := prepareDemo s length pressed left right
  if ticket ≠ 0 ∧ Journal.acknowledge Journal.standardLimit left right readLeft readRight = ticket then
    let signed := signProvisionedF s
    if load signed 646 ≠ 0 then refuseDemo signed else sealReply signed
  else refuseDemo s

end LeanKey.Fast
