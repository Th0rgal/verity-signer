import LeanKey.Fast.Provision
import Tests.SchemeVectors

open LeanKey.Fast Tests.SchemeVectors

/-- Public fixture only. Use the linker counter in scripts/provision_cost.sh. -/
def main : IO Unit := do
  let mut s : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  for (b, i) in seed.zipIdx do s := store s (400 + i.toUInt32) b
  let start ← IO.monoNanosNow
  let result := provisionF s
  let finish ← IO.monoNanosNow
  let pk := (List.range 36).map fun i => load result (if i < 18 then 432 + i.toUInt32 else 464 + i.toUInt32)
  unless pk == publicKey && load result 646 == 0 do throw (IO.userError "provisioning mismatch")
  IO.println s!"PASS standard public key; host provisionF ns: {finish - start}"
