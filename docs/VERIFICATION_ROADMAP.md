# Verification roadmap

**Acceptance question:** for every permitted input trace, does the installed
image emit only the authorized scheme result and consume each attempt before
signing, including failures, cancellation and reset? Not established yet.

```text
Upstream Lean scheme   ...   local Lean reference
                                  | keyed_sign
Host -> framing -> policy -> fixed-buffer signer -> gated reply
                       |          |
                durable ticket    ... native validation ... RV32 image
                       |                                       |
                  storage HAL                          boot and USB HAL
                       +------------- KAX62A ------------------+
```

The diagram shows the intended flow. Dots mark open refinement steps, not
trusted equivalences. The USB host cannot supply a trusted confirmation.

## Checked connections

* [Upstream](../verification/Oracle.lean): with upstream `Scheme.Spec` imported,
  the fixed-buffer address writer, Keccak permutation, Keccak-256 and SHAKE256
  match upstream. For any deterministic oracle answering forward queries with
  Keccak-f, the optimized WOTS chain matches the upstream computation and the
  local counter search matches upstream for any attempt bound, including zero.
  This is functional agreement, not the random-permutation security theorem.
* [Signer](../Spec/Fast/Sign.lean): all initial arenas, local key generation,
  full success bytes or bounded failure. The journal release result concerns
  the fixed demo message after an acknowledged reservation, not arbitrary
  user approval. Python comparison is independent testing, not a proof.
* [Journal selector](../verification/RV32Target.lean): under the partial
  RV32 model, the linked leaf returns the Lean slot choice for every input
  pair. Replacing that slot gives the maximum of the old high water mark and
  the ticket. This is not a storage write or a durability theorem.
* [Protocol](../Spec/Protocol.lean): the abstract trace model and its
  [review](../receipts/quorum/gate-Q1-protocol.md) do not certify every
  observable behavior of a concrete device.

## Trust still to eliminate

1. Extend the oracle bridge through chunking, secret expansion, complete WOTS,
   FORS, key generation, signing and verification, including all failure paths.
2. Relate instruction decode and transitions to generated RV32 Sail, including
   compressed returns. Establish the fetch mapping from the final image and
   the caller ABI. Extend validation to branches, loops, stack, data memory,
   runtime and calls. Cover the signer and policy, not just a helper.
3. Compose transport, confirmation, cancellation and output proofs with the
   exact running code. Audit errors, partial transfers and diagnostics. Specify
   which trace observations are declassified, including failure signals.
4. Bind reservations to a key and a non-rollback durable store. Charge repeats
   and failed attempts before work. Check torn writes, reboot, exhaustion at
   340,000 and fail-closed recovery. The RAM layout fixture cannot enforce this.
5. Establish safe boot and trusted confirmation on the identified board.
   Repeat independent verification, power interruption and resource measurements
   on the exact reviewed image. Reopen the blocked Q2 review and require two
   independent families on the final implementation and clean reproduction.

Even after software refinement, cryptographic assumptions, device conformity,
physical isolation, entropy, debug access, timing, power, EM and faults require
separate treatment. Output confinement alone implies neither unforgeability
nor side-channel resistance.

See [host evidence](../receipts/host/progress.md) for reproduction and
[board evidence](../receipts/dabao-identification.md) for the staging boundary.
