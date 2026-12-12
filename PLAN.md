# LeanKey signer migration

Target Dabao KAX62A with the standard user profile of ethereum/lean-sphincs at `f074aa8c807d3bab6230e79014761469d35a54ca`. The byte-level Lean definitions govern compatibility. The Python oracle lives in `evm/sphincs.py`. [Scheme](refs/lean-sphincs/formal/Scheme/Spec.lean) · [Known answers](refs/lean-sphincs/formal/Tests/Spec.lean)

## Starting point

LeanKey commit `e705675` contains the factory audit, a signed boot image, early USB and Keccak code, the LNTP v1 manifest and Wave 0 contracts. Retain the board evidence. Its 16-byte hashes, flat tree, 64 base-4 digits, cache budgets, Solidity verifier and Q1 dossier describe the previous design. The upstream proof covers the upstream scheme in its model. Firmware refinement, persistent state and user confirmation need LeanKey evidence.

## Q1. Fix the contract and pin a vector

- Model 18-byte nodes, a 36-byte public key and a 36-byte message. Encode the 22-byte big-endian address, typed domains, message context, Keccak-256 and SHAKE256 exactly as specified.
- Derive the signature layout from its parts. The randomizer uses 18 bytes, FORS uses 16 openings of 11 nodes, and each hypertree layer carries a four-byte counter, 36 WOTS+C nodes and its path. Heights from bottom to top are 5, 5 and 18. The total is 5,646 bytes.
- Model the standard profile with pruning exponent 10 and lifetime limit 340,000. Automated uses exponent 18 and limit 32,610,000. Pruning enters key derivation and changes the public key. Profile choice is fixed at provisioning. Budget enforcement belongs to the wallet.
- The prototype signs raw 36-byte messages only. The user must confirm exactly those bytes on a trusted device interface. Transaction signing is disabled: before enabling it, require a decoded intent, a faithful rendering of its meaning and proof that its encoding is the approved message. Host-provided descriptions do not meet that requirement.
- Persist each reservation before invoking the signer, including requests that fail or repeat. Cancellation and reset invalidate any pending approval without refund. Assume atomic storage with no rollback, and test that assumption on the board.
- The standard test key is fixed; its public key is supplied separately. Release only the exact signature on an authorized call, otherwise remain silent. A FORS opening is a PRF output and a WOTS+C chain value is derived from one. The signature intentionally discloses these. Agreement on answers to this trace's admitted calls alone must imply identical observations at every event. No counters, status, self-test or debug frames. Wiping secret scratch before output is a separate firmware obligation.
- Replace legacy contracts, related mutants and the WOTS boot check. Keep reusable counter, display and lane properties where their assumptions still hold. Review the revised Q1 dossier against the pin.

## Q2. Establish host interoperability and board feasibility

Implement portable Lean verification first, then key generation and signing. Match FORS indexing, three layer positions, SHAKE secret expansion, surrogate nodes, the first admitted randomizer and the least WOTS counter whose 36 hexadecimal digits sum to 340. Both searches are bounded at 2^32 attempts. Specify exhaustion and preserve first-match semantics under parallel execution.

Reproduce the upstream standard fixture (seed 80 through 9f, message a0 through c3) byte for byte, including the public key and signature. Exercise upstream high-leaf and invalid vectors, changed message and wrong lengths. Cross-check with the pinned Python implementation `evm/sphincs.py`, which follows the spec definition by definition and is independent of this port. Preserve the seed, pin, commands and results for independent replay.

Measure stack, static buffers, kept nodes, provisioning cost and transport framing before selecting a cache or accelerating hashing. A full standard kept tree alone occupies 2,047 × 18 = 36,846 bytes before surrogates or metadata. Retain the standalone LNTP v1 target, zero heap, bounded stack, no Rust on target, and serialized hardware access. Verify USB enumeration, self-test and reboot on KAX62A.

## Q3. Demonstrate the signer on silicon

Provision a test key, confirm on device, sign the fixture and verify the captured bytes with upstream `evm/sphincs.py` and with the `verify` of this port. Exercise decline, exhaustion and power interruption. Record signature bytes, counter transitions, resource use and measured software and accelerated timings. Check SCE lane order and both sponge modes, BIO first-match semantics, and the planned RTL isolation and equivalence properties before claiming acceleration.

## Q4. Acceptance

Deliver reproducible host, Lean kernel, axiom, mutant, RTL and device receipts with signed revisions and the independent reviews specified in AGENTS.md. Keep the upstream model assumptions and local proof dependencies visible. Report measured host and device latency for this pin. State the trusted base: the upstream security theorem is transferred by definitional agreement, not re-proved here, and the Lean to C lowering, the C HAL and the compiler stay trusted. On-chain verification and gas are not claimed. Update the Human Spec Card from those receipts. Record an unavailable board or missing evidence as an open gate.
