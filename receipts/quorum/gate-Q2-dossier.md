# Q2 preflight: host interoperability and board feasibility

Review source `4f75f635a68d6e191fdfc964bc95dcdb5f7c12fc` in `Th0rgal/leankey`.
This is not a request for silicon acceptance. Report a separate verdict on the offline
claims and the remaining conditions for Q2. No signer has run on this board. No RTL
or hardware-backed persistence evidence exists for this design.

## Observable contract

One test fixture, seed `80..9f`, external 36-byte public key, raw message `a0..c3`.
Fresh physical release then press after receipt. The host cannot generate a button event.
One standard key (`b=10`), 340000 attempts including repeats and failures. Read both
provisioned counters, reserve one ticket, require exact durable readback before signing.
Only an authorized 5646-byte signature or silence. The transport can truncate delivery;
the client must not release a partial signature or retry. A transmitted prefix is not
silence at the wire. The host controls USB traffic, timing of cancellation and power cuts.
Power, timing, EM, invasive faults and debug are not proved confidential. The test seed
is public. The board has no verified display, so this is not Q1 arbitrary-message consent.

## Evidence and separation of claims

- `refs/lean-sphincs` pins `f074aa8c807d3bab6230e79014761469d35a54ca`. `LeanKey/Scheme.lean`,
  `Spec/Correct.lean`: local `verify_sign`, not equivalence to the upstream monadic scheme.
  `receipts/host/kat.log`: 31 native and 16 Python checks. `journal-host.log`: ten arm64
  signatures across two test keys on an earlier journal implementation.
- `LeanKey/Fast/` and `Spec/Fast/`: `chainF_spec`, `address_spec`, `wots_secrets`,
  `fors_secrets`, `digest_spec`, `layer_positions`, `standard_cutoff`. Missing composition:
  exact framing, both searches, full trees, signature assembly, compiler and ABI.
  `digest-rv.log`: 66 Python differential and 256 single-bit tests on a test-only image.
- `Spec/Fast/{Demo,Device,Journal}.lean`: `finish_release`, `release_commit`, `torn_write`,
  `releases_strict`, `lifetime`. Check especially whether `History` models the actual entry
  into execution. Assumes serialized calls, one invocation per durable acknowledgement,
  faithful reads, provisioned slots bound to this key, unchanged peer on interruption,
  no rollback. `Tests/{Demo,Journal}.lean` rejects stale replies, stale proposals, torn
  pairs accepted by max alone; witnesses one final attempt and excludes two. `Tests/AxiomAudit.lean`
  checks 432 declarations under `propext`, `Quot.sound` only. Q1 abstract review does not transfer.
- Lean 4.36.0, lean-native `b393177b82659de01014e83f2f5b37c35ff841f2`, turbo-lean
  `559cef172c5256bbdd336cab11c71f15864c9250`. `plugins/bao1x/offline/run.sh` retargets
  LLVM using Clang 18, checked shims and unique 65536-byte arena. `torn-rv.log` and
  `torn-qemu.log`: flat SHA-256 `a376b105e7c42ac1775d63729d2022278b5e7ced6b1ebad55ef7a496df1cfa48`,
  57790 bytes, exact upstream signature verified by Python. The QEMU wrapper supplies
  simulated slots `(339998,339999)` then `(340000,339999)`. Not a boot image.
- `plugins/bao1x/hal/{device,usb_cdc}.c`, `scripts/device_sign.py`, `hw/crt0.S`:
  `cmd-device.log` is arm64 with simulated peripherals and PTY; `cmd-usb.log` exercises
  30 synthetic controller cases including backpressure and timeouts. `cmd-adapter.log` is
  relocatable only. No `journal_read` or `journal_commit` on silicon. PC13 also drives SE0.
  A static frame gate is not a call-stack bound. No claim of stack or DMA erasure.
- `receipts/dabao-identification.md`: read-only bootloader identification, no app backup,
  no permission for replacement or persistent writes. The old boot self-test is unrelated.

Inspect exact sources read-only. Find counterexamples to claimed guarantees, mismatches
between Lean, lowered code and HAL, and missing assumptions. Distinguish observed defects
from conditional hazards and already declared gaps. Supply file/line, minimal trace and
recommended remedy. No changes, no device access, no firmware packaging, no network export.
