# Retained tree, 2026-12-13

`LeanKey/Fast/Provision.lean` separates `keygenF` from `signF`. `KeyLayout` is a
precondition of the restored signing theorem, not something implied by comparing an
untrusted digest with untrusted storage. The test image must pin its expected digest
independently. The digest is Keccak-256, not SHA3-256. No claims about ReRAM durability,
hardware counter behavior, transport or code generation follow from this check.

Lean 4.36.0, warnings as errors, `#print axioms` after building `Spec.Fast.Provision`:

```text
'Spec.Fast.provision_spec' depends on axioms: [propext, Quot.sound]
'Spec.Fast.signProvisioned_spec' depends on axioms: [propext, Quot.sound]
'Spec.Fast.provisionDigest_spec' depends on axioms: [propext, Quot.sound]
'Spec.Fast.Journal.completeProvisioned_spec' depends on axioms: [propext, Quot.sound]
```

After the offline `run.sh` and `host.sh` builds, `bash plugins/bao1x/offline/provision.sh`
emits the new module using lean-native. A host harness provisions the standard vector
seed `80..9f`, retains exactly 37,090 bytes, restores into a cleared arena and signs
`a0..c3` on simulated ticket 340,000. It checks all non-reply bytes after success and
the entire refusal arena for wrong message, short input, missing press, exhausted
budget and stale readback. The upstream Python oracle recomputes the digest and
verifies the byte-for-byte upstream test signature.

```text
retained Keccak-256 ea72ccefe6c7b8db25742f77eff7bc1c1e3a84b6577a79ffd58a96e55a897a9b
PASS restored last ticket, refusal, wipe, Python oracle, signature SHA256 c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85
```

## Combined entry point, host simulation

After the preceding `provision.sh` check, run `bash plugins/bao1x/offline/live_test.sh`.
It links the `08d8058` firmware entry, retained layout, charged gate, journal and
host Lean LLVM (including the real record codec and software permutation). It
replaces USB, button, SCE status, storage and counter peripherals with test doubles.
Each invocation clears volatile arena state and retains the simulated pages and
counter. Output is compared byte for byte with the independently checked fixture.

Held and bouncing buttons, cancellation, wrong message, bad tree and failed KAT
produce no signature or charge. A missing retrieval command and a failed SCE
cleanup each consume a ticket without returning a signature. A failed journal
write after increment leaves a mismatch that prevents both the next request and
counter reinitialization. Separate seeded states test slots 128 to 129 and the
last ticket on slot 161. On exhaustion the installed version still sends `Y`
and requests confirmation, but neither charges nor emits a signature. `Y` is
only a staging acknowledgement. This is not a physical reset or power-cut test.

```text
PASS live entry: five exact signatures, interruption lockout, slot rollover, final ticket and exhaustion
```
