# Public capture: reference permutation counts

## Host signer phase attribution

Run `python3 -B scripts/measure_signer_phases.py` and
`python3 -B scripts/test_signer_phases.py -v` with the pinned Lean and
`leanc` on PATH. The temporary host build instruments the actual `signF`
sources, not the live binary. It stages the `00..1f` benchmark seed and
`a0..c3` message, checks the retained tree digest, compares all signature
bytes to `software.sig` and verifies with pinned Python (829 permutations).
The separate `80..9f` SW2 receipt is not a timing sample for this trace.

| Signing phase | Permutations |
| --- | ---: |
| Randomizer and index search | 659 |
| FORS | 34,931 |
| WOTS counter searches | 10,213 |
| WOTS signature generation | 1,035 |
| WOTS public-key reconstruction | 35,264 |
| Merkle parents | 62 |
| Total | 82,164 |

The standalone report requires 79,414 sponge calls and the exact signing
permutation counts by input length and phase, including 6,125, 3,527 and
561 WOTS counter trials by layer. It also checks explicit copies:
`path.5` copies 180 bytes across two paths, `path.10` copies 180 bytes
for one path, and `surrogate` copies the final 144 bytes separately.
These three phases perform no permutations.

All trace sites, including the final surrogate marker, require byte 500
to equal `0xa0`. For this public benchmark only, `trace_sha256` pins the
200,604 ordered phase, copy, sponge and permutation events (UTF-8, one LF
after each event, including the last):
`e1d81fc335a7f19c099184cb8a49164d88170014c3ad0804912a31aed3300c57`.
This rejects equal-total phase swaps and sponge domain or output-length
changes that preserve permutation counts. It checks the emitted events,
not the correctness of the instrumentation.

FORS and WOTS public-key reconstruction account for 70,195 permutations.
Profile these first on a separately authorized benchmark. If every call
transfers 50 words in each direction, state traffic is 16,432,800 bytes
each way. This estimate excludes setup, polling, boot checks and cleanup.
It is not a measured transfer count, phase duration or speedup.

## Reference implementation

From the project root, without a board:

```sh
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
python3 -B scripts/measure_signature_cost.py --tree plugins/bao1x/build/sign-probe/tree.bin
python3 -B scripts/test_device_sign.py
python3 -B scripts/test_boot_discovery.py
```

Omit `--tree` to regenerate the public key and retained tree using Python.
The measured run used the tree pinned by the [silicon receipt](../silicon/README.md).
The script checks its hash before deserializing. It runs the pinned Python
signer on `a0..c3`, compares all 5,646 bytes to `software.sig`, verifies that
capture and requires rejection on a 36-byte zero message. It counts calls to
`keccak_f` during signing and successful verification only. The table groups
permutations, not sponge invocations, by unpadded input length.

| Bytes | Sign | Verify |
| ---: | ---: | ---: |
| 58 | 51,964 | 616 |
| 62 | 10,213 | 3 |
| 72 | 2,511 | 0 |
| 76 | 16,430 | 188 |
| 128 | 1 | 0 |
| 132 | 658 | 1 |
| 328 | 3 | 3 |
| 688 | 384 | 18 |
| Total | 82,164 | 829 |

This is a deterministic public benchmark, not an expected cost, a bound,
a count of actual SCE transactions or evidence of fault resistance. It uses
the `00..1f` benchmark seed, not the provisioned demo seed. No ticket is used.
