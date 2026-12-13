# Public capture: reference permutation counts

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
