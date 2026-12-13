# KAX62A, DGX Spark, 2026-12-13

## Public fixed-vector benchmark

`software.sig` is the response captured from USB 3-1, not a host-generated signature.
The probe accepts a single `S` byte. It does not accept a message or key from USB.
Its disposable seed is `00..1f`, deliberately different from the journal demo key.
The message is `a0..c3` inclusive. This benchmark has no confirmation or lifetime gate.
It is not the wallet demo. Do not use any of these public keys to protect assets.

Host Lean `keygenF` ran once. The image embeds the 100-byte header, 144 surrogate
bytes and 36,846 packed tree bytes in its signed application payload. The board
restores these ranges, transmits `A`, calls lean-native RV32 `signF`, transmits `B`,
calls `sealReply`, sends 5,646 bytes, wipes the arena and resets. The markers
measure host monotonic elapsed time, not CPU cycles. They exclude loading the tree,
sealing, signature transfer, reboot and host verification. One software run took
**427.608172 seconds**. Boot1 `5397e1b488c081566cef2c0e597e05426f67c1c3`
selects Dabao's default 700 MHz FCLK, nominally 350 MHz CPU (`libs/bao1x-hal/src/clocks.rs`
and `libs/bao1x-api/src/offsets/dabao.rs`). No independent clock measurement.

The physical ELF is distinct from the RAM-only adapter proof fixture. Its `signF`
is at `0x6006a552`. LLVM reports 118400 text, 0 data, 67756 BSS. Static per-function
stack checks passed (512-byte ceiling); no measured peak stack claim. The linked
image includes the same `signer.o` as the offline adapter but not its storage mock.
The remaining machine proof does not transfer by assuming the two ELFs equivalent.

After the offline `run.sh` and `host.sh` builds, run `bash plugins/bao1x/offline/sign_probe.sh`.
The following command **replaces the developer application** and boots it. It requires
exclusive CDC access on the enumerated application and returning bootloader, and a
previously validated board in the same factory and developer state.

```bash
python3 -Bu scripts/run_sign_probe.py --stage-sha256 14a5dae5d1f2ed5425929d49417c9dbcdd8e0c383d7612107e9d9b831ec7600f
```

```text
b50b9e31713036e4113f2b9993f90e818f307c9e3a5e984002a943afa0e1ea8a  tree.bin
72f28d39c79e2eac0d934ae7a9182faae3b0915330c66efbdf88c2df1394b3c2  sign.elf
payload 14a5dae5d1f2ed5425929d49417c9dbcdd8e0c383d7612107e9d9b831ec7600f UF2 6e17050fee7127b2480b492f032694230d35fb8898d2f8550576a742456b48dc blocks 466
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
confirmed blocks 466
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 11 after 1.322s
signF started
signF marker interval 427.608172s
PASS evm/sphincs.py 4571be3d2b62fbf6735d12ec6e947c108459a47b5e4af9fd322b944e6f1b9be80c262747 5646 94123052ba512f6c224157847ac57f8c1753fd8217ba516b825e35ad2aa94a33
ttyACM0 Baochip-1x USB device 13 after 3.740s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

Independent replay without hardware, from the repository root:

```bash
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
PYTHONPATH=refs/lean-sphincs/evm python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
import sphincs
pk, sk = sphincs.keygen(bytes(range(32)), 10)
seed, public, prf, root, profile, kept, surrogates = sk
tree = seed + public + prf + root + b''.join(surrogates) + b''.join(map(b''.join, kept))
assert sha256(tree).hexdigest() == 'b50b9e31713036e4113f2b9993f90e818f307c9e3a5e984002a943afa0e1ea8a'
sig = Path('receipts/silicon/software.sig').read_bytes()
message = bytes(range(160, 196))
assert len(sig) == 5646 and sig == sphincs.sign(sk, message)
assert sphincs.verify(pk, message, sig) and not sphincs.verify(pk, bytes(36), sig)
print(sha256(sig).hexdigest())
PY
```

## Combohash HF_SHA3, same public vector

`bash plugins/bao1x/offline/sign_probe.sh sce` keeps the Lean sponge, padding,
absorption, squeezing, searches and signature construction. Only the three calls
to the permutation in `Sponge.ll` redirect to the peripheral. `sce_check` compares
the entire 200-byte result against the compiled Lean software permutation on zero,
ascending and affine input bytes before allowing the benchmark. A failure prevents
the start marker. This KAT is empirical, not a proof of accelerator equivalence.
Trust includes SCE exclusivity, initialized constants, register and memory visibility,
and the state mapping in `hal/sce.c`. Scratch cleanup is not physical zeroization.

The accelerated ELF SHA-256 was `7496252c01607a8f8c5f61cbd9e0a8b31183c1a13b0d927c1b496cf082dab0d7`.
`signF` at `0x60069f3a`, 103158 text, 0 data, 67960 BSS. One run measured
**11.528571 seconds**, including the final SCE cleanup but excluding the boot KAT.
`cmp` against `software.sig` passed. This is about 37.1x faster, not a 1 to 3 second result.
The same application replacement and CDC access requirements apply:

```bash
python3 -Bu scripts/run_sign_probe.py --sce --stage-sha256 61dc56d407ca64acac9147801817d78f8d01791f1e699cadae372ffe776dfdd6
```

```text
payload 61dc56d407ca64acac9147801817d78f8d01791f1e699cadae372ffe776dfdd6 UF2 0d07fd2e21ca90cfe7c182ea27212c647c4e682ccb4e4099aa0e3777312d5dbd blocks 406
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
confirmed blocks 406
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 14 after 1.315s
signF started
signF marker interval 11.528571s
PASS evm/sphincs.py 4571be3d2b62fbf6735d12ec6e947c108459a47b5e4af9fd322b944e6f1b9be80c262747 5646 94123052ba512f6c224157847ac57f8c1753fd8217ba516b825e35ad2aa94a33
ttyACM0 Baochip-1x USB device 16 after 3.764s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```
