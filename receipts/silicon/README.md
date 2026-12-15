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

## Resident-state Combohash (`sce-fast-probe`), same public vector (2026-12-15)

`bash plugins/bao1x/offline/sce_fast_probe.sh` redirects `sponge`, `chainF`, `forsLevel`,
and `tryCounter` to the resident-state `combohash` HAL (`hal/sce_fast.c`, `hal/sce_fast_resident.c`,
`hal/sce_fast_check.c`, `hal/sce_fast_bridge.c`), eliminating `64.83x` of emulated RV32 instructions
(`1,256,594,661 -> 19,382,023`) and `6.19x` of combined SCE MMIO payload traffic (`32.87 MB -> 5.31 MB`).
Lean proves 50-word `MSG` retention and 32-byte `counterSearch` equivalence in `verification/FastSceEquiv.lean`.
On boot, `sce_fast_check` verifies both 200-byte single-permutation KATs and hardware `MSG[9..49]` retention
across permutations against compiled Lean software `permute` before admitting `signF`, and faults zeroize all
50 `MSG` words (`0` heap, `432 B <= 512 B` static stack).

The resident-state ELF SHA-256 was `4b0913e08579e5c6fe957a3bbc22b67fa30f010ec5dcf12851d4f48d3f773e38`
(`sign.bin` `4dfdf927a028e4a4a5f4d21ebea44bdb70dfecf5c817249bc415fd46ee7bf2fd`).
`signF` at `0x60068772`, 108728 text, 0 data, 68568 BSS. One physical KAX62A run measured
**5.838771 seconds** (**1.97x faster** than naive per-call SCE `11.528571 s` and **73.24x faster** than
software RV32 `427.608172 s`), including final SCE zeroization (`sce_clear`), with byte-for-byte equality
against `software.sig` (`94123052ba512f6c224157847ac57f8c1753fd8217ba516b825e35ad2aa94a33`):

```bash
python3 -Bu scripts/run_sign_probe.py --sce-fast --stage-sha256 4dfdf927a028e4a4a5f4d21ebea44bdb70dfecf5c817249bc415fd46ee7bf2fd
```

```text
payload 4dfdf927a028e4a4a5f4d21ebea44bdb70dfecf5c817249bc415fd46ee7bf2fd UF2 990ef30e0fb77af3fcf684a01f6ebebb7298b0cbdce69e4efc95213ad228d454 blocks 428
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
confirmed blocks 428
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 9 after 1.330s
signF started
signF marker interval 5.838771s
PASS evm/sphincs.py 4571be3d2b62fbf6735d12ec6e947c108459a47b5e4af9fd322b944e6f1b9be80c262747 5646 94123052ba512f6c224157847ac57f8c1753fd8217ba516b825e35ad2aa94a33
ttyACM0 Baochip-1x USB device 11 after 3.754s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

Staging the combined `live_fast.sh` wallet (`live.elf` `837a03862fcbd1d9703a978273fe83eda96b8b7df09a66e30d1fec4e345f2efe`,
`live.bin` `b5ff8d1c82625f80a9f274ebe18537b4ba8202d75dac9e3082651f0030f48cb6`, `100642` text, `0` data, `68568` BSS)
without reprovisioning reduced the read-only `V` ReRAM key restore and Keccak-256 check from `36.86 ms` to **`25.31 ms`**:

```text
payload b5ff8d1c82625f80a9f274ebe18537b4ba8202d75dac9e3082651f0030f48cb6 UF2 edfffee7ee86f84a85ac6ec2ca7f0bd3a6103dd8b1f13642d1706bf66a9d430e blocks 397
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
confirmed blocks 397
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 12 after 1.299s
V started
56 after 0.025309s
PASS pinned public key, digest and journal agreement 44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3
ttyACM0 Baochip-1x USB device 14 after 3.937s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

## Dedicated ReRAM and public demo key

`storage_probe.sh` built a read-only application (no linked commit or increment
symbols). Binary SHA-256 `e29757d57c234ce7ab1f0ee9e9656c91bd1f550c49174277bc33aafbe265f229`.
On USB device 17 the response to `R` was `01 01 01 01`: both 1 KiB journal pages,
all 37 retained pages, and the 34 application counters read zero. The host lost
the returning sysfs node with ENODEV, then independently confirmed the boot1
identity, bootwait and factory hashes on USB device 19. Zero reads alone cannot
establish access permissions.

The operator allocated these pages within the bare-metal application. Journal
starts are `0x60095000` and `0x60095400`. The retained area is
`[0x60095800,0x6009ec00)`. Only the first 37,122 bytes are live. Each programmed
32-byte block is flushed and checked. A 32-byte Keccak digest follows the retained
key. Restore compares that digest and an independently recomputed digest against
the constant in the image. This is a publicly known test key, not secure provisioning.

The `P` image at `32c804f`, payload SHA-256
`8890e2497d20d9026564599344566a0ef687f07ae6534cf0405f45c2c9f0a359`, generated
the tree on the board using Lean `provisionF` and SCE. No tree was embedded or
uploaded. The image had no linked counter increment routine. It initialized
zero tickets and programmed the retained data. Both `P` and the next read-only
`V` disconnected before the response. At `0x6006ba88` Clang emitted a call to
`__wrap_memset` for a stack reply, outside the permitted arena. The corrected
firmware fills every byte explicitly and rejects HAL memory-library calls at build.
No second initialization was sent. Provisioning time was not established.

The following read-only `V` run after reset and application replacement confirms
the stored digest, restored key, both journal records and matching counter total.
It does not exercise a counter increment, power cut or user confirmation.

```text
payload 1df3576c641818506eff028f3063d02dc043f9d9e17ece3afdc0bc586fb53b74 UF2 711f3815c55f1a091c83bbae8d6a913535eb6f29fb41a832b479d8cfc82c105c blocks 228
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
confirmed blocks 228
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 26 after 1.314s
V started
56 after 0.036916s
PASS pinned public key, digest and journal agreement 44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3
ttyACM0 Baochip-1x USB device 28 after 3.953s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

## Combined image: refusal and cancellation

`bash plugins/bao1x/offline/live.sh` linked the restored-key path, PC13 gate,
SCE boot checks and charged journal. The 375-block developer-signed application
was installed without provisioning again. SHA-256:

```text
ELF     315d1eb8d290ff868320c51d02df4ee83542cde4c65d4251c741f02dcd1f312f
payload 80f05427fadfee1bfefeb77aa757ef2a9a5d7c20bae63c81ba6fdfb9711a0d8b
UF2     a313474d9b784eede61d451c46a0d415043d6d98e79af669d3d53408e60c06b0
```

On KAX62A USB 3-1, `D` followed by 36 zero bytes returned no acknowledgement
or signature. After reboot, `D` followed by `a0..c3` returned `Y`, which requires
the retained-key check and journal agreement. The host then sent `X` instead of
pressing SW2. Both runs ended in boot1 with matching factory partition hashes.

```text
ttyACM0 LeanKey PQ Wallet USB device 29 after 1.314s
wrong message refused: zero bytes and disconnect
ttyACM0 Baochip-1x USB device 31 after 3.959s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
ttyACM0 LeanKey PQ Wallet USB device 32 after 1.334s
Y received; cancel sent
cancelled: zero further bytes and disconnect
ttyACM0 Baochip-1x USB device 34 after 3.948s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

Neither run demonstrates a physical counter increment, signature retrieval after
SW2, power-cut safety or storage endurance. The 17 host transport tests and the
offline USB fixture exercise simulated failures, not physical button behavior.

After the cancellation and reset, `python3 scripts/provision_demo.py` (no flags)
sent only `V` to this same application. It validated the stored key and journal
again. The response checks counter agreement, not the numerical counter value.

```text
ttyACM0 LeanKey PQ Wallet USB device 35 after 1.334s
V started
56 after 0.036863s
PASS pinned public key, digest and journal agreement 44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3
ttyACM0 Baochip-1x USB device 37 after 3.951s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

The [RV32 replay](../host/provision.md#installed-payload-emulation) exercises the
same payload bytes with simulated peripherals, not the physical switch.

## USB renumbering on cancellation

On a second `D` / `Y` / `X` exchange the host held the first descriptor during
re-enumeration, as it does when awaiting a signature. The device returned to
boot1 on **ttyACM1**. The host recognized recovery on the original USB port
without opening it as a signer or waiting for the full session deadline.
`find_boot` then located the unique KAX62A recovery interface by identity rather
than assuming ttyACM0. A separate read-only boot audit succeeded on ttyACM1.

```text
ttyACM0 LeanKey PQ Wallet USB device 38 after 1.330s
Y received; cancel sent
KAX62A returned to boot1 before signature retrieval after 3.986s
ttyACM1 Baochip-1x USB device 40 after 0.000s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

## Physical SW2 confirmation and signature retrieval

`live-sw2.sig` (`5,646` bytes, SHA-256
`c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85`) was
captured from the same installed `live.sh` application (`payload`
`80f05427fadfee1bfefeb77aa757ef2a9a5d7c20bae63c81ba6fdfb9711a0d8b`) on KAX62A
without reflashing or re-provisioning.

In Phase 1 (`python3 -Bu scripts/live_demo.py --output receipts/silicon/live-sw2.sig --timeout 900`),
`boot1` validated the factory and developer partitions on `/sys/devices/platform/NVDA8000:00/usb1/1-1`,
booted `LeanKey PQ Wallet` on `ttyACM0` (USB device `5`), accepted `D` followed
by `a0..c3`, and returned `Y`. Pressing and releasing physical `SW2` pulled
shared `PC13` / `EMS4000RSW` `SEL` low, disconnecting USB during counter/journal
commit and `combohash`-accelerated `completeProvisionedDemo`, before
re-enumerating `LeanKey PQ Wallet` on `ttyACM0` (USB device `6`). Because an
agent turn boundary terminated the detached staging process before re-enumeration,
Phase 2 connected directly to USB device `6` via `device_sign.py` helpers, sent
`G`, read all `5,646` signature bytes with zero trailing bytes, sent `X` to
close and reset, verified the signature against `refs/lean-sphincs/evm/sphincs.py`,
and confirmed `boot1` recovery on `ttyACM0` (USB device `8`). Because staging
and retrieval spanned two host processes, end-to-end confirmation wall-clock was
not measured as one continuous `time.monotonic()` interval, and no subsequent
`V` boot was run to read back the incremented counter value. Power-cut fault
injection and `340,000`-cycle ReRAM endurance remain untested on physical silicon.

```text
Public demo only. Fixed message: a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 5 after 1.323s
Fixed public demo (a0 through c3). Press and release SW2 on the device.

Connected to post-SW2 wallet: (PosixPath('/sys/devices/platform/NVDA8000:00/usb1/1-1'), 6)
CAPTURED 5646 bytes! SHA256: c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85
PASS evm/sphincs.py + EXPECTED vector match!

ttyACM0 Baochip-1x USB device 8
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
PASS post-SW2 boot1 recovery verified
```

Independent verification of `live-sw2.sig` without hardware, from the repository root:

```bash
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
PYTHONPATH=refs/lean-sphincs/evm python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
import sphincs
pk = bytes.fromhex('44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3')
message = bytes(range(0xa0, 0xc4))
sig = Path('receipts/silicon/live-sw2.sig').read_bytes()
assert len(sig) == 5646
assert sha256(sig).hexdigest() == 'c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85'
assert sphincs.verify(pk, message, sig) and not sphincs.verify(pk, bytes(36), sig)
print('PASS live-sw2.sig', sha256(sig).hexdigest())
PY
```

## Single-process `live-fast` physical SW2 confirmation, signature retrieval, and post-sign `V` audit (2026-12-15)

`live-sw2-fast.sig` (`5,646` bytes, SHA-256
`c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85`, byte-for-byte
identical to `live-sw2.sig`) was captured in one continuous host process from the
installed `live_fast.sh` application (`live.elf`
`837a03862fcbd1d9703a978273fe83eda96b8b7df09a66e30d1fec4e345f2efe`, `live.bin`
`b5ff8d1c82625f80a9f274ebe18537b4ba8202d75dac9e3082651f0030f48cb6`, UF2
`edfffee7ee86f84a85ac6ec2ca7f0bd3a6103dd8b1f13642d1706bf66a9d430e`) on KAX62A
without reprovisioning.

`boot1` booted `LeanKey PQ Wallet` on `ttyACM0` (USB device `24` after `1.333 s`),
accepted `D` followed by `a0..c3`, and returned `Y` (`+4.233 s`). After operator
confirmation (`SW2` press and release), the board air-gapped USB, committed the
hardware counter and ReRAM journal reservation, executed resident-state `sce_fast`
`completeProvisionedDemo`, and re-enumerated across Linux CDC renumbering on
`ttyACM1` (USB device `25`). The same host process automatically reconnected to
`ttyACM1`, sent `G`, read all `5,646` signature bytes with zero trailing bytes,
sent `X` to close and reset, and verified the signature against `evm/sphincs.py`
in **`0.104 s`** from USB reconnect (`513.666 s` continuous `time.monotonic()`
including human wait time before pressing `SW2`). KAX62A recovered to `boot1` on
`ttyACM0` (USB device `27`), and an immediate post-sign read-only `V` boot
(`provision_demo.py`, USB device `28`) completed in **`0.025919 s` (`25.92 ms`)**,
confirming the retained `37 KB` tree digest and post-increment counter/journal
agreement before returning to `boot1` (USB device `30`):

```text
[+   0.000s] Public demo only. Fixed message: a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 24 after 1.333s
[+   4.233s] ARMED on ttyACM0 USB device 24. Fixed public demo (a0 through c3). Press and release SW2 on the device.
KAX62A reconnected on ttyACM1, USB device 25
[+ 517.899s] PASS evm/sphincs.py: 5646 bytes, SHA256 c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85 (matches EXPECTED=True)
[+ 517.899s] Post-Y to verified elapsed: 513.666s (reconnect-to-verified: 0.104s)
[+ 521.924s] Post-SW2 boot1 enumerated on ttyACM0 USB device 27
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 28 after 1.309s
V started
56 after 0.025919s
PASS pinned public key, digest and journal agreement 44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3
ttyACM0 Baochip-1x USB device 30 after 3.952s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```
