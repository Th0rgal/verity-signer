# DGX Spark, 2026-12-12: bootloader identification only

`1d50:6196` exposed CDC ACM `/dev/ttyACM0` and a synthetic FAT update volume `BAOCHIP`.
Read-only queries `?`, `boardtype`, `bootwait check`, `audit` with carriage return.
Selected console lines, omitting identifiers and key material:

```text
Board type is set to: Dabao
bootwait is Enable
Board type reads as: Dabao
Boot partition is: Ok(PrimaryPartition)
Semver is: v0.10.0-61-g5397e1b48
Description is: bao2-0
Stepping is: A0
Boot0: key 0/0 (bao1) -> 60000000
Boot1: key 0/0 (bao1) -> 60020000
Next stage: key 3/3 (dev ) -> 60060000
== IN DEVELOPER MODE ==
CM7 & debug confirmed fused off
Boot1 receipts OK
Boot1 anti-rollback OK
```

The chip stepping is not a PCB revision. The application is developer-signed, but its identity
and restorability are unknown. The device was not booted, reset, flashed or reconfigured.
Temporary CDC access was removed. The stock update disk is not an application backup.
The operator subsequently approved replacing the installed developer application only.
Preserve boot0, boot1,
recovery settings and every unrelated storage region. This is not a signing receipt.

## Board design check, not physical identification

`dabao` revision `f1957a9f21be79f1a6c26d6807d0411eed38d357`, `dabao_v3c.kicad_pcb`
SHA-256 `9d73fb2bc0ead12dc946e1967a790824bdb3df54f31f0784fa58a2cb45a0bef9`:

- SW2 pad 1 is ground and pad 2 is net 20 `/PC13` (lines 11138-11172). U1 PC13 and
  U5 `EMS4000RSW` pin 10 `SEL` share net 20. U5 `C0+/-` are connector data lines,
  `L0+/-` are grounded, `L1+/-` go to the chip USB data pair (lines 16034-16136).
- SW1 goes through R2 to `/RST_N` (lines 6899-6909, 10213-10240), not another
  independent confirmation input. Xous `19bdc46729c7c8ebe8842d3573f9146632ad0a5a`,
  `libs/bao1x-hal/src/board/dabao.rs:35` also shares SE0 and the boot switch.
- Thus pressing SW2 on this design drives the selector low. Expect USB disruption;
  do not rely on keeping a CDC session across the press. The user's PCB revision,
  actual switch population and host response still need confirmation. Do not ignore a
  disconnect to preserve authorization. Prefer an independent momentary GPIO input or
  separate serial transport after verifying the physical board and wiring.

`pc13-usb.log` exercises transition from driving low to a pulled-up input, without
actively driving against a closed switch. `pc13-device.log` includes a simulated drop
on the first press sample: zero commits, zero reply bytes. These are not electrical tests.

## Developer boot side effects

The exact boot1 source revision is Xous `5397e1b488c081566cef2c0e597e05426f67c1c3`.
`bao1x-boot/boot1/src/secboot.rs` invokes the developer erase policy. In
`libs/bao1x-hal/src/sigcheck.rs`, `erase_secrets` revisits key slots and ACLs,
then increments the one-way `DEVELOPER_MODE` counter if below 15 (lines 470-472).
`bao1x-boot/boot1/src/audit.rs:235` shows only nonzero status, not saturation.
Early boot can also advance `EARLY_BOOT_COUNT` up to its automatic audit limit.
Developer status alone therefore cannot establish a reversible boot. Require
fresh erase-proof, recovery and identity checks, and explicit consent for any
unavoidable irreversible counter advances before boot. No lockdown, bootwait
change, key provisioning or unrelated data erasure is authorized.

## Public-only bring-up image, offline

After `bash plugins/bao1x/offline/run.sh`, run `bash plugins/bao1x/offline/probe.sh`.
The image has no signer, journal or test seed. One `0x4b` request runs 15 compiled
Lean WOTS chain steps on zero public inputs, returning 18 bytes before reset.
Unicorn with intercepted USB matched Python `23c5dbf731799cea624fc0a476f6d38bb1d3`;
`0x4a` gave no response. The ELF reports 11964 text, 0 data, 67752 BSS.
Independent libsodium Ed25519ph verification passed. Checked all 50 UF2 records,
their exact sequence, family, padding and payload, range `[0x60060000,0x60063200)`.
No device execution or deployment is claimed.

```text
1dea40617cc18fb89e8efbd42a2400f786dcb9a4da9df400f709feec158bf69e  probe.elf
cb9ffdb6034be23d40aa515a181b867c1412d05e25a80418aaea2b0a769075fd  probe.bin
ccbe97c51e3c3c3098125d14c453a5ebefc5abbc7e7948ebd6073ac7b55f53e1  probe.uf2
```

## 2026-12-12: physical application staged, not booted

With operator approval to replace the developer application, `scripts/stage_probe.py`
verified the reviewed payload and both signed variants, checked the USB identity,
and matched the two factory boot partition hashes before and after the writes.
The console reported bootwait enabled, primary partition, erased proof and collateral,
zero attack attempts, developer mode and early audit count 3 (limit 3). The command
`python3 -B scripts/stage_probe.py --stage` wrote only `[0x60060000,0x60063200)`.
Do not repeat this operation to check status. The default invocation does not upload.

`audit` invokes `validate_image`, which can raise the bare-metal anti-rollback
counter. To avoid any increase, the first signed image claimed zero. The actual
board reported its existing value of 1. Only the first 256-byte record differed
between the variants; the second write matched that reported value exactly.

```text
counter 0 UF2 SHA256 b076106f5e864380fdeceb88f6d6297a5f13e3e0a7759f90c1184f1eac435627
counter 1 UF2 SHA256 ccbe97c51e3c3c3098125d14c453a5ebefc5abbc7e7948ebd6073ac7b55f53e1
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
confirmed blocks 50
factory boot partitions match; Next stage did not validate: "Anti-rollback code too old, refusing image: 1"
confirmed blocks 1
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
```

Boot1 validates the application signature, not a byte-for-byte host readback.
No boot or reset command was sent. The separate one-way developer-mode count
is still unknown. The temporary serial ACL was removed and the Orb grant revoked.
This is not evidence of code execution, USB enumeration by the application or signing.

## 2026-12-13: physical WOTS chain and recovery

The operator authorized application-only developer boots and unavoidable developer and early
boot counter advances. Bootwait remained enabled. The original staged probe failed to enumerate:
Linux USB 3-1 logged descriptor read errors -110 and -71 before boot1 returned after 34.090 s.
The revised driver tracks the controller's initial address-zero status separately from host
control transfers. Only this bootstrap descriptor may retire with setup tag mismatch (193).
The first normal completion expires that exception before ring reuse. Simulated EP0 tests cover
late, missing, and erroneous initial completion and rejection of tag mismatch on a host transfer.

After the offline chain build, `bash plugins/bao1x/offline/probe.sh` produced ELF SHA-256
`2a285b14fdb5aeae0fef8c1177086258e7357d082711d34e5fdc11b6ba9a588d`.
`python3 -B scripts/run_chain_probe.py --stage-sha256 f4a0d43be7fcd00439e25829007e664258a7e7a2c15763855007f58db29f25c0`
replaces the developer application and boots it. It requires CDC access again after each USB
enumeration. This is a public-input 15-step WOTS chain, not a signature or journal test.
The elapsed interval includes USB. The observed response equals the independent Python chain.

```text
payload f4a0d43be7fcd00439e25829007e664258a7e7a2c15763855007f58db29f25c0 UF2 6322730f4bf2287ca2fa431d5fc525c1fa17d4c3e55288da0c51ad8e3ba4cc61 blocks 50
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
confirmed blocks 50
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
boot command sent once
ttyACM0 LeanKey PQ Wallet USB device 8 after 1.279s
probe reply 23c5dbf731799cea624fc0a476f6d38bb1d3, request round trip 0.026246s
ttyACM0 Baochip-1x USB device 10 after 3.950s
factory boot partitions match; Next stage: key 3/3 (dev ) -> 60060000
PASS public chain and recovery
```
