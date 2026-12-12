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
Replacing the installed stage at `0x60060000` needs explicit approval. Preserve boot0, boot1,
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
