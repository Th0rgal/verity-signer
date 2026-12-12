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
