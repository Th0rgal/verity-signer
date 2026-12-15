# Wave Sail + Randomizer Keccak-256 + Fast-SCE Quorum Receipt (2026-12-15)

## Audited Exact Heads

| Repository | PR | Base SHA | Audited Signed HEAD SHA |
| --- | --- | --- | --- |
| `Th0rgal/lean-native` | PR #264 (`proof/rv32-sail-unified-config`, follow-up to #258 / #261) | `32bb9042c617b96fc0048934a3b5bc1409308c2a` | `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff` (`verified: true`; mirrored on `proof/rv32-buffer-protection` `2c54daf96f8c03b2c27544fc50138515ce91b3f0`) |
| `Th0rgal/verity-signer` | PR #4 (`proof/verified-signer-plan`) | `a880cf233921a6fda708f45293b740c362524a45` | `55411f678828cf130237302612e5cee7056c45d3` (`verified: true`) |

Pinned combined software ELF: `wave1-contracts/chain.elf` (`d9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad`).
Preserved physical SW2 receipt (PR #5): `b7dd5d2d8db4fff9f80414437c9335ba01b33751:receipts/silicon/live-sw2.sig` (`c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85`), replayed offline (`PASS`).

## Two-Family Independent Read-Only Review Quorum

1. **Seat 1 (Gemini 4 Carbon):**
   - Wave 1A adversarial audit (`c57e1e8d-2cf9-4cb6-ba90-901ce7e62aaa`) and Wave 1B+2 exact-head audit (`e1ac6e50-a88b-4c43-a2f1-ad87788ea5bc`) on `2b23680` / `9fa8177`: raised six material findings (`[F1]` through `[F6]`).
   - Final exact-head re-review (`eaeb8e64-61d0-429f-aa89-b76cf3eb6a72`) on `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff` / `55411f678828cf130237302612e5cee7056c45d3`: `PASS across WS1, WS2, and WS3 (all six prior findings [F1] through [F6] verified closed, 0 material findings)`.
2. **Seat 2 (MiniMax-M4, `minimax/MiniMax-M4`; substituted for OpenAI/Anthropic/xAI due live provider quota exhaustion recorded by `get_capabilities`):**
   - Independent exact-head read-only audit (`1a6344fe-9208-4135-b04d-9d42519973f2`) on `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff` / `55411f678828cf130237302612e5cee7056c45d3`: `PASS across WS1, WS2, and WS3 (all six prior findings [F1] through [F6] verified closed, 0 new soundness, security, or boundary defects; 3 non-material informational notes on stack-local digest scrubbing and public witness slots)`.

## Triage and Remediation Ledger (`[F1]` to `[F6]`)

| Finding | Triage and evidence tier | Disposition |
| --- | --- | --- |
| `[F1]` Separate `codeCfg` and `dataCfg` in `SignerSail.Step` | Confirmed defect, kernel-checked | Closed in `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff` and `55411f678828cf130237302612e5cee7056c45d3`: `Bare.toSysConfig` derives `DataMem.SysConfig` from fetch `Bare.RegionConfig` (`toSysConfig_coherent`), unifying `signerCaptureConfig` and `signerSealedConfig` and proving `rejectReadOnlySnapshotStore` and `rejectRxCodeStore` on `Bare.toSysConfig`. |
| `[F2]` Pre-`idle()` `HOUT` writes to `arena`, unwiped partial outputs on fault, non-fail-closed invalid-arg paths in `sce_fast.c` | Confirmed defect, executable-reproduced | Closed in `9bbcf9a`: stack-buffered `HOUT` reads checked after `sce_idle()`/`sce_leave_op()`, `sce_zeroize_bytes` wipe on any mid-operation fault, `sce_fail()` on invalid arguments (`test_sce_fast.py` `5/5` PASS). |
| `[F3]` Missing `.rodata` `C.LW` in unified Sail and Spec Card scope | Confirmed defect, kernel-checked | Closed in `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff` and `55411f678828cf130237302612e5cee7056c45d3`: added `MapsStackRvc.clw`, RV32M `MUL`/`MULHU` (`decodePrefix37`, `execute_MUL`), `SignerMapped` (`refine_mappedStep`, `refine_mappedRun`, `scanPCsIn_covered`), `SPEC_CARDS/RV32_SAIL_UNIFIED.md`, `permuteRun_sail` (`494,488` steps), and `randomizerKeccakE2ERun_sail` (`steps + 495,390` steps). |
| `[F4]` Four files exceeding 350 LOC | Style/simplicity ratchet, source-derived | Closed in `9bbcf9a`, `d1c9ed9`, `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff`, and `55411f678828cf130237302612e5cee7056c45d3`: split `sce_fast.c`/`sce_fast_resident.c`, `rv32_sail_common.sh`/extractors/Spec Cards, and `SignerSailPermuteCov.lean.in`/`SignerSailKeccak.lean.in` (all `<= 350` LOC). |
| `[F5]` 18-byte vs 32-byte `counterSearch`, `MSG[14]` untested at boot, `FastSceEquiv.lean` omitted from `axiom_audit.py` | Confirmed defect, kernel-checked | Closed in `9bbcf9a`: `counterSearch` models 32-byte `HOUT[0..7]`, boot KAT patches `[9,15)` and `[15,16)` cover all 50 `MSG` words, and `scripts/axiom_audit.py` audits `FastSceEquiv.lean` (`670` declarations within `{propext, Quot.sound}`). |
| `[F6]` `RV32Permissions` omitted from `AxiomAudit.lean` `writeRoots` and `e2eCodeSlices` non-vacuity witness | Boundary warning, kernel-checked | Closed in `d1c9ed9` and `9bbcf9a`: added `LeanNative.RV32Permissions` to `writeRoots` (`1,604` pure-kernel + `16` LRAT theorems) and proved `CodeBacked` preservation + `e2eCodeSlicesWitness` in `CheckedRandomizerKeccak.lean.in`. |
