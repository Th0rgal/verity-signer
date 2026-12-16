# Q2 renewal: BLOCK at fc3407b, 2026-12-16

Astra `orbrouter/gpt-6-astra`, `ses_d7fce2ccbffen3tMI2dBfGLVs4`: BLOCK. Accepted narrow
interoperability (both Python oracles, executable-reproduced) and pure-source refinement
(source-derived). The host List adapter is a silent internal refactor, not target allocation
evidence. Probe and live payloads must be assessed separately.

| Finding | Bucket and tier | Disposition |
|---|---|---|
| Per-frame limit is not a reachable stack bound | Boundary warning, source-derived | Open. Need live ELF, complete Lean and HAL call paths, tail calls and trap behavior. Watermarks do not suffice. |
| Initial board provisioning cost | Boundary warning, blocked | Open. `V` is restore, not `P`. Requires a separately authorized physical run, not reprovisioning the current board by default. |
| Missing standalone LNTP entry point | Confirmed defect, source-derived | Open. Offline LLVM retargeting is not a standalone LNIR consumer. |
| Final symbol checks omit `free` | Confirmed defect, source-derived | Shared `offline/check_image.awk` for both live and four probe builds. `python3 plugins/bao1x/offline/test_check_image.py` passed four groups, including a defined `free`, undefined and malformed records and image-specific exclusions. Six scripts passed `bash -n`. No historical ELF revalidation claimed. |
| Physical accounting and acceleration | Boundary warning, conditional-API-hazard | Serialized event fidelity and SCE retention remain assumptions; physical lifetime is BLOCKED_MISSING_DEPENDENCY. |
| Staging frames and power loss | Boundary warning, source-derived | Live USB is not the Q1 interface. A subsequent V check does not exercise power loss, physical exhaustion or RTL. |

## Fable renewal: BLOCK at fc3407b

`orbrouter/claude-fable-5-2`, `ses_d7fce2cc9ffeX4tYnzKTipaBBM`. Independent check of the
current vendored Python verifier and both captures (executable-reproduced). Accepted host
interoperability and sequential source semantics only. Both seats block Q2.

| Findings | Bucket and tier | Disposition |
|---|---|---|
| B1, B2 | Boundary warning, blocked | Initial hardware P time and whole-image stack remain open. Host count below is not either measurement. |
| B3, B4 | Confirmed defect, source-derived | Missing standalone LNTP path and unsupported BIO claims remain open. `acbf761` fixes the symbol filter after the pin, without revalidating the old binaries. |
| N1 | Boundary warning, source-derived | Added accounting directly for `completeProvisionedDemo` after review. |
| N2, N5, N6 | Grey assumption, conditional-API-hazard | Trusted restore, faithful serialized events, intact peer and button samples without a verified clock. |
| N3, N4 | Boundary warning, source-derived | A cut between hardware and journal writes may lock out signing. Exhaustion can still prompt before refusal. |
| N7, N8 | Boundary warning, source-derived | Review code `fc3407b`, renewal dossier `3d5a80e`. Counts and tool SHAs refer to separate runs. Original and current upstream pins are distinct; vectors do not prove equivalence. |
| N9, N11 | Boundary warning, source-derived | Compiled proof coverage partial. No parallel search or BIO first-match claim. |
| N10 | Silent internal refactor, source-derived | List adapter is host-only. |

### Follow-up on B1 and N1, 2026-12-16

Local AArch64 Lean 4.36.0, base `acbf761`. Fresh roadmap checks: lean-native
`6cc9e8e991d241703a347dd1e3368a8d17902fe9`, turbo-lean `60ee0bf4aa34c4f877545dfc66b10027ccd069b1`.
`lake build provision-cost` then `bash scripts/provision_cost.sh` (on NixOS set `HOST_LOADER`
to the glibc `ld-linux-aarch64.so.1` path). One instrumented run, public seed `80..9f`:

```text
PASS standard public key; host provisionF ns: 3308811918
host Keccak-f permutations: 565258
```

The linker wraps the native permutation and checks the total against one initial SHAKE,
1024 leaves of 5 SHAKE blocks + 36 × 15 chain hashes + 6 compression blocks, 1023 parents,
two surrogate SHAKE blocks and eight root extensions. No digest, ReRAM programming, USB
or device timing is included. This does not close B1.

`Spec/Fast/Provision.lean`: `provisioned_dispatch` exposes the counted gate;
`provisioned_commit` derives atomic readback, nonzero ticket, message, length, press flag
and remaining room from nonempty output, without assuming correct key restoration.
`provisioned_strict` requires `NoRollback`. `provisioned_count` bounds nonempty replies
by enabled entries, `provisioned_lifetime` applies the 340000 cap under `History` and
`Serialized`. These results do not prove that the HAL produces such traces.

`Tests/Demo.lean` checks `ReadbackRequired` for the real entry and refutes the stale-buffer
variant on unchanged slots `(1,0)`. `Tests/Journal.lean` checks the positive transition
`(1,0)` to `(1,2)` with ticket 2 and a final admitted attempt. Kernel audit: 680 declarations
including 21 standalone, only `propext` and `Quot.sound`.

## Historical Q2 preflight: BLOCK, 2026-12-12

Both families reviewed `4f75f635a68d6e191fdfc964bc95dcdb5f7c12fc` using dossier `efff022`.
Codex (Bohr, `01a26a8e-5de4-7511-8f30-be531800d3c8`) accepted offline interoperability and
conditional accounting but rejected unconditional client publication. Claude Opus 5.5
(`53450193-ef26-4059-a21f-1e1aa4ca6e7a`, response 2676) accepted the narrow offline claims
with scope corrections. Both withheld Q2. Neither review covers later fixes or final firmware.

| Finding | Triage and evidence | Disposition |
| --- | --- | --- |
| Codex F1, unbuffered nonblocking pipe exits 0 after 4096/5646 bytes | Confirmed defect, executable-reproduced | `7062dae`: refuse nonblocking stdout, progress loop, atomic new path via `--output`. Blocking stream interruption can still expose a verified prefix. |
| Codex F2 / Opus M2, an acknowledged pair can label a cut or an attempt | Boundary warning, source-derived | BLOCKED_MISSING_DEPENDENCY for physical execution. `History` requires faithful event assignment; a pure call cannot prevent its own replay. |
| Codex F3, extra OUT traffic during TX; terminal close not necessarily cancellation | Confirmed defect, source-derived | Stop submitting on observed extra data or DTR falling after assertion. `cancel-usb.log` tests late traffic. Already submitted DMA cannot be retracted. |
| Codex F4 / Opus D1,H1,H2, physical confirmation | Grey assumption, conditional-API-hazard | Pass sampled result, still trust C and PC13. No verified time base, electrical isolation, debounce or display. |
| Codex F5, EP0 retirement, inherited DMA, reset | Boundary warning, conditional-API-hazard | Clear IFRAM after controller stop and reset. Outstanding control-buffer ownership, completion and reset quiescence remain open. |
| Opus D2, 60-second default could consume a ticket before reply | Grey assumption, conditional-API-hazard | Require an explicit deadline. No silicon latency can be inferred from QEMU. |
| Opus H3, trap bypasses normal wipe | Confirmed defect, source-derived | Reset handler now wipes the arena without using the stack. `trap-adapter.log` tests the simulated reset write. No guarantee under power loss or a second fault. |
| Opus H4, torn target may lock out all future signing | Boundary warning, kernel-checked | Intentional fail closed, e.g. `(5,6)` to `(6,6)`. No recovery by resetting counters. |
| Opus H5, cross-target ABI and RV32 composition | Boundary warning, executable-reproduced | `adapter-qemu.log` now covers the C adapter and signer together, not compiler correctness, the USB controller or silicon. |
| Opus M1, seed write between preparation and completion | Boundary warning, source-derived | Need a frame proof for the message read by `prepareDemo` and `completeDemo`. |

Post-review: `Spec/Fast/Dispatch.lean` addresses M1 with `seed_frame`, M2 with `dispatch`
and `missing_ack`. `execution_bound` computes enabled entries from the invocation log,
not success or a caller-supplied count. `Tests.Journal.final_attempt` distinguishes a cut
before the call from an admitted invocation with identical slots. The 442-declaration audit
passed. This is a proof about Lean evaluations given a faithful serialized trace, not
an operational proof of C execution, trap behavior or storage. F2 stays open at that boundary.

Open hardware gate: no authorized application replacement, slot provisioning, board USB
enumeration, self-test, reboot, cut tests or measured signing performance for this signer.
