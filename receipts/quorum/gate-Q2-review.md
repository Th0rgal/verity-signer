# Q2 preflight: BLOCK, 2026-12-12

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
