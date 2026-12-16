# Q1 protocol revision, 2026-12-12

## Review renewal, 2026-12-16

Review `8c1a1251fc4265ac193fd626bef3d4274cf1f543` using the protocol scope, theorem and
mutant lists below. Default local seats Fable 5.2 and Astra. Round 3 substitutions
`google-opus` (BLOCK) and MiniMax M4 (quota, no verdict) covered the old predicates only.
Check E8, E9, L3 and L4 against the replacement, not `EmissionSpec` or `LifecycleSpec`.
The original requested upstream pin is `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67`
(vendored at `367a523`); the renewed tree vendors `a6d1db60a25539857124079b45ddc0c08d9fca65`.
The diff of `formal/Scheme/Spec.lean` changes comments only. The original Python verifier
accepted `receipts/silicon/live-sw2-fast.sig` and rejected a different message, truncation
and a changed randomizer. `receipts/silicon/README.md` records the SW2 and post-reset V
runs. Neither a power cut nor RTL equivalence is inferred from those runs. Q1 covers the
abstract protocol only. No credit for the prior review as a PASS on this revision.

quorum: degraded (`orbrouter/claude-fable-5-2`, `ses_d803a5084ffeosJyW7xDXUHQB5`:
timed out waiting for response headers, no verdict). Substitute `orbrouter/claude-opus-5-5`
(`ses_d7fd1d360ffewINqovK6Ij7HyP`) on the same `8c1a125` review pin. The later cancel-status and E5 tests are supplemental,
not part of either vote. The protocol implementation and proofs are unchanged.

### Renewal results

Astra `orbrouter/gpt-6-astra`, `ses_d803a5080ffe3YR63kh4dGqeID`: PASS, source-derived,
abstract protocol only. E8 is excluded by indexed `ExactSlots`, E9 by charging and strict
ticket order, L3/L4 by the total event transition. Grey assumptions (source-derived):
trusted confirm/execute events and a stable provisioned seed. Boundary warnings:
`run` from an arbitrary reserved state needs `History` (conditional-API-hazard); output
refinement is relative to `advance`, not arbitrary transitions; no liveness or physical
refinement (source-derived). The original extra-slot test was supplemented after review by
`rejects_cancel_status` for a same-length substitution. The README now qualifies the power-cut
and confirmation claims. Coordinator replay: 206 build jobs, 672 audited declarations including
two additions after review. See `receipts/host/original-pin-replay.md`.

Opus `orbrouter/claude-opus-5-5`, `ses_d7fd1d360ffewINqovK6Ij7HyP`: PASS, source-derived,
abstract protocol only. Read the pinned files with `git show`, including 13 protocol and
six framing results. No independent build. Confirmed E8/E9/L3/L4 resolved. Boundary warnings
(source-derived): use `confirmed_only` with `exact_slots` for position-level binding;
`signed_only` alone gives an existential history. `ExactSlots` relies on the separately proved
transition. Start idle or supply `History` (conditional-API-hazard). Grey assumptions
(source-derived): trusted event origin, faithful display, fixed seed and durable count. A
ticket accounts for an attempt, not signature randomness. Same-length substitution coverage
was added after the pin. No upstream equivalence, hardware, timing or delivery verdict.

**Renewal decision: PASS for the abstract raw-message protocol at `8c1a125` only.**
Two distinct families, one recorded substitution. `git diff 8c1a125 fc3407b -- LeanKey
Spec/Protocol.lean Spec/Framing.lean Spec/Correct.lean` is empty. Follow-up coordinator
build at `fa339e8`: 206 jobs, 673 declarations within the allowed axioms, including E5.
No transaction signing or physical deployment approval follows from this decision.

## Historical review pin and scope

Review `Th0rgal/leankey` at `11ff66c73be5b6f510ed51ee419ac4008582b884`.
The older `gate-Q1-dossier.md` describes a superseded model, not the current firmware contract.
This pin covers one provisioned 32-byte seed, the standard profile (b=10, limit 340000),
raw 36-byte messages and no transaction interface. The public verification key is external.
The host can replace or truncate a packet, but cannot create trusted confirmation events.
Each call requires consecutive receipt, confirmation of the same bytes and execution.
Confirmation charges storage. Failure, reset and cancellation never refund a charge.
The only reply is the exact 5646-byte signature or silence at that event. A signature
includes authorized FORS and WOTS values. Tickets count calls and are not cryptographic inputs.

## Files and theorem inventory

* `LeanKey/Framing.lean`, `Spec/Framing.lean`: `request_exact`, `signature_exact`,
  `request_roundtrip`, `signature_roundtrip`, `request_rejected`, `signature_rejected`.
* `LeanKey/Protocol.lean`, `Spec/Protocol.lean`: `step_accounted`, `life_accounted`,
  `lifetime_limit`, `within_limit`, `history_step`, `history_after`, `confirmed_only`, `call_history`,
  `releases`, `signed_only`, `authorized_only`, `exact_replies`, `exact_slots`.
  `ConfirmedOnly` is parametric in the transition; `ExactSlots` in the output function.
  `Spec/Correct.lean` supplies `verify_sign` for the local port, not the upstream oracle monad.
* `Tests/Framing.lean`: all five refutations passed (`rejects_prefixRequest`,
  `rejects_shortRequest`, `rejects_reversedRequest`, `rejects_uncheckedSignature`,
  `rejects_staleSignature`).
* `Tests/Protocol.lean`: `last_ticket`, `interrupted`, `cancel_blocks_replay`,
  `replacement_invalidates`, `mismatched_display`, `charge_preserved`, `one_use` passed.
  So did `rejects_rollback`, `rejects_retry`, `rejects_host_approval`,
  `rejects_charged_auto_approval`, `rejects_status_leak`, `rejects_extra_ticket`. The latter
  changes `<` to `≤` and is refuted on ticket 340001 without relying on signing success. The charged auto-approval mutant
  spends a fresh ticket for a valid host packet but has no physical confirmation.

## Evidence and limits

Lean 4.36.0, turbo-lean `559cef17`: `turbo-lean --max-memory-mb 4096 build --project-dir .`
passed. `python3 scripts/axiom_audit.py --check` passed 370 theorems, only `propext` and
`Quot.sound`. Reproduce the exact list with `Tests/AxiomAudit.lean`.
`ethereum/lean-sphincs` moved from `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67` to
`f074aa8c807d3bab6230e79014761469d35a54ca`: comments only in `formal/Scheme/Spec.lean`,
unchanged `formal/Tests/Spec.lean`, 32 lines added to `formal/Tests/Vectors.lean`, input checks
and four bounded searches in `evm/sphincs.py`. `refs/lean-sphincs/SHA256SUMS` pins vendored files.
`receipts/host/kat.log`: 31 native and 16 oracle checks passed. `receipts/host/rv32-chain.log`
is emulation only. `receipts/dabao-identification.md` is bootloader identification, not a
signing test. No RTL, full firmware, physical display, actual storage atomicity, RAM wiping,
transport interruption, timing, power, EM, entropy, compiler correctness or fault claim.

## Verdict: PASS for the abstract raw-message protocol only

Both reviewers checked the code pin above against dossier `a04d841` and replayed the
370-theorem audit. Neither vote covers compiler correctness, universal upstream equivalence,
physical confirmation, storage, transport or firmware refinement.

* Codex Huygens `01a26a43-e53b-7412-8e38-816268994a88`: PASS. Independent kernel probes
  reached ticket 340001 in the mutant and ruled out further calls from exhausted idle.
* Claude Opus 5.5 `53450193-ef26-4059-a21f-1e1aa4ca6e7a`: PASS. Clean 94-job build.
  The earlier off-by-one defect is closed by `within_limit` and `rejects_extra_ticket`.

## Review history

At `94cf51d`, Codex (Huygens) passed the abstract contract. Opus closed the earlier findings
but blocked on the missing transition-level exhaustion predicate. `11ff66c` adds `WithinLimit`,
its real-step theorem and the off-by-one mutant. The protocol implementation is unchanged.

At `fa1f009` Opus closed the earlier disclosure, approval and accounting findings in the model
but returned BLOCK on scope, the missing confirmation mutant and the dossier. This revision
separates transaction semantics from raw-message authorization, adds a per-prefix predicate and
mutant, and checks silence at every event rather than comparing just the list of replies.
The prior Codex follow-up handle was unavailable after handoff. No vote inferred.

Review baseline `367a52328977379fbb6422ef1fe685c65becb202`.
The initial Astra and Fable consultations both failed before review (fork workspace unavailable).
Substitutes: local Codex reviewer Noether, `01a26a33-5858-71c3-8549-bcf23db27298`, and
Claude Opus 5.5 on DGX, `53450193-ef26-4059-a21f-1e1aa4ca6e7a`. Both returned BLOCK.

| Confirmed defect in the old contract | Evidence | Replacement obligation |
| --- | --- | --- |
| Decline status can encode an unauthorized signature | Opus kernel probe, Codex source | `authorized_only`, `exact_replies`, no status channel |
| Host supplies its own approval | Opus kernel probe, Codex source | `call_history`, distinct trusted confirm event |
| Emission can reuse an uncharged ticket | Opus kernel probe, Codex source | `life_accounted`, `lifetime_limit`, `exact_replies` |
| Missing reset cases in lifecycle predicate | Opus kernel probe, Codex source | `advance` clears volatile phase, `step_accounted` covers all events |
| Pure signer hides extra calls | Both source-derived | explicit `Call` history, charged independently of response |

The Opus probes were reported by the reviewer, not rerun here. `Spec/Protocol.lean` replaces
the old lifecycle and emission predicates as the target for integration. See `Tests/Protocol.lean`
for reset, stale approval, replay, exhaustion, refund, retry and output controls. The trace starts
with the provisioned key and a durable count, never with a host-provided pending authorization.
Host traffic can only generate `host`; reset, cancel, confirm and execute are platform events.
The public display is the raw message, not a decoded transaction. A reset during a call may lose
its output; modeling partial delivery and proving the platform implements the event boundary remain
open. The old port-to-upstream equivalence gap
is a boundary warning, not discharged by a local reflexive equality or a passing fixture.
