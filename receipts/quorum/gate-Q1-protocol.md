# Q1 protocol revision, 2026-12-12

Review baseline `367a52328977379fbb6422ef1fe685c65becb202`. Q1 remains open.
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
open. The new contract still needs independent review. The old port-to-upstream equivalence gap
is a boundary warning, not discharged by a local reflexive equality or a passing fixture.
