# Gate Q1, round 3: quorum composition

Round 2 ended with one BLOCK (Astra, findings R2-A1 to R2-A5, fixed in `a532894`) and one seat
lost to a provider timeout (Fable). This round asks two seats from different model families to
verify the fixes at the review pin, with mutant probes of their own.

quorum: degraded (codex: `usage_limit_reached` for `orbrouter/gpt-6-astra` and
`orbrouter/gpt-6.2-astra`; fable: `Model unavailable` for `orbrouter/claude-fable-5-2`; gemini:
`no_provider_for_model` for `orbrouter/gemini-4-argon`; glm: `usage_limit_reached` for
`orbrouter/glm-5.3`; qwen and leanstral: `model_not_found`. Both default seats are therefore
substituted.)

| Seat | Requested model | Result | Served by |
|---|---|---|---|
| 1 | `orbrouter/gpt-6-astra` | substituted | `orbrouter/google-opus` (session `ses_d9b69583dffeWfDJgQIJHxKkCJ`) |
| 2 | `orbrouter/claude-fable-5-2` | substituted | `orbrouter/MiniMax-M4` (session `ses_d9b690c64ffeB82y5ZBgpFOhgw`) |

Both seats are different model families (Anthropic Opus, MiniMax). Both reviews target code
commit `e90a042`, whose Q1 files are unchanged since `a532894`; the only code added after
`a532894` is the fixed-buffer WOTS chain (`LeanKey/Fast/Chain.lean`, `Spec/Fast/Chain.lean`), which
belongs to Q2 and is in the axiom audit. Each seat works in its own clone
(`/tmp/opencode/q1rev-r3-s1`, `/tmp/opencode/q1rev-r3-s2`), read-only on tracked files, and was
given the same briefing (`/tmp/opencode/q1rev-prompt-s1.md`, `/tmp/opencode/q1rev-prompt-s2.md`).

## Verdicts on e90a042

Seat 1: BLOCK. Seat 2: Token Plan usage limit (2056), no verdict. No quorum.
The following kernel results were reported by seat 1, not independently replayed after restart.

| Finding | Bucket | Evidence | Disposition |
|---|---|---|---|
| E8: arbitrary status sequences on decline | Confirmed defect | kernel-checked | Supersede `EmissionSpec` with exact slots and `authorized_only`, no status channel. |
| E9: signature without a fresh charge | Confirmed defect | kernel-checked | Review `life_accounted`, `lifetime_limit` and `signed_only` together. |
| L3/L4: refused reset and request can refund charges | Confirmed defect | kernel-checked | Review `step_accounted` over every protocol event. |
| W1/S1: refund on failure, ignored pruning | Silent internal refactor | refuted | Both rejected by the old contracts. |
| Seed width and stale dossier | Grey assumption | source-derived | Use `Protocol.Seed` and the new review pin, not the old dossier inventory. |

These are dispositions for the replacement protocol, not repairs to the historical predicates.
