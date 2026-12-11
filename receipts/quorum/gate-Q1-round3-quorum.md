# Gate Q1, round 3: quorum composition

Round 2 ended with one BLOCK (Astra, findings R2-A1 to R2-A5, fixed in `a532894`) and one seat
lost to a provider timeout (Fable). This round asks two seats from different families to verify
the fixes at the review pin, with mutant probes of their own.

quorum: degraded (fable: `orbrouter/claude-fable-5-2` returned `Model unavailable`; substituted)

| Seat | Requested model | Result | Served by |
|---|---|---|---|
| 1 | `orbrouter/gpt-6-astra` | pending | |
| 2 | `orbrouter/grok-4.3` (substitute for Fable) | pending | |

Both reviews target code commit `a532894`. Verdicts are appended below when they arrive.
