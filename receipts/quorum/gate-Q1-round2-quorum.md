# Gate Q1, round 2: quorum composition

quorum: degraded (codex: usage_limit_reached for `orbrouter/gpt-6-astra` and `orbrouter/gpt-6.2-astra`)

| Seat | Requested model | Result | Served by |
|---|---|---|---|
| 1 | `orbrouter/claude-fable-5-2` | BLOCK (delayed report below; initial session `ses_da01368bdffelfn2507JINFXtV`) | Fable |
| 2 | `orbrouter/gpt-6-astra` | refused: `model_cooldown`, provider codex `usage_limit_reached` | |
| 2 | `orbrouter/gpt-6.2-astra` | refused: `model_cooldown`, provider codex `usage_limit_reached` | |
| 2 | `orbrouter/gemini-4-argon` | refused: `no_provider_for_model` | |
| 2 | `orbrouter/grok-4.3` | PASS with limitations (session `ses_d9ebe18a2ffeZPL7rRDSSeWxFy`) | xAI Grok, substitute for Astra |

Per `AGENTS.md` section 2, the second family is substituted, not dropped. The substitute received
Astra's round-1 findings F1 to F10 and was asked to check each fix against the files. Both reviews
target code commit `492528d` and dossier commit `d97f6b6`. Verdicts are appended below when they
arrive.

## Verdicts

### Seat 2 (Grok 4.3, substitute for Astra): PASS

- The reviewer reports building the code and running `axiom_audit.py --check` successfully in a
  clone at `/tmp/opencode/q1rev-grok/`. It checked Astra's F1 to F8 and F10 against the files and
  found each fixed.
- Its one finding (F9, grey assumption, source-derived) says the signed case omits the
  `reserved - 1` of `commit`. Triage: refuted. `reserve` adds one to `reserved` and `commit`
  subtracts it, so the net update of a signed step is exactly `{ w with used := w.used + 1 }`,
  which is what `WalletStepSpec` states and `walletStep_spec` proves. Mutant M19 shows that a step
  leaving an extra reservation is refuted.
- Coordinator's note on depth: the report contains no probe mutants of its own. It also describes
  `SignerSpec` as "requiring" `KeyWellFormed`, which is a consequence clause, not a requirement.
  This seat's PASS is therefore weaker evidence than a probing review. It is counted, and the
  limitation is recorded here.

### Seat 1 (Fable): BLOCK, delayed report

`ses_d9e70eb0fffeAizYs3LlhKWzvJ` reported after restart. Actual checkout `29d9174`,
not `492528d`. Reported 78 jobs and 285 audited theorems. This is not a vote on the
replacement protocol or the renewed Q1 review. Astra also blocked the old contract;
see `gate-Q1-dossier.md` R2-A1 through R2-A5.

| Finding | Bucket | Evidence tier | Disposition |
|---|---|---|---|
| N1, P1: status output on refusal | Confirmed defect | kernel-checked, conditional for the full old predicate | Current `ExactSlots` requires silence. `rejects_cancel_status` tests same-length output substitution. |
| N2, P2: missing charge or approval | Confirmed defect | kernel-checked | `signed_only`, `life_accounted`, `lifetime_limit` on the replacement protocol. |
| N3, P4: refused reset can refund | Confirmed defect | kernel-checked | `step_accounted` covers all events. |
| P5: intent step can return stale wallet | Boundary warning | kernel-checked | Transaction signing disabled. Do not rely on `IntentStepSpec` for accounting. |
| N4, P3: missing PRF regression | Confirmed defect | source-derived | Added E5 to the current protocol suite. The historical P3 was rejected. |
| N5, P7 to P9: self-consistent substitute signer | Confirmed defect | kernel-checked | `a532894` pins the port. No claim of formal upstream equivalence. |
| N6: stale documentation and missing assumptions | Grey assumption | source-derived | Historical counts are per pin. See renewal dossier for trust boundaries. Correct M16 documentation. |

P6 (wrong chain) was refuted. Probe results above are attributed to the reviewer, not
independently replayed. The old frame and lifecycle predicates remain superseded.
