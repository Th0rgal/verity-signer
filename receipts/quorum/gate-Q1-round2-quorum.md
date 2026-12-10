# Gate Q1, round 2: quorum composition

quorum: degraded (codex: usage_limit_reached for `orbrouter/gpt-6-astra` and `orbrouter/gpt-6.2-astra`)

| Seat | Requested model | Result | Served by |
|---|---|---|---|
| 1 | `orbrouter/claude-fable-5-2` | running (session `ses_da01368bdffelfn2507JINFXtV`, same reviewer as round 1) | Fable |
| 2 | `orbrouter/gpt-6-astra` | refused: `model_cooldown`, provider codex `usage_limit_reached` | |
| 2 | `orbrouter/gpt-6.2-astra` | refused: `model_cooldown`, provider codex `usage_limit_reached` | |
| 2 | `orbrouter/gemini-4-argon` | refused: `no_provider_for_model` | |
| 2 | `orbrouter/grok-4.3` | running (session `ses_d9ebe18a2ffeZPL7rRDSSeWxFy`) | xAI Grok, substitute for Astra |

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

### Seat 1 (Fable): pending
