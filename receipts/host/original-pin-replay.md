# Original pin replay, 2026-12-16

Local AArch64, Lean 4.36.0, base `8c1a1251fc4265ac193fd626bef3d4274cf1f543`.
Fresh upstream checkouts inspected: lean-native `6cc9e8e991d241703a347dd1e3368a8d17902fe9`,
turbo-lean `0f928bdf84549c1d7d600319a1b568853f4ce402`. Neither compiled the recorded firmware here.

The repository advanced its vendored reference to `a6d1db60a25539857124079b45ddc0c08d9fca65`.
For the original `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67` check, the script reads the
historical Python file from git and checks its SHA-256 before use. Full git history through
`367a523` is required. The Lean upstream `formal/Scheme/Spec.lean` diff is comments only;
this is not a proof of equivalence between upstream versions.

```sh
lake build
python3 scripts/axiom_audit.py --check
lake build replay-sw2
.lake/build/bin/replay-sw2
python3 scripts/replay_original_pin.py
```

On this NixOS host, run the executable via the system glibc `ld-linux-aarch64.so.1`
with `--library-path` set to its library directory. The supplied generic loader is absent.

* Build: 206 jobs. Audit: 672 declarations including 21 standalone, only `propext`, `Quot.sound`.
* `Tests/ReplaySW2.lean`: generated C calls `Spec_Fast_standardSignFast` via `@[csimp]`.
  The equality follows from `keyed_sign` for every arena, not just this fixture. The host
  adapter observes a List result. It is not the allocation-free device entry point.
* Native standard signing (seed `80..9f`, message `a0..c3`) matched the full fixture.
  Both SW2 captures matched it exactly and passed the Lean verifier, which rejected the zero message.
* Both captured signatures passed the original Python verifier. For each, the zero message,
  one-byte truncation and flipped first randomizer bit were rejected.
  Each signature: 5646 bytes, SHA-256 `c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85`.

This replay reads public artifacts only. The [silicon receipt](../silicon/README.md) records
SW2 confirmation and a subsequent `V` check. No board was attached for this replay. A successful
reboot does not establish interrupted-write durability, exhaustion or decline on silicon.
