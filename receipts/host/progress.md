# DGX checkpoint, 2026-12-12

## Fixed-buffer signer, after Q1

Upstreams fetched again: same `f074aa8c`, `b393177b`, `559cef17` as pinned below.
The built turbo-lean and Lean 4.36.0 passed the project build and 384-declaration audit,
including `keygenF`, `signF` and `sealReply`. The proof for `copy` requires nonoverlap
or a destination no higher than its source. `hashWork_keccak` and `shakeAt_spec` require
valid windows outside the first 400 bytes. Neither establishes that every caller meets them.

See `plugins/bao1x/offline/README.md`. LLVM 18 linked and internalized the Lean modules
and checked shims before optimization. On arm64, keygen plus five signatures took 0.812 s
and 0.810 s for the two test keys, excluding Python verification. The RV32 flat binary
SHA-256 was `3bf31490e99091c20e4839508d9460b368abe77ef5d128959e3cb0326309be8a`.
ELF text plus constants: 66302 bytes, external arena: 65536, largest static frame: 336.
No unresolved symbols or final relocations. Host and emulator logs: `fixed-host.log`,
`fixed-rv32.log`. Neither result is a silicon execution or a firmware policy test.

## Earlier probes

* Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Linux arm64.
* `ethereum/lean-sphincs` `f074aa8c807d3bab6230e79014761469d35a54ca`: the scheme diff from
  `86b9b9b` changes documentation only. The Python oracle now checks inputs and bounds all four
  searches. `python3 scripts/oracle_boundaries.py -v` passed five tests with reduced search budgets
  and controlled digest/digit inputs. These are oracle tests, not device tests.
* `lake build scheme-kat`, then `python3 scripts/scheme_kat.py --dir ../kat --bin .lake/build/bin/scheme-kat`
  produced `kat.json` and `kat.log` with the corresponding `--json` and `--log` options.
* `Th0rgal/lean-native` `b393177b82659de01014e83f2f5b37c35ff841f2` built with `lake build lean-native`.
  `bash plugins/bao1x/offline/run.sh` produced `rv32-chain.log`, 9608 bytes of ELF text,
  SHA256 `f6a0ed30ec879fef8f2b583db56a307d233484c6680fcdf500eaf170d8f3782e` for `chain.elf`.
  This is offline emulation with four checked C shims, not a boot image.
* `Th0rgal/turbo-lean` fetched `559cef172c5256bbdd336cab11c71f15864c9250`. The local bootstrap
  used installed `turbo-lean 0.1.0`, not a verified build of that revision. `turbo-lean --max-memory-mb 4096 build --project-dir .`
  and `python3 scripts/axiom_audit.py --check` passed. The audit now includes dotted and attributed theorem names.
* Passive USB evidence: `1d50:6196`, Baochip-1x, bcdDevice 1.01, CDC ACM and `Bao Semi USB update vdisk`,
  128 MiB synthetic disk, `BAOCHIP` FAT volume. No mount, serial writes or firmware uploads in this probe.
  The descriptors match `betrusted-io/xous-core` `19bdc46729c7c8ebe8842d3573f9146632ad0a5a`,
  `bao1x-boot/boot1/src/platform/bao1x/usb/{mod,handlers}.rs`. This does not identify a board revision.
  Both stock UF2 routes program persistent storage. Do not copy an image as a RAM test.

## Clean replay of `fa1f009675d005b59f723113d1a7a3624238b983`

Built turbo-lean from `559cef172c5256bbdd336cab11c71f15864c9250` with `cargo build --locked --release`.
With its `target/release` and Lean 4.36.0 `bin` first on PATH in a fresh checkout:

```text
$ turbo-lean --version
turbo-lean 0.1.0 (559cef17)
$ turbo-lean --max-memory-mb 4096 build --project-dir .
[turbo-lean] BUILT & CACHED replay (271 artifacts, interface_hash=0e6b8bef7687.., 23421 ms)
$ python3 scripts/axiom_audit.py --check
axiom audit: 365 theorems, axioms within {Quot.sound, propext}
```

Local executable SHA256:

```text
7c94a4346c1d250e442b2afa7e4d9dd1bb9698dd9fee449629ddac92be7c57a8  turbo-lean
d1a299490ac7d1011355736b6ff800e407573d8530638e96b04fdd67843e3024  lean-native
```
