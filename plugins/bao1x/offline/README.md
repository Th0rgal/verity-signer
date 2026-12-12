# Offline RV32 chain regression

`run.sh` re-emits Permute, Lanes, Sponge and Chain from `LeanKey/Fast`, links
`l_LeanKey_Fast_chainF___redArg` and runs the resulting RV32IMAC code in Unicorn.
It checks the local `evm/sphincs.py` against `refs/lean-sphincs/SHA256SUMS`
and uses its `chain` function, not a host build of the Lean implementation.

## Checks

From the workspace containing `leankey`, `lean-native` and Lean 4.36.0, with
current LeanKey dependency oleans, the built lean-native executable, LLVM/Clang
and LLD 18, GNU coreutils, Python 3.12 and uv:

```bash
export PATH="$PWD/lean-4.36.0-linux_aarch64/bin:$PATH"
cd leankey/plugins/bao1x
export UV_CACHE_DIR="$PWD/build/cache"
uv venv --no-python-downloads build/venv
uv pip install --python build/venv/bin/python unicorn==2.1.4
bash offline/run.sh
```

Only setup needs a wheel download on a cold cache. Repeat just the last
command with the same PATH. Outputs in `build/chain/` include host `.ll`,
RV32 `.o`, stack `.su`, `chain-all.o` before shims, `chain.elf`, `chain.nm`
and the flat `chain.bin` loaded at `0x10000`. No firmware packaging or device I/O.

## Assumptions and limits

- This tests the current LLVM emission, not production LNIR lowering. Strip
  host layout and triple, rename the two cross-module references and discard
  unreachable wrappers. Pointers become 32 bits but emitted USize stays i64.
  The only supported box is scalar zero (tagged pointer 1).
- ILP32 registers `a0..a4` carry offset, length (58), buffer, start and
  exclusive stop. The caller supplies a valid region. The buffer is uniquely
  owned, represented by one raw 4096-byte page at `0x40000`, not a Lean object.
  Reads and in-place writes check pointer identity and the full 64-bit index.
- Seven deterministic cases cover empty and reversed ranges, one step,
  a partial chain, all 15 steps, a byte carry and the unsigned upper boundary.
  The larger counters stress the ABI outside WOTS parameters. Check the returned
  pointer and every byte including the final big-endian counter and 18-byte
  result, except scratch `[0,400)` for active chains. Four negative calls
  require traps for an out-of-range read, a high index word, a foreign buffer
  and unsupported boxing.
- The symbol gate rejects unresolved, heap and Lean allocation/application
  symbols. Static frames must be at most 512 bytes. Each run has a separate
  4096-byte stack ending at `0x30000` and a ten-second return deadline.
  These checks do not prove a global stack bound, compiler correctness,
  full signature compatibility or silicon behavior.
