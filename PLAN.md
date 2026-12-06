# PLAN.md: LeanKey Autonomous Execution Plan (Minimal Signer, `LNTP v1` Plugin & Silicon Proofs)

Target repository: `Th0rgal/leankey` (private until submission) at `/home/thomas/.orb/local-workspaces/transfer-fcf0c27d-900d-4278-8076-159ac313676b/leankey`.
Target hardware: Locally connected **Baochip-1x / Dabao** (`1d50:6196`, serial `KAX62A`, `boot1 v0.10.0-61-g5397e1b48`, developer mode active).
Deadline: **Dabao Open Hardware Hackathon**, Tuesday, Dec 15, 2026 at 21:00 ET.

---

## 1. Scope & Minimal Signer Feature Set

Deliver a complete, minimal, formally verified post-quantum hardware wallet in pure Lean 4 with zero Rust in the repo and zero fork of `Th0rgal/turbo-lean`:

1. **Pure Portable Lean 4 Signer (`LeanKey/`, zero C/MMIO imports)**:
   - `LeanKey/Params.lean`: Parameterized `Params` supporting `leanSphincs-s` (`4,164 B` sig, Light `16 KiB` & Standard `1 MiB` RRAM subtree caches), `leanSphincs-f` (`4,660 B`), `leanSphincs` (`5,684 B`), and instant drop-in of final Ethereum Foundation parameters.
   - `LeanKey/Keccak.lean`: Pure freestanding `Keccak-f[1600]` permutation, `Keccak-256` (`0x01` Ethereum padding), and 16-byte `leanSPHINCS` tweakable hash `Th(pkSeed, adrs, msg)` with `hashcore.sv`-compatible lane packing.
   - `LeanKey/WotsC.lean`: Parameterized base-`w` (`w=4`, `l=64`) WOTS+C chain evaluator and target-sum (`swn=128`) counter grinder.
   - `LeanKey/Fors.lean` & `LeanKey/Xmss.lean`: Parameterized FORS (`k=13`, `a=12`) + single-layer XMSS (`h=26`) signer and verifier with §14 RRAM cached-node lookup (`b=13` level-3 `16 KiB` Light cache and `b=20` levels-5..20 `1 MiB` Standard cache) and `R_0 + i` subtree randomizer search.
   - `LeanKey/Wallet.lean`: Deterministic key provisioning (`skSeed`, `pkSeed`, RRAM subtree precomputation), strict pre-emission hardware monotonic one-way counter increment (`WalletStepSpec`), injective ERC-4337 / EIP-8141 / EIP-712 confirmation summary formatter (`DisplayNonAmbiguousOn`), and physical button gate (`PC13`).

2. **Self-Contained Compiler Target & Proprietary Accelerator Plugin (`plugins/bao1x/`, zero `LeanKey` imports)**:
   - Implements the 4-command `LNTP v1` CLI (`./plugins/bao1x/bin/ln-target-bao1x capabilities | opt-lnir | emit | package`) consuming `lean-native emit-lnir --json` (`LNIR_WIRE_V1`) directly without `import Lean`.
   - `Bao1xPlugin/WireDecode.lean`: Standalone `LNIR_WIRE_V1` parser and SSA validator.
   - `Bao1xPlugin/Accelerate.lean`: Target-specific intrinsic & offload pass lowering `LeanKey.Keccak.keccakF1600` to Baochip-1x SCE `combohash` (`0x4002b000`, `HF_SHA3` with `SFR_OPT3` endian alignment) and sharding WOTS+C counter grinding across the **4x 700 MHz BIO PicoRV32 cores**. Pure `LNIR -> LNIR` algebraic rewrites emit certificates checked by `lean-native` `SymbolicTV`.
   - `Bao1xPlugin/RV32C99Emit.lean`: Pure Lean 4 `LNIR -> freestanding ILP32 C99` emitter with linear-buffer enforcement (retiring the early `wasm32` LLVM `sed` shim).
   - `Bao1xPlugin/BioAsmEmit.lean` & `Bao1xPlugin/Proofs.lean`: Direct zero-LLVM `LNIR -> RV32` machine-word emitter for the 4x BIO cores with kernel-checked `bio_emit_refines_lnir` (extending `Th0rgal/bao-lean-rtl`).
   - `plugins/bao1x/hal/`: Clean freestanding RV32IMAC HAL (`link.ld`, `.p2align 6` `crt0.S`, fixed Corigine xUDC USB 2.0 HS CDC-ACM `usb_cdc.c` matching `boot1`'s `PF5` + `PC13` `SE0` sequence and `d11ctime` `0x40042040` timing, `sce_bio_hal.c`, RRAM one-way counter MMIO, and hands-free soft-reboot back to `boot1`).
   - `plugins/bao1x/rtl/`: Reproducible SymbiYosys + Bitwuzla + Verilator RVFI harnesses (building on `Th0rgal/bao-lean-rtl` on `ashur`) covering `bio_bdma.sv` (`picorv32.v`), `combohasha.sv` (`hashcore.sv` `HT_SHA3` round/lane equivalence), and `scedma_ac.sv` key-slot isolation.

3. **Host Tooling, Differential KATs, Mutants & On-Chain Verification (`scripts/` & `Tests/`)**:
   - `scripts/leankey_cli.py`: Zero-Rust host CLI (`provision`, `pubkey`, `sign`, `counter`, `bench`, `reboot-boot1`) over USB CDC-ACM.
   - `Tests/KatDifferential.lean` & `scripts/verify_solidity_e2e.py`: Differential KAT suite + Foundry / EVM verification against upstream `nconsigny/SPHINCS-` (`LeanSphincs-SAsm.sol`), confirming ~39K EVM verification gas on signatures produced both on host and on physical `KAX62A` silicon.
   - `Tests/Mutants.lean` & `Tests/AxiomAudit.lean`: Bilateral mutant refutations (`M1..M5`) + strict axiom gate (`propext`, `Quot.sound` only; `0 sorryAx`).

---

## 2. Hindsight Methodology Integration (`formal-specs` + `kp-47c739bec662419d8d05f283de607b9e`)

Every specification and proof wave follows the Hindsight 4-stage methodology:

1. **Stage A: Quorum Program-Level Understanding & Minimal `Spec.lean`**:
   - Express `Spec.lean` in plain idiomatic Lean 4 (`formal-specs` Summit alignment, `orb-library#28`): observable state transitions, mutually exclusive error branches with `s' = s`, finite trace-scoped `CollisionFreeOn` (`HashDomain`), and explicit `extractInTcb` boundaries for USB framing and MMIO reads.
2. **Stage B: Deduce Property/Fuzz Obligations & Refute Realistic Mutants (`Tests/Mutants.lean`)**:
   - Prove that property-test invariants follow deductively from `Spec.lean` (`kp-47c739bec662419d8d05f283de607b9e` §2.2), and prove `¬ Spec M_i` on five concrete mutants:
     - `M1` (`B-01` tweak omission): omits tree height or keypair index in 16-byte `Th` tweak.
     - `M2` (WOTS+C sum/range bypass): accepts digits with `d >= w` or `sum != swn`.
     - `M3` (fault-rollback counter): emits `SignOutcome.signed` before advancing `sigCounter` or allows `sigCounter >= maxSignatureBudget`.
     - `M4` (display ambiguity): maps two admitted ERC-4337 / EIP-8141 user operations with distinct signing digests to identical confirmation text.
     - `M5` (`hashcore.sv` lane swap): packs 64-bit Keccak lanes into `combohash` without matching `d32 == 0` high/low 32-bit word order.
3. **Stage C: Cross-Implementation Differential Testing (`kp-47c739bec662419d8d05f283de607b9e` §2.3)**:
   - Validate `LeanKey` outputs against `nconsigny/SPHINCS-` reference vectors and `LeanSphincs-SAsm.sol` before and after `plugins/bao1x` hardware offload.
4. **Stage D: Independent Proof Audit & 3-Model Quorum (`Fable` + `Astra` + `Carbon`)**:
   - Inspect every proof for "too easy" discharges (`kp-47c739bec662419d8d05f283de607b9e` §2.4), run `turbo-lean audit-spec` + `turbo-lean spec-card`, and pass the 3-model quorum (`fable-5.2`, `gpt-6-astra`, `carbon`) with evidence-tier classification before merging the wave.

---

## 3. Parallel Wave Execution DAG & Disjoint Subagent Ownership

Parallel workers run via native `swarm` (`workspace: "share"` for authors, `workspace: "inherit"` for read-only auditors and the single `hw-steward` owning `/dev/ttyACM0`), coordinated with `.system_generated/swarm/plan.json` (`swarm_pane`). Heavy Yosys/SymbiYosys/Bitwuzla/Verilator runs execute on `ashur` (`start_mission` or remote job) and harvest receipts into `receipts/rtl/`.

```mermaid
flowchart TD
    W0["Wave 0: Spec Tightening, Mutants M1..M5 & LNTP v1 Manifest"] --> Q1{"Quorum Gate Q1<br/>(Fable + Astra + Carbon)"}
    Q1 --> W1A["Wave 1A (`plugin-compiler`)<br/>`plugins/bao1x/Bao1xPlugin/*`<br/>WireDecode + RV32C99Emit + BioAsmEmit"]
    Q1 --> W1B["Wave 1B (`plugin-hal`)<br/>`plugins/bao1x/hal/*` & `tools/*`<br/>Fixed xUDC USB (`PF5`+`PC13`+`d11ctime`) + SCE/BIO MMIO"]
    Q1 --> W1C["Wave 1C (`sphincs-core`)<br/>`LeanKey/{Keccak,WotsC,Fors,Xmss,Wallet}.lean`<br/>Pure Lean 4 Signer + Host KATs"]
    Q1 --> W1D["Wave 1D (`rtl-prover` on `ashur`)<br/>`plugins/bao1x/rtl/*`<br/>SymbiYosys + Bitwuzla (`bio_bdma.sv`, `combohasha.sv`, `scedma_ac.sv`)"]
    W1A & W1B --> HW1["Silicon Checkpoint S1 (`hw-steward` on `KAX62A`)<br/>Single USB replug -> hands-free CDC-ACM + soft-reboot loop"]
    HW1 & W1C & W1D --> Q2{"Quorum Gate Q2<br/>(Fable + Astra + Carbon)"}
    Q2 --> W2A["Wave 2A (`accel-pass`)<br/>`Bao1xPlugin/{Accelerate,Proofs}.lean`<br/>SCE `combohash` + 4x BIO WOTS+C offload + `bio_emit_refines_lnir`"]
    Q2 --> W2B["Wave 2B (`app-proofs`)<br/>`Proofs/*.lean` & `Tests/{Mutants,AxiomAudit}.lean`<br/>Full kernel proofs (`0 sorryAx`, `propext`+`Quot.sound` only)"]
    Q2 --> W2C["Wave 2C (`host-e2e`)<br/>`scripts/{leankey_cli,verify_solidity_e2e}.py`<br/>Host CLI + `LeanSphincs-SAsm.sol` EVM verification"]
    W2A & W2B & W2C --> HW2["Silicon Checkpoint S2 (`hw-steward` on `KAX62A`)<br/>Live `KAX62A` Provision + `PC13` Button Confirm + Sign + Latency Bench + EVM Verify"]
    HW2 --> Q3{"Quorum Gate Q3<br/>(Fable + Astra + Carbon)"}
    Q3 --> W3["Wave 3 (`polish-docs`)<br/>Code compression, `check_kernel_spec.py`, `README.md` in Thomas's style, `turbo-lean spec-card`"]
    W3 --> Q4{"Final Quorum Gate Q4<br/>(Fable + Astra + Carbon)"}
```

### Strict Per-Wave File Ownership Matrix

| Wave | Worker Roster Name | Workspace | Owned Paths (Exclusive Write) | Acceptance Oracle |
| --- | --- | --- | --- | --- |
| **Wave 0** | `spec-architect` | `share` | `Spec.lean`, `LeanKey/Params.lean`, `Tests/Mutants.lean`, `.turbo-lean/targets.json`, `plugins/bao1x/plugin.json` | `turbo-lean build`, `turbo-lean audit-spec`, `turbo-lean spec-card`, `M1..M5` compile |
| **Gate Q1** | `Fable` + `Astra` + `Carbon` | `read_only` | `receipts/quorum/gate-Q1-*.md` (written by coordinator) | 3/3 sign-off on spec minimalism, non-overlap, mutant fidelity, and `LNTP v1` contract |
| **Wave 1A** | `plugin-compiler` | `share` | `plugins/bao1x/lakefile.lean`, `plugins/bao1x/Bao1xPlugin/{WireDecode,RV32C99Emit,BioAsmEmit,Main}.lean`, `plugins/bao1x/bin/ln-target-bao1x` | Parses `lean-native emit-lnir --json`; emits freestanding ILP32 C99 (`0` `sed` hacks, `0` heap) + BIO RV32 words |
| **Wave 1B** | `plugin-hal` | `share` | `plugins/bao1x/hal/*`, `plugins/bao1x/tools/{baosign_uf2,uf2_flash}.py` (retiring legacy `hw/` & `scripts/build_rv32.sh` at merge) | Links cleanly with Wave 1A output; `llvm-nm` `0` heap; `.p2align 6` trap vector; `PF5`+`PC13` `SE0` + `d11ctime` verified |
| **Wave 1C** | `sphincs-core` | `share` | `LeanKey/{Keccak,WotsC,Fors,Xmss,Sphincs,Wallet}.lean`, `Tests/KatDifferential.lean` | 100% pure Lean 4; passes `Keccak-256` & `nconsigny/SPHINCS-` host KATs on both Light & Standard cache profiles |
| **Wave 1D** | `rtl-prover` (`ashur`) | `ashur` | `plugins/bao1x/rtl/*`, `receipts/rtl/*` | SymbiYosys + Bitwuzla PASS + Verilator RVFI trace match on `bio_bdma.sv`, `combohasha.sv` (`HF_SHA3`), and `scedma_ac.sv` |
| **Check S1** | `hw-steward` | `inherit` | `receipts/silicon-s1-usb-loop.txt` (exclusive lock on `/dev/ttyACM0`) | Single USB replug (if still in `SE0`), flash via `boot1`, enumerate `LeanKey` USB CDC-ACM, run self-test, soft-reboot back to `boot1` hands-free |
| **Gate Q2** | `Fable` + `Astra` + `Carbon` | `read_only` | `receipts/quorum/gate-Q2-*.md` | 3/3 sign-off on `LNTP v1` backend, RTL equivalence harnesses, pure Lean `leanSPHINCS` KATs, and hands-free USB loop |
| **Wave 2A** | `accel-pass` | `share` | `plugins/bao1x/Bao1xPlugin/{Accelerate,Proofs}.lean` | Offloads `keccakF1600` -> SCE `combohash` & WOTS+C grind -> 4x BIO cores; proves `bio_emit_refines_lnir` (`0 sorryAx`) |
| **Wave 2B** | `app-proofs` | `share` | `Proofs/{Keccak,WotsC,WalletStep,Display}.lean`, `Proofs.lean`, `Tests/AxiomAudit.lean` | Proves `Spec.lean` theorems + `M1..M5` refutations; `Tests.AxiomAudit` confirms only `propext` & `Quot.sound` (`0 sorryAx`) |
| **Wave 2C** | `host-e2e` | `share` | `scripts/{leankey_cli,verify_solidity_e2e,check_kernel_spec}.py` | End-to-end host CLI + `LeanSphincs-SAsm.sol` EVM verification (~39K gas) |
| **Check S2** | `hw-steward` | `inherit` | `receipts/silicon-s2-sign-bench.json`, `receipts/silicon-s2-e2e.txt` | Live `KAX62A` provisioning, `PC13` confirmation gate, monotonic counter increment, 3-tier silicon benchmark (SW RV32 vs SCE `combohash` vs SCE + 4x BIO), signature verified by `LeanSphincs-SAsm.sol` |
| **Gate Q3** | `Fable` + `Astra` + `Carbon` | `read_only` | `receipts/quorum/gate-Q3-*.md` | 3/3 sign-off on end-to-end proofs, silicon receipts, counter fault-safety, and EVM verification |
| **Wave 3** | `polish-docs` | `share` | `README.md`, `docs/SILICON_BRINGUP.md`, dead-code cleanup across `LeanKey/` & `plugins/bao1x/` | Zero dead exports (`check_kernel_spec.py`), `<= 350 LOC`/file, zero em dashes, crisp `README.md` in Thomas's style |
| **Gate Q4** | `Fable` + `Astra` + `Carbon` | `read_only` | `receipts/quorum/gate-Q4-final.md` | Unanimous 3/3 final audit on code elegance, spec honesty, reproducibility, and `README.md` / `AGENTS.md` quality |

---

## 4. Detailed Acceptance Criteria for Final Completion (`GOAL_COMPLETE`)

The autonomous `/goal` campaign is complete only when **all** of the following hold on `Th0rgal/leankey` `main` (with every commit signed & verified):

1. **Pure Lean 4 Kernel & Minimal Specs (`0 sorryAx`)**:
   - `TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean turbo-lean --max-memory-mb 6144 build --project-dir .` succeeds (`rc == 0`, `0` warnings).
   - `Tests.AxiomAudit` passes with only `propext` and `Quot.sound` across all `Spec.lean`, `Proofs/*`, and `Bao1xPlugin.Proofs` theorems (`0 sorryAx`, `0 native_decide`).
   - `turbo-lean audit-spec Spec.lean` passes (`0` vacuous, `0` trivial) and `turbo-lean spec-card --public-only --json Spec.lean` emits the `source_syntactic` Human Spec Card inventory (without twisting `rfl`/`decide` proofs to silence cross-file syntactic warnings, per `formal-specs` Layer 4); `Tests.Mutants` kernel-refutes all 5 bug mutants (`M1..M5`).
   - `scripts/check_kernel_spec.py` passes (every exported device entrypoint is accounted for in `Spec.lean`).
2. **Self-Contained `plugins/bao1x/` Target & Accelerator Plugin (`LNTP v1`)**:
   - `plugins/bao1x/` builds standalone with zero imports from `LeanKey/` and zero forks/modifications to `Th0rgal/turbo-lean`.
   - `./plugins/bao1x/bin/ln-target-bao1x` builds the full `LeanKey` signer firmware from `lean-native emit-lnir --json` with `0` heap symbols (`llvm-nm` verified) and bounded stack usage.
   - SymbiYosys + Bitwuzla + Verilator RVFI receipts in `receipts/rtl/` verify `bio_bdma.sv`, `combohasha.sv` (`HF_SHA3`), and `scedma_ac.sv`.
3. **Live Dabao `KAX62A` Silicon Verification & On-Chain Interoperability**:
   - Hands-free USB CDC-ACM + soft-reboot loop works reliably on `KAX62A` (`/dev/ttyACM0`).
   - Live `KAX62A` device provisions a `leanSphincs-s` keypair, enforces `PC13` user confirmation and monotonic counter increment (`rejectedUserDeclined` and `rejectedBudgetExhausted` tested on device), emits a `4,164 B` post-quantum signature, and verifies cleanly against `nconsigny/SPHINCS-` (`LeanSphincs-SAsm.sol`).
   - Measured silicon latency table recorded in `receipts/silicon-s2-sign-bench.json` comparing pure RV32IMAC software vs. SCE `combohash` vs. SCE `combohash` + `4x BIO` PicoRV32 grinding.
4. **4x Quorum Receipts & Code / Documentation Elegance**:
   - Complete quorum dossiers and verdicts from `Fable` (`fable-5.2`), `Astra` (`gpt-6-astra`), and `Carbon` (`carbon` / `gemini-4-carbon-high`) checked into `receipts/quorum/` for Gates `Q1`, `Q2`, `Q3`, and `Q4`, with zero unresolved `Confirmed defect` items.
   - Clean, minimal codebase (`0` Rust files, `0` legacy `hw/` duplicates, `0` em dashes) and a concise, scannable `README.md` written in Thomas's exact style (`What to read`, `Human Spec Card`, `What is not part of the claim`, `Checks`).
