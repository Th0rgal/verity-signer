# AGENTS.md: LeanKey Architectural & Verification Charter

`LeanKey` is a freestanding Lean 4 hardware signer for parameterized `leanSPHINCS` (`SPHINCS-`) on the open-source Baochip-1x (`Dabao`, RV32IMAC + SCE `combohash` + 4x 700 MHz BIO PicoRV32 cores). All hardware codegen, silicon offloads, freestanding C99/RV32 HAL files, and RTL proofs live inside the self-contained target plugin `plugins/bao1x/` (`LNTP v1`), keeping `Th0rgal/turbo-lean` (`lean-native`) target-agnostic and zero-fork.

---

## 1. Non-Negotiable Engineering & Style Rules

1. **Zero Rust, Zero Heap on Target, Zero Compiler Fork**:
   - Target firmware is 100% pure Lean 4 lowered through `lean-native emit-lnir --json` (`LNIR_WIRE_V1`) into `plugins/bao1x/`, linked only against the minimal freestanding RV32 assembly / C99 HAL in `plugins/bao1x/hal/`.
   - Every target ELF must pass fail-closed `llvm-nm` symbol verification (`0` `malloc`, `free`, `calloc`, `realloc`, `lean_alloc_*`, `lean_apply_*`) and bounded `.su` stack checks before `.uf2` signing.
   - `LeanKey/*.lean` imports zero C headers, zero MMIO addresses, and zero `plugins/bao1x/*` modules so the exact same code runs natively on host (`arm64`/`x86_64`) for sub-second differential KATs and proofs, and extracts cleanly if `plugins/bao1x/` is split into `Th0rgal/ln-target-bao1x`.

2. **Plain Idiomatic Lean 4 Specifications (`formal-specs` Summit Criteria)**:
   - Write `Spec.lean` directly in standard Lean 4 (`structure`, `inductive`, `def`, `theorem`) with zero ceremonial wrapper types, zero tautological `evalSpec := evalImpl`, and zero shadow/stub namespaces.
   - Enforce the four Summit criteria: (a) **Simplicity** (observable input/output and state projections only), (b) **No overlap** (logically independent clauses, mutually exclusive `signed` vs. rejection outcomes with `s' = s` on every error), (c) **Scoped completeness** (explicit `CollisionFreeOn` over finite trace footprints rather than false global hash injectivity, and explicit `extractInTcb` boundaries), and (d) **Honest 30-second Human Spec Card** (`turbo-lean spec-card` + `README.md`).
   - Kernel soundness gate: `0 sorryAx`, `0 native_decide` in proof targets, and `Tests.AxiomAudit` allowing only `propext` and `Quot.sound` (escalate before introducing `Classical.choice`).

3. **Concise Algebraic Proofs & Simplicity Ratchet (`<= 350 LOC` per Lean Module)**:
   - Prefer short algebraic proofs (`decide`, `omega`, `rcases`, `split <;> simp_all`, `simpa`). Delete dead helpers, unused abstractions, and micro-optimizations that do not improve measured wall-clock signing latency or RRAM/SRAM footprint on `KAX62A`.
   - Keep `LeanKey/Params.lean` parameterized across `leanSphincs-s`, `leanSphincs-f`, `leanSphincs`, and future final EF parameter sets (one `Params` record addition, zero structural rewrites).

4. **Bilateral Mutant & Differential Backtesting (`kp-47c739bec662419d8d05f283de607b9e` & `formal-specs` Layer 3)**:
   - Every core security property in `Spec.lean` must be paired with (a) a deductive theorem for the real implementation and (b) a kernel-checked refutation (`¬ Spec mutant`) on a realistic bug mutant (`Tests/Mutants.lean`), including the `nconsigny/SPHINCS-` `B-01` tweak-position forgery class, WOTS+C sum/base bypass, pre-increment fault rollback on the hardware monotonic counter, confirmation display collision, and `hashcore.sv:183` 32-bit word-swap mismatch.
   - Every signature emitted by host Lean 4 and by physical `KAX62A` silicon must verify byte-for-byte against `nconsigny/SPHINCS-` (`LeanSphincs-SAsm.sol` / Python KAT oracle).

5. **Documentation & Prose Style (`kp-writing-style-guide`)**:
   - **Zero em dashes anywhere**: never write the em dash character in `README.md`, `PLAN.md`, `AGENTS.md`, docs, comments, or commit messages. Use commas, parentheses `(...)`, colons `:`, or periods.
   - Follow the `lean-ledger-bitcoin` and `bao-lean-rtl` structure in `README.md`: factual opening, `What to read` table, `Human Spec Card` (`Sources`, `Kernel-checked`, `RTL-checked`, `Silicon-checked`, `Trust boundary`), `What is not part of the claim`, and exact `Checks` commands. Zero marketing adjectives, zero emojis, zero unverified claims.

---

## 2. Mandatory 3-Model Quorum Protocol (`Fable` + `Astra` + `Carbon`)

Every milestone gate (`Q1` through `Q4` in [`PLAN.md`](PLAN.md)) requires independent read-only validation from all three model families before advancing:

- **Fable**: `consult_model(model="fable-5.2", read_only=true, notify_parent=true, files=[...])`
- **Astra**: `consult_model(model="gpt-6-astra", read_only=true, notify_parent=true, files=[...])`
- **Carbon**: `consult_model(model="carbon", read_only=true, notify_parent=true, files=[...])` (or read-only swarm verifier pinned to `gemini-4-carbon-high`)

### Quorum Guardrails
1. **Self-Contained Dossiers**: Write `receipts/quorum/gate-Q<k>-dossier.md` pinning the exact commit SHA, covered files, theorem inventory, mutant results, and silicon/RTL logs before dispatching the three consultants in parallel.
2. **Constructive Mathematical Framing**: Frame prompts around *formal specification adequacy, algebraic edge-case completeness, and state-machine refinement* (avoiding offensive exploit terminology that triggers `fable-5.2` safety filter false positives).
3. **Zero Mid-Turn Steering**: Never send follow-up messages to an active `consult_model` mission. Wait for terminal settlement and read via `get_consult_result`.
4. **Evidence-Tier Triage & Arbitration**: Classify every consultant finding under the 4 triage buckets (`Confirmed defect`, `Grey assumption`, `Boundary warning`, `Silent internal refactor`) and 6 evidence tiers (`executable-reproduced`, `kernel-checked`, `source-derived`, `conditional-API-hazard`, `refuted`, `blocked`). Audit proofs that appear suspiciously short (`kp-47c739bec662419d8d05f283de607b9e` §2.4). If `gpt-6-astra` flags a missing semantic boundary, treat it as a hard blocker (`BLOCKED_MISSING_DEPENDENCY`) rather than inventing toy stubs. If a provider hits quota, record `quorum: degraded (<provider>: <reason>)` explicitly in `receipts/quorum/`.

---

## 3. Local Toolchain, Swarm Parallelism & Hardware Lock (`m2air` + `KAX62A`)

### Verified Paths on `m2air` (`aarch64-linux` NixOS)
- **Lean 4.35.0 & `turbo-lean`**:
  ```bash
  TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean /run/current-system/sw/bin/turbo-lean --max-memory-mb 6144 build --project-dir .
  TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean /run/current-system/sw/bin/turbo-lean audit-spec Spec.lean
  TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean /run/current-system/sw/bin/turbo-lean spec-card --public-only Spec.lean
  ```
- **`lean-native` (`LNIR_WIRE_V1` extraction)**:
  `/run/current-system/sw/bin/lean-native emit-lnir --json --input <File.lean>`
- **RV32IMAC Offline Cross-Toolchain**:
  - `clang`: `/nix/store/5awl51qrkkasb1blic7b5pbk8va1d0l4-clang-21.1.8/bin/clang`
  - `ld.lld`: `/nix/store/p8w0pws75qknj8aczf6cba67dppb32cd-lld-21.1.8/bin/ld.lld`
  - `llvm-objcopy` / `llvm-nm` / `llvm-objdump`: `/nix/store/y083rrkwqw09vib1k7viwfbkb9qd49ls-llvm-21.1.8/bin/`
- **Remote RTL / Heavy Verification Node**:
  `ashur` (`10.88.0.11`, 64 GiB RAM, OSS CAD Suite: `yosys`, `sby`, `bitwuzla`, `verilator`, as used in `Th0rgal/bao-lean-rtl`).

### Parallel Swarm & Hardware Rules
- **One File, One Writer**: Parallel `swarm` authors use `workspace: "share"` with strictly disjoint file ownership per wave (defined in [`PLAN.md`](PLAN.md)). Coordinator updates `.system_generated/swarm/plan.json` whenever workers change.
- **Single Hardware Steward (`/dev/ttyACM0`)**: Dabao `KAX62A` (`1d50:6196`) is accessed exclusively by a single serialized `hw-steward` worker (or the coordinator) in `workspace: "inherit"`. Never run concurrent serial/UF2 sessions against `/dev/ttyACM0`.
- **Signed Git Commits**: Local git has `commit.gpgsign=true` bound to `yubikey-agent.sock`. Never disable `commit.gpgsign`. When YubiKey is unplugged, land verified commits on `Th0rgal/leankey` (private) via `gh api graphql` `createCommitOnBranch` and sync local `main` via `git fetch origin && git reset --hard origin/main`.
