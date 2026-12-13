<p align="center">
  <img src="logo.svg" width="128" alt="verity-signer" />
</p>

<h1 align="center">verity-signer</h1>

<p align="center">
  <strong>Formally verified post-quantum Ethereum hardware signer on open-source Baochip-1x silicon.</strong>
</p>

<p align="center">
  Built with <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/lfglabs-dev/verity">verity</a> ·
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

`verity-signer` runs [`ethereum/lean-sphincs`](https://github.com/ethereum/lean-sphincs) bare-metal on the open-source **Baochip-1x** (`Dabao` board, `KAX62A`), built as the flagship embedded workload for [`lean-native`](https://github.com/Th0rgal/lean-native)'s formally verified RISC-V compilation pipeline.

All cryptography, protocol rules, key provisioning, counter gating, and RAM scrubbing are written in **Lean 4** (`0` dynamic memory). Instead of booting an OS (like Xous), Baochip's bootloader jumps directly into our bare-metal binary backed by thin freestanding C and RISC-V assembly for USB, `SW2` button confirmation, CrossBar ReRAM persistence, hardware one-way counters, and `SCE` hardware `Keccak-f[1600]` acceleration (**`11.53 s` per `5,646`-byte signature on physical silicon**, `37.1x` faster than software RISC-V).

<p align="center">
  <img src="docs/assets/verity-signer-hero.svg" alt="verity-signer: Formally Verified Lean 4 and RISC-V Machine Code on Optically Inspectable Baochip-1x Silicon" width="100%" />
</p>

---

## 1. What Is Proved, and What Is Trusted

Rather than testing sample inputs, we prove in Lean 4 that our security invariants hold for every possible input and failure path, and extend [`lean-native`](https://github.com/Th0rgal/lean-native) to validate compiled RISC-V ELF instructions directly so we do not have to trust C or LLVM compilers to preserve bounds checks or secret wipes.

> **Color key in diagrams below:** **Green** = Formally verified in Lean 4 · **Slate** = Audited & tested bare-metal C/ASM glue · **Yellow** = Hardware & optical assurance (Baochip-1x silicon + IRIS).

```mermaid
flowchart TD
  L1["1. Official leanSPHINCS Math & Protocol Spec (Lean 4)"]:::verified
  L2["2. Zero-Heap 64 KB Signer & Provisioning (LeanKey/Fast)"]:::verified
  L3["3. Compiled RISC-V Machine Code (lean-native ELF validator + Sail ISA)"]:::verified
  L4["4. Bare-Metal C/ASM HAL (~1,200 LOC + On-Boot SCE Self-Test)"]:::tested
  L5["5. Physical 22nm Silicon (ReRAM, 34 One-Way Counters, SCE & IRIS)"]:::hardware

  L1 -->|"Proved equal byte-for-byte"| L2
  L2 -->|"Validated on compiled RV32 ELF bytes"| L3
  L3 -.->|"Explicit hardware & driver contract"| L4
  L4 -.->|"Silicon & optical assurance"| L5

  classDef verified fill:#DCFCE7,stroke:#15803D,stroke-width:2px,color:#14532D
  classDef tested fill:#F1F5F9,stroke:#64748B,stroke-width:1.5px,color:#1E293B
  classDef hardware fill:#FEF3C7,stroke:#D97706,stroke-width:2px,color:#78350F
```

- **Layers 1 to 3 (Green, formally verified in Lean 4):**
  - **Application refinement (`verity-signer`):** Proves our zero-heap `64 KB` signer and separated retained-key provisioning (`Spec/Fast/Provision.lean`) match official `ethereum/lean-sphincs`, enforce physical confirmation and the `340,000` lifetime budget, survive torn two-slot writes, and scrub all secret bytes from the `64 KB` buffer.
  - **Machine-code verification (`lean-native` + `verification/RV32*.lean`):** Rather than hand-proving binaries forever, reusable translation-validation machinery in `lean-native` (such as `rv32_scalar`, already validating `LeanKey.Fast.Journal.target` directly inside the deployed `KAX62A` SCE ELF, alongside `verity-signer`'s machine proofs over software `keygenF`, `Keccak-f[1600]`, refusal wipes, and `sealReply`) checks compiled RISC-V ELF bytes against Sail-aligned ISA semantics.
- **Layer 4 (Slate, audited & tested C/ASM glue):** Freestanding C99 and RISC-V assembly (`crt0.S`, `usb_cdc.c`, `live.c`, `persistence.c`, `charged.c`, `sce.c`) drive USB, ReRAM, hardware counters, and the `SCE` permutation peripheral. Before signing, `sce_check.c` verifies all `200` output bytes of the hardware `SCE` `Keccak-f[1600]` engine against the compiled Lean software permutation on boot, and `sce_clear()` zeroes the peripheral afterward.
- **Layer 5 (Yellow, hardware & optical assurance):** Once we reach physical hardware, digital math stops and we trust two things:
  1. **That there is no mistake in the chip design and physics behave digitally as expected:** Our proofs model `{0, 1}` instructions and memory. We do not model analog physics such as electromagnetic radiation, power-consumption side channels, or voltage/laser glitching (mitigated in practice by hash-only cryptography and Baochip's on-die glitch sensors and active tamper mesh).
  2. **That the physical chip on the board is actually the right one:** An open hardware design only helps if the factory did not swap or tamper with the silicon. Because pure silicon becomes transparent under short-wave infrared light (`~1050 nm`), Baochip-1x uses an exposed-backside package built for **[IRIS (Infra-Red, In Situ) inspection](https://www.bunniestudios.com/blog/2023/infra-red-in-situ-iris-inspection-of-silicon/)**: with a modified infrared microscope camera, you can look straight through the back of the soldered chip to check its physical layout non-destructively (see bunnie's [IRIS build guides and tutorials](https://www.bunniestudios.com/blog/category/iris/)).

---

## 2. Why Baochip-1x Fits a Post-Quantum Wallet

Most hardware wallets (like Ledger) split trust across two chips: a normal microcontroller talking to a **closed-source Secure Element** under NDA. You cannot inspect the Secure Element's hardware design or run your own verified binary directly inside it.

**Baochip-1x (CrossBar Daric, 22nm)** puts everything on **one open-architecture chip**, and `verity-signer` exercises its key hardware blocks together:

```mermaid
flowchart LR
  Host["USB Host (live_demo.py)"]:::tested <-->|"36 B msg / 5,646 B sig"| USB["Corigine USB 2.0"]:::tested
  Btn["Onboard SW2 (PROG / PC13)"]:::hardware -->|"Press air-gaps USB & confirms"| Lean

  subgraph Die["Baochip-1x Single-Chip Open Silicon (KAX62A, 22nm)"]
    USB <--> Lean["Lean 4 Signer + 64 KB Arena (VexRiscv RV32IMAC, 2 MB ECC SRAM)"]:::verified
    Lean <--> NVM["CrossBar ReRAM (37 KB kept tree + 2-slot journal) + 34 One-Way Counters"]:::hardware
    Lean <--> Crypto["Open-RTL SCE Combohash (Hardware Keccak-f[1600]: 37.1x speedup)"]:::hardware
  end

  classDef verified fill:#DCFCE7,stroke:#15803D,stroke-width:2px,color:#14532D
  classDef tested fill:#F1F5F9,stroke:#64748B,stroke-width:1.5px,color:#1E293B
  classDef hardware fill:#FEF3C7,stroke:#D97706,stroke-width:2px,color:#78350F
```

1. **On-chip CrossBar ReRAM + `34` Hardware One-Way Counters (`340,000` signature cap):** Unlike stateless SPHINCS+, `leanSPHINCS` compresses signatures to `5,646 B` by capping each key at **`340,000` lifetime signatures**. Nothing on Ethereum enforces that offline cap. On `KAX62A`, `verity-signer` stores the `37,090`-byte precomputed top Merkle tree (with a `32`-byte Keccak integrity digest, restored in `36.9 ms`) in internal CrossBar ReRAM (`0x60095800`) and pairs its two-slot ReRAM journal (`0x60095000`) in lockstep with **`34` hardware one-way monotonic counters** (`slots 128..161` @ `0x603DA000`, `34 x 10,000 = 340,000` irreversible increments).
2. **Open-RTL `SCE` `Keccak-f[1600]` acceleration (`427.61 s` -> `11.53 s`):** Keeping 100% of Lean's sponge, padding, and WOTS+/FORS logic intact while offloading only the raw 24-round `Keccak-f[1600]` permutation to `combohasha.sv` (`0x4002B000`, `HF_SHA3 = 6`) cuts physical signing latency on `KAX62A` by **`37.1x`** while producing the exact same `5,646` signature bytes.
3. **Physical air-gap during `SW2` signing:** On Dabao `v3c`, pressing the onboard **`SW2` (`PROG` / `PC13`)** button toggles the `EMS4000RSW` USB switch, physically disconnecting USB D+/D- while the chip charges the counter, signs, clears `SCE`, and scrubs SRAM, before re-enumerating USB to deliver the verified `5,646`-byte signature. *(Closed third-party blocks like the ARM bus crossbar, Corigine USB PHY, and TSMC ReRAM hard macros remain outside the open RTL boundary.)*

---

## 3. What Our Proofs Protect You From

Every theorem below is checked by Lean 4 using only standard axioms (`propext`, `Quot.sound`), with `0 sorry` and `0 Classical.choice`.

```mermaid
flowchart LR
  Req["1. Stage 36 B msg (Lean matchesDemo)"]:::verified --> Press["2. Press SW2 (USB disconnects)"]:::hardware
  Press --> Charge["3. OneWayCounter++ & ReRAM commit"]:::hardware
  Charge --> Sign["4. Lean signProvisionedF + SCE (11.5s)"]:::verified
  Sign --> Wipe["5. Lean sealReply wipes all 64 KB except sig"]:::verified

  classDef verified fill:#DCFCE7,stroke:#15803D,stroke-width:2px,color:#14532D
  classDef hardware fill:#FEF3C7,stroke:#D97706,stroke-width:2px,color:#78350F
```

### 1. Protects against signing bugs or provisioned-tree mismatches

- **What could go wrong without it:** Rewriting post-quantum cryptography into a flat `64 KB` buffer (and splitting one-time ReRAM top-tree provisioning from per-request signing) is error-prone; a single wrong offset, carry bit, or tree slice could silently produce invalid or weak signatures.
- **What we prove:** Importing the official [`ethereum/lean-sphincs`](https://github.com/ethereum/lean-sphincs) specification directly, [`verification/UpstreamDevice.lean`](verification/UpstreamDevice.lean) and [`Spec/Fast/Provision.lean`](Spec/Fast/Provision.lean) prove that for **every** seed, restored key layout, and `36`-byte message, our `64 KB` buffer signer outputs the exact same `36`-byte public key and `5,646`-byte signature as the official reference:

```lean
theorem public_key_upstream (arena : Buf) :
    bytesAt (keygenF arena) 432 18 ++ bytesAt (keygenF arena) 482 18 =
      (simulateQ oracle (leanSphincs.Spec.keygen (bytesAt arena 400 32) 10)).1

theorem keyed_sign_upstream (arena : Buf) :
    signedBytes (signF (keygenF arena)) = simulateQ oracle (do
      let keys ← leanSphincs.Spec.keygen (bytesAt arena 400 32) 10
      leanSphincs.Spec.sign keys.2 (bytesAt arena 500 36))

theorem signProvisioned_spec (s : Buf) (sk : LeanKey.SecretKey)
    (layout : KeyLayout s sk) (standard : sk.b = 10) :
    signedBytes (signProvisionedF s) = LeanKey.sign sk (bytesAt s 500 36)
```

### 2. Protects against secret key leaks over USB or in leftover RAM

- **What could go wrong without it:** A malformed packet, a cancelled request, or a forgotten temporary buffer could leave bytes of the secret seed (or derived secret state) sitting in RAM or leaking into an error reply.
- **What we prove:** After any call finishes ([`verification/UpstreamDevice.lean`](verification/UpstreamDevice.lean), [`Arena.lean`](verification/Arena.lean), [`UpstreamTrace.lean`](verification/UpstreamTrace.lean)), every byte `pos` of the `64 KB` buffer is `0` except the `5,646`-byte signature slice when authorized (`entire_arena`), all `32` secret seed bytes `[400..432)` are unconditionally zeroed (`no_residue`), and across any sequence of valid, cancelled, or malformed requests, two chips with different secret keys leave **identical** memory snapshots aside from approved signatures (`noninterference`):

```lean
-- Every byte [0..65536) after a call is 0, except the signature [23000..28646) when authorized:
theorem entire_arena (input : Buf) (length pressed : UInt32) (before after : Slots)
    (pos : Nat) (inside : pos < arena) :
    let output := completeDemo input length pressed before.1 before.2 after.1 after.2
    let message := bytesAt input 500 36
    let keys := simulateQ oracle (leanSphincs.Spec.keygen (bytesAt input 400 32) 10)
    let signature := simulateQ oracle (leanSphincs.Spec.sign keys.2 message)
    (Authorized message length pressed before after → at_ output pos = visibleByte signature pos) ∧
    (¬ Authorized message length pressed before after → at_ output pos = visibleByte none pos)

-- All 32 secret seed bytes [400..432) are always wiped to 0:
theorem no_residue (input : Buf) (length pressed : UInt32) (before after : Slots)
    (pos : Nat) (low : 400 ≤ pos) (highBound : pos < 432) :
    at_ (completeDemo input length pressed before.1 before.2 after.1 after.2) pos = 0

-- Two different secret seeds produce identical post-call memory traces once conditioned on approved signatures:
theorem noninterference {seed other : Bytes} {before start : Slots} {visits alternate : List Visit}
    (key : Provisioned seed visits) (otherKey : Provisioned other alternate)
    (same : disclose oracle seed before visits = disclose oracle other start alternate) :
    observe before visits = observe start alternate
```

### 3. Protects against unauthorized signing and counter-rollback attacks

- **What could go wrong without it:** Malware on a compromised laptop could ask the device to sign silently without your approval, or yank USB power mid-write to reset the signature counter and trick the key into signing more than `340,000` times (breaking `leanSPHINCS`'s post-quantum security bound).
- **What we prove:** No signature can ever appear on the wire unless preceded by receipt and physical confirmation of those exact `36` bytes (`signed_only` in [`Spec/Protocol.lean`](Spec/Protocol.lean)). Every attempt permanently advances the counter up to `340,000` (`lifetime_limit`), and an interrupted write to our two-slot journal (`torn_write` in [`Spec/Fast/Journal.lean`](Spec/Fast/Journal.lean)) never rolls the count backward:

```lean
theorem signed_only (seed : Seed) (charged : Nat) (events : List Event) (sig : Bytes)
    (emitted : some sig ∈ wire seed ⟨charged, .idle⟩ events) :
    sig.length = 5646 ∧ ∃ before message after,
      events = before ++ [.host message, .confirm message, .execute] ++ after ∧
      sign (keygen seed.val 10).2 message = some sig ∧
      verify (keygen seed.val 10).1 message sig = true

theorem lifetime_limit (charged : Nat) (bound : charged ≤ 340000) (events : List Event) :
    let (last, calls) := run ⟨charged, .idle⟩ events
    charged + calls.length ≤ last.charged ∧ last.charged ≤ 340000 ∧
    calls.Pairwise (fun left right => left.ticket < right.ticket)

theorem torn_write {before after : Slots} (start : Valid before) (room : high before < 340000)
    (peer : PeerIntact before after) (accepted : coherent after.1 after.2 = true) :
    Atomic standardLimit before after
```

### 4. Protects against compiler bugs or optimized-away memory wipes

- **What could go wrong without it:** Optimizing compilers (`clang -Oz` / `LLVM`) frequently delete "dead" `memset` secret-wiping loops right before a function returns, or miscompile low-level bounds checks.
- **What we prove:** Stepping compiled RISC-V ELF bytes directly ([`verification/RV32Decision.lean`](verification/RV32Decision.lean), [`RV32Seal.lean`](verification/RV32Seal.lean), and generic `lean-native` translation validation), `decision` proves that any unauthorized call executes `720,891` RISC-V instructions to zero the `64 KB` buffer before returning, and `Seal.refines` proves the compiled `sealReply` binary scrubs every non-signature byte in RAM:

```lean
-- Unauthorized calls never reach keygenF; they wipe all 64 KB in RISC-V machine code and return:
theorem decision {fetch : Fetch} ... :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        KeygenEntry regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final)

-- Compiled sealReply machine code @ 0x60065fbc scrubs [0..23000) and [28646..65536) to 0:
theorem refines {fetch : Fetch} (code : Layout fetch) ... :
    let memory := SealFrame.saved regs data
    ∃ final, RV32Memory.run fetch allowed (7 + cost memory + 10) ⟨⟨SealCall.target, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, final⟩, scrub memory⟩ ∧ final 10 = Wipe.base ∧
      Frame.ABI regs final ∧ Frame.Represents (scrub memory) (sealReply input)
```

---

## 4. Quickstart & Reproduce

### 1. Live Physical Signing on Dabao (`KAX62A`)

On the provisioned `KAX62A` board in `boot1` recovery, one command boots the installed firmware, stages the `36`-byte message, waits for you to press and release **`SW2` (`PROG`)** once (handling the physical USB disconnect and Linux `/dev/ttyACM*` re-enumeration automatically), verifies the `5,646`-byte signature against `evm/sphincs.py`, and writes `demo.sig` atomically:

```bash
python3 scripts/live_demo.py --output demo.sig

sha256sum demo.sig
# Expected (standard fixture): c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85
```

See [`receipts/silicon/README.md`](receipts/silicon/README.md) for full `KAX62A` silicon benchmarks (`427.61 s` pure software RV32 vs. `11.53 s` `SCE combohash`, `36.9 ms` ReRAM restore after reset, wrong-message rejection, and cancellation recovery).

### 2. Reproduce All Proofs & Emulated RISC-V Tests (No Board Needed)

`lakefile.lean` has **zero external Lean package dependencies** (only Lean `v4.36.0` is required):

```bash
# 1. Check all Lean 4 proofs (including Spec/Fast/Provision.lean) and verify 0 non-standard axioms
LEAN_NUM_THREADS=2 lake build
# (Or with turbo-lean: `turbo-lean build --jobs 1 --max-memory-mb 6144 --project-dir .`)
python3 scripts/axiom_audit.py --check

# 2. Test host CLI, SW2 reconnect discovery, and protocol edge cases
python3 scripts/test_device_sign.py -v
python3 scripts/test_boot_discovery.py -v

# 3. Build bare-metal RV32IMAC images (0 heap) and run Unicorn + QEMU + live-payload reset/exhaustion simulations
cd plugins/bao1x
bash offline/run.sh && bash offline/usb.sh && bash offline/live.sh && bash offline/live_test.sh
cd ../..

# 4. Replay the upstream ethereum/lean-sphincs bridge + RV32 ELF machine-code proofs
#    (requires sibling checkouts ../lean-sphincs @ a6d1db6 and ../lean-native)
bash scripts/check_upstream.sh --rv32
python3 scripts/validate_rv32_ack.py
```

---

## 5. Artifact Distinction & Honest Limits

- **Two distinct ELFs (`SCE` physical demo vs. software-only RV32 proof fixture):**
  1. The **physical `KAX62A` firmware (`live.sh` / `sign_probe.sh sce`)** uses `LeanKey/Fast/Provision.lean`, ReRAM + `34` hardware one-way counters, and Baochip's `SCE combohash` peripheral (`11.53 s`, checked against software Keccak on boot, with generic `lean-native` scalar ELF validation already covering `Journal.target`).
  2. The **software-only RV32 proof fixture (`adapter.sh`)** runs pure-software `Keccak-f[1600]` in RAM and carries the existing linked RV32 machine-code proofs (`keygenF`, `24`-round Keccak, admission, refusal wipes, and `sealReply`), while [`lean-native`](https://github.com/Th0rgal/lean-native) generalizes automatic RV32 translation validation across full `verity-signer` functions.
- **Stack saves & CPU registers:** `sealReply` and `_trap_reset` zero the `64 KB` signing buffer in SRAM; compiler stack spills outside that buffer and CPU registers are not yet scrubbed on return.
- **Hardware driver & raw-byte scope:** The bare-metal C/ASM HAL (`usb_cdc.c`, `live.c`, `persistence.c`, `charged.c`, `sce.c`) and `SCE` hardware equivalence are empirically tested (KATs, Unicorn, QEMU, and `KAX62A`), not deductively proved in Lean. The prototype confirms raw `36`-byte messages using a public test key with no trusted display yet.
- **Physical assumptions:** Standard `Keccak-256` cryptographic security, ROM `boot0`/`boot1`, ReRAM hardware durability, and analog side-channels lie outside the digital proof model.

## Where Things Live

| Folder | Contents |
| :--- | :--- |
| [`Spec.lean`](Spec.lean), [`Spec/`](Spec/) | Protocol rules, signature layout, journal proofs, `64 KB` buffer & provisioning refinement |
| [`LeanKey/`](LeanKey/) | Pure Lean `leanSPHINCS` reference (`Scheme.lean`), fast signer (`Fast/Signer.lean`), and provisioning (`Fast/Provision.lean`) |
| [`verification/`](verification/) | Official `ethereum/lean-sphincs` bridge (`Upstream*.lean`), RISC-V ELF proofs (`RV32*.lean`), and Sail checks |
| [`plugins/bao1x/`](plugins/bao1x/offline/README.md) | Bare-metal Baochip-1x C99/ASM HAL (`hal/`: USB, ReRAM, `34` counters, `SCE` Keccak) & offline simulators |
| [`receipts/silicon/`](receipts/silicon/README.md) | Physical `KAX62A` benchmarks (`software.sig`, `11.53 s` `SCE` run, ReRAM restore, refusal & recovery logs) |
| [`scripts/`](scripts/), [`docs/`](docs/) | `live_demo.py`, `device_sign.py`, UF2 signer, [`VERIFICATION_ROADMAP.md`](docs/VERIFICATION_ROADMAP.md), and [`SILICON_BRINGUP.md`](docs/SILICON_BRINGUP.md) |

## License

MIT. Built with **[The Verity Lean Stack](https://veritylabs.dev/tools)** ([`verity`](https://github.com/lfglabs-dev/verity) · [`turbo-lean`](https://github.com/Th0rgal/turbo-lean) · [`lean-native`](https://github.com/Th0rgal/lean-native) · [`lean-sys`](https://github.com/Th0rgal/lean-sys) · [`lean-ui`](https://github.com/Th0rgal/lean-ui)).
