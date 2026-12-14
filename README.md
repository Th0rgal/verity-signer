<p align="center">
  <img src="logo.svg" width="180" alt="verity-signer" />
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

`verity-signer` runs [`ethereum/lean-sphincs`](https://github.com/ethereum/lean-sphincs) bare-metal on the open-source **Baochip-1x** (`Dabao` board).

All signing logic, counter checks, and secret wiping are written and proved in **Lean 4** with zero dynamic memory, then compiled via [`lean-native`](https://github.com/Th0rgal/lean-native) into a standalone RISC-V binary with no operating system underneath. A small C and assembly hardware layer connects USB, physical button confirmation, ReRAM storage, hardware one-way counters, and on-chip `Keccak-f[1600]` acceleration (**11.5 s** per `5,646`-byte signature on silicon, **37x** faster than software RISC-V).

<p align="center">
  <img src="docs/assets/verity-signer-hero.svg" alt="verity-signer: Lean 4 Proofs to Verified RISC-V Binary to Baochip-1x Silicon" width="100%" />
</p>

---

## 1. What Is Proved, and What Is Trusted

Instead of testing sample inputs, we prove in Lean 4 that our security rules hold across all possible inputs and failure paths, and validate compiled RISC-V ELF instructions directly so we do not have to trust C or LLVM optimizations to keep bounds checks or secret wipes intact.

> **Diagram colors:** **Green** = Formally verified in Lean 4 · **Slate** = Audited & tested bare-metal C/ASM · **Yellow** = Hardware & optical assurance (Baochip-1x + IRIS).

```mermaid
flowchart LR
  L1["1. leanSPHINCS Spec"]:::verified --> L2["2. 64 KB Lean Signer"]:::verified
  L2 --> L3["3. RISC-V Machine Code"]:::verified
  L3 -.-> L4["4. Bare-Metal C/ASM"]:::tested
  L4 -.-> L5["5. Baochip-1x Silicon"]:::hardware

  classDef verified fill:#DCFCE7,stroke:#15803D,stroke-width:2px,color:#14532D
  classDef tested fill:#F1F5F9,stroke:#64748B,stroke-width:1.5px,color:#1E293B
  classDef hardware fill:#FEF3C7,stroke:#D97706,stroke-width:2px,color:#78350F
```

- **Layers 1 to 3 (Green, formally verified in Lean 4):**
  - **Signer & protocol proofs:** Proves our fixed `64 KB` signer and separated key provisioning ([`Spec/Fast/Provision.lean`](Spec/Fast/Provision.lean)) match official `ethereum/lean-sphincs`, require physical confirmation, enforce the `340,000` lifetime signature limit across power cuts, and zero every secret byte in the `64 KB` buffer.
  - **Machine-code verification:** Reusable translation validation in [`lean-native`](https://github.com/Th0rgal/lean-native) alongside [`verification/RV32*.lean`](verification/) checks compiled RISC-V ELF bytes directly against Sail-aligned ISA semantics.
- **Layer 4 (Slate, audited & tested C/ASM):** About `1,200` lines of freestanding C and RISC-V assembly drive USB, button input, ReRAM, hardware counters, and the `Keccak-f[1600]` hardware engine (verified against Lean's software permutation on every boot and cleared after use).
- **Layer 5 (Yellow, hardware & optical assurance):** Once we reach physical silicon, digital proofs stop and we trust two things:
  1. **Chip design and analog physics:** Our proofs model digital instructions and memory, not electromagnetic radiation, power traces, or voltage/laser glitching (mitigated in practice by hash-only cryptography and Baochip's on-die glitch sensors and active tamper mesh).
  2. **Chip authenticity (IRIS):** Open hardware only helps if the chip on your board is genuine. Pure silicon is transparent under short-wave infrared light (`~1050 nm`), and Baochip-1x uses an exposed-backside package built for **[IRIS inspection](https://www.bunniestudios.com/blog/2023/infra-red-in-situ-iris-inspection-of-silicon/)**: with an infrared microscope camera, you can look straight through the back of the soldered chip to verify its physical layout non-destructively (see bunnie's [IRIS tutorials](https://www.bunniestudios.com/blog/category/iris/)).

---

## 2. Why Baochip-1x Fits a Post-Quantum Signer

Most hardware wallets split trust across two chips: a general microcontroller talking to a **closed-source Secure Element** under NDA, where you cannot inspect the silicon design or run your own verified binary directly.

**Baochip-1x (CrossBar Daric, 22nm)** puts everything on **one open-architecture chip**:

```mermaid
flowchart LR
  Host["USB Host"]:::tested <-->|"36 B msg / 5,646 B sig"| USB["USB 2.0"]:::tested
  Btn["SW2 Button"]:::hardware -->|"Air-gaps USB & confirms"| Lean

  subgraph Die["Baochip-1x Single-Chip Open Silicon (22nm)"]
    USB <--> Lean["Lean 4 Signer + 64 KB Arena (RISC-V)"]:::verified
    Lean <--> NVM["CrossBar ReRAM + 34 One-Way Counters"]:::hardware
    Lean <--> Crypto["Open-RTL Hardware Keccak-f[1600] (37x)"]:::hardware
  end

  classDef verified fill:#DCFCE7,stroke:#15803D,stroke-width:2px,color:#14532D
  classDef tested fill:#F1F5F9,stroke:#64748B,stroke-width:1.5px,color:#1E293B
  classDef hardware fill:#FEF3C7,stroke:#D97706,stroke-width:2px,color:#78350F
```

1. **ReRAM + 34 hardware one-way counters (`340,000` signature cap):** `leanSPHINCS` shrinks post-quantum signatures to `5,646` bytes by capping each key at **`340,000` lifetime signatures**, a bound Ethereum cannot enforce on-chain. `verity-signer` stores the `37 KB` precomputed top Merkle tree in on-chip CrossBar ReRAM (restored in `37 ms` with a Keccak integrity check) and pairs its two-slot journal in lockstep with **34 hardware monotonic counters** (`34 x 10,000 = 340,000` irreversible increments).
2. **Open-RTL `Keccak-f[1600]` acceleration (`427.6 s` -> `11.5 s`):** Keeping Lean's sponge, padding, WOTS+, and FORS logic intact while offloading only the raw 24-round `Keccak-f[1600]` permutation to Baochip's `combohash` engine speeds up physical signing by **37x** with byte-identical signatures.
3. **Physical USB air-gap on button press:** Pressing the onboard **`SW2`** button switches the board's hardware USB mux, physically disconnecting USB data lines while the chip advances the counter, signs, clears the accelerator, and wipes SRAM, before reconnecting USB to return the signature. *(Third-party hard blocks such as the bus crossbar, USB PHY, and ReRAM macros remain closed.)*

---

## 3. What Our Proofs Protect You From

Every theorem below is checked by Lean 4 using only standard axioms (`propext`, `Quot.sound`), with `0 sorry` and `0 Classical.choice`.

```mermaid
flowchart LR
  Req["1. Check 36 B Msg"]:::verified --> Press["2. Press SW2"]:::hardware
  Press --> Charge["3. Advance Counter"]:::hardware
  Charge --> Sign["4. Sign (11.5s)"]:::verified
  Sign --> Wipe["5. Wipe 64 KB RAM"]:::verified

  classDef verified fill:#DCFCE7,stroke:#15803D,stroke-width:2px,color:#14532D
  classDef hardware fill:#FEF3C7,stroke:#D97706,stroke-width:2px,color:#78350F
```

### 1. Protects against signing bugs or provisioned-tree mismatches

- **Risk:** Packing post-quantum hashing into a fixed `64 KB` buffer (and separating one-time ReRAM tree provisioning from per-signature hashing) can easily introduce silent offset, carry, or slice bugs.
- **Proof:** Importing official [`ethereum/lean-sphincs`](https://github.com/ethereum/lean-sphincs) directly, [`verification/UpstreamDevice.lean`](verification/UpstreamDevice.lean) and [`Spec/Fast/Provision.lean`](Spec/Fast/Provision.lean) prove that for **every** seed, restored key layout, and `36`-byte message, our `64 KB` signer outputs the exact reference public key and `5,646`-byte signature:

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

- **Risk:** A malformed request, mid-session cancel, or leftover scratch buffer could leave secret seed material in RAM or leak it into a reply.
- **Proof:** After any call ([`verification/UpstreamDevice.lean`](verification/UpstreamDevice.lean), [`Arena.lean`](verification/Arena.lean), [`UpstreamTrace.lean`](verification/UpstreamTrace.lean)), every byte of the `64 KB` buffer is `0` except the `5,646`-byte signature when authorized (`entire_arena`), all `32` seed bytes `[400..432)` are always zeroed (`no_residue`), and two chips with different secret keys leave **identical** memory traces once conditioned on approved signatures (`noninterference`):

```lean
theorem entire_arena (input : Buf) (length pressed : UInt32) (before after : Slots)
    (pos : Nat) (inside : pos < arena) :
    let output := completeDemo input length pressed before.1 before.2 after.1 after.2
    let message := bytesAt input 500 36
    let keys := simulateQ oracle (leanSphincs.Spec.keygen (bytesAt input 400 32) 10)
    let signature := simulateQ oracle (leanSphincs.Spec.sign keys.2 message)
    (Authorized message length pressed before after → at_ output pos = visibleByte signature pos) ∧
    (¬ Authorized message length pressed before after → at_ output pos = visibleByte none pos)

theorem no_residue (input : Buf) (length pressed : UInt32) (before after : Slots)
    (pos : Nat) (low : 400 ≤ pos) (highBound : pos < 432) :
    at_ (completeDemo input length pressed before.1 before.2 after.1 after.2) pos = 0

theorem noninterference {seed other : Bytes} {before start : Slots} {visits alternate : List Visit}
    (key : Provisioned seed visits) (otherKey : Provisioned other alternate)
    (same : disclose oracle seed before visits = disclose oracle other start alternate) :
    observe before visits = observe start alternate
```

### 3. Protects against unauthorized signing and counter-rollback attacks

- **Risk:** Malware on a host computer could request signatures silently, or cut power mid-write to roll back the counter past `340,000` signatures and break `leanSPHINCS`'s security bound.
- **Proof:** Every signature on the wire requires prior receipt and physical confirmation of those exact `36` bytes (`signed_only` in [`Spec/Protocol.lean`](Spec/Protocol.lean)), every attempt irreversibly advances the budget up to `340,000` (`lifetime_limit`), and a torn write across our two-slot journal (`torn_write` in [`Spec/Fast/Journal.lean`](Spec/Fast/Journal.lean)) never rolls the counter backward:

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

- **Risk:** Optimizing C and LLVM passes frequently delete "dead" secret-wiping loops before `return` or alter low-level bounds checks.
- **Proof:** Stepping compiled RISC-V machine instructions directly ([`verification/RV32Decision.lean`](verification/RV32Decision.lean), [`RV32Seal.lean`](verification/RV32Seal.lean), and `lean-native` ELF validation), `decision` proves unauthorized calls wipe all `64 KB` in machine code without entering `keygenF`, and `Seal.refines` proves the compiled `sealReply` binary zeroes every non-signature byte in RAM:

```lean
theorem decision {fetch : Fetch} ... :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        KeygenEntry regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final)

theorem refines {fetch : Fetch} (code : Layout fetch) ... :
    let memory := SealFrame.saved regs data
    ∃ final, RV32Memory.run fetch allowed (7 + cost memory + 10) ⟨⟨SealCall.target, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, final⟩, scrub memory⟩ ∧ final 10 = Wipe.base ∧
      Frame.ABI regs final ∧ Frame.Represents (scrub memory) (sealReply input)
```

---

## 4. Quickstart & Reproduce

### 1. Live Signing on Baochip-1x (`Dabao`)

On a provisioned board in `boot1` recovery, one command boots the signer, stages the `36`-byte message, waits for one **`SW2`** press (handling the USB air-gap disconnect and Linux `/dev/ttyACM*` reconnect automatically), verifies the `5,646`-byte signature with `evm/sphincs.py`, and writes `demo.sig`:

```bash
python3 scripts/live_demo.py --output demo.sig

sha256sum demo.sig
# Expected (standard fixture): c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85
```

See [`receipts/silicon/README.md`](receipts/silicon/README.md) and [`receipts/silicon/live-sw2.sig`](receipts/silicon/live-sw2.sig) for physical silicon receipts (`427.6 s` software RV32 vs. `11.5 s` hardware `combohash`, `37 ms` ReRAM restore after reset, physical `SW2` confirmation + USB air-gap signature retrieval, refusal checks, and cancellation recovery).

### 2. Reproduce All Proofs & Emulated RISC-V Tests (No Board Needed)

Only Lean `v4.36.0` is required (`lakefile.lean` has zero external Lean package dependencies):

```bash
# 1. Check all Lean 4 proofs and verify 0 non-standard axioms
LEAN_NUM_THREADS=2 lake build
python3 scripts/axiom_audit.py --check

# 2. Test host CLI, SW2 USB reconnect handling, and protocol edge cases
python3 scripts/test_device_sign.py -v
python3 scripts/test_boot_discovery.py -v

# 3. Build bare-metal RV32IMAC images (0 heap) and run Unicorn + QEMU + reset/exhaustion tests
cd plugins/bao1x
bash offline/run.sh && bash offline/usb.sh && bash offline/live.sh && bash offline/live_test.sh
cd ../..

# 4. Replay the upstream ethereum/lean-sphincs bridge + RV32 ELF machine-code proofs
#    (requires sibling checkouts ../lean-sphincs @ a6d1db6 and ../lean-native)
bash scripts/check_upstream.sh --rv32
python3 scripts/validate_rv32_ack.py
```

---

## 5. Scope & Honest Limits

- **Two distinct ELFs (hardware-accelerated live demo vs. software-only RV32 proof fixture):**
  1. The **physical `KAX62A` firmware** (`live.sh`) uses separated ReRAM provisioning, `34` hardware one-way counters, and Baochip's `combohash` `Keccak-f[1600]` engine (`11.5 s`, KAT-checked on boot, with `lean-native` scalar ELF validation covering `Journal.target`).
  2. The **software-only RV32 fixture** (`adapter.sh`) runs pure-software `Keccak-f[1600]` in RAM and carries the linked RV32 machine proofs (`keygenF`, `24`-round Keccak, admission, refusal wipes, and `sealReply`), while [`lean-native`](https://github.com/Th0rgal/lean-native) extends automatic RV32 validation across full `verity-signer` functions.
- **Stack spills & registers:** `sealReply` zeroes the `64 KB` signing arena in SRAM; compiler stack spills outside that buffer and CPU registers are not yet scrubbed on return.
- **HAL & display scope:** The C/ASM hardware drivers and `combohash` equivalence are empirically tested (on-boot KATs, Unicorn, QEMU, and physical silicon), not proved in Lean. The prototype confirms a fixed `36`-byte message with a public test key and no trusted display yet.
- **Physical assumptions:** `Keccak-256` security, factory `boot0`/`boot1` ROM, ReRAM physical endurance, and analog side-channels lie outside the digital proof model.

## Where Things Live

| Folder | Contents |
| :--- | :--- |
| [`Spec.lean`](Spec.lean), [`Spec/`](Spec/) | Protocol rules, journal proofs, `64 KB` arena & provisioning refinement |
| [`LeanKey/`](LeanKey/) | Pure Lean `leanSPHINCS` reference (`Scheme.lean`), fast signer (`Fast/Signer.lean`), and provisioning (`Fast/Provision.lean`) |
| [`verification/`](verification/) | Official `ethereum/lean-sphincs` bridge (`Upstream*.lean`), RISC-V ELF proofs (`RV32*.lean`), and Sail checks |
| [`plugins/bao1x/`](plugins/bao1x/offline/README.md) | Bare-metal Baochip-1x C99/ASM HAL (`hal/`) and offline emulators |
| [`receipts/silicon/`](receipts/silicon/README.md) | Physical `KAX62A` benchmarks, signatures, ReRAM restore, and refusal logs |
| [`scripts/`](scripts/), [`docs/`](docs/) | `live_demo.py`, `device_sign.py`, [`VERIFICATION_ROADMAP.md`](docs/VERIFICATION_ROADMAP.md), and [`SILICON_BRINGUP.md`](docs/SILICON_BRINGUP.md) |

## License

MIT. Built with **[The Verity Lean Stack](https://veritylabs.dev/tools)** ([`verity`](https://github.com/lfglabs-dev/verity) · [`turbo-lean`](https://github.com/Th0rgal/turbo-lean) · [`lean-native`](https://github.com/Th0rgal/lean-native) · [`lean-sys`](https://github.com/Th0rgal/lean-sys) · [`lean-ui`](https://github.com/Th0rgal/lean-ui)).
