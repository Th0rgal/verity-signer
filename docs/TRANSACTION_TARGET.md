# Transaction target decision, 2026-12-14

**Keep transaction signing disabled.** Recommend the pinned draft EIP-8141
canonical-hash proof as an offline interoperability target only. It has a
specified 36-byte input and executable verifiers. It does not choose our
account, chain or approval policy. Do not silently substitute the Bogota
baseline, a raw digest API or an ordinary Ethereum transfer.

## What to read

These are immutable source snapshots, not claims about branch tips or activation.

| Source | Evidence |
| --- | --- |
| Th0rgal/verity-signer PR #4 `34f26d34589b46db55b27435ee14f738863b38e5` | [Milestone 1](SIGNER_FIRST_ROADMAP.md), [raw-only policy](../PLAN.md), [vendor manifest](../refs/lean-sphincs/SHA256SUMS) |
| [ethereum/lean-sphincs `a6d1db60a25539857124079b45ddc0c08d9fca65`](https://github.com/ethereum/lean-sphincs/tree/a6d1db60a25539857124079b45ddc0c08d9fca65) | `formal/Scheme/Spec.lean`, `evm/sphincs.py:269`, `evm/src/LeanSphincs.sol:10` verify a supplied message, not a transaction. Solidity splits it into 32 and 4 bytes, with ABI word padding, not a rule for choosing the last four bytes. |
| [ethereum/EIPs `405f24bf6103b0242172cdd378e605541e1e2249`](https://github.com/ethereum/EIPs/blob/405f24bf6103b0242172cdd378e605541e1e2249/EIPS/eip-8141.md) | Draft 8141, lines 36-49, 70-105, 201-281, 301-325, 428-466, 786-793 and 900. Its [scheme pin](https://github.com/ethereum/lean-sphincs/blob/e03316dff00781c6e11a9ddaba15d3f6b63a87d5/formal/Scheme/Spec.lean) is `e03316dff00781c6e11a9ddaba15d3f6b63a87d5`. Both `Spec.lean` files have SHA-256 `78437fc66f65302f7853ad9271e191965d3527b50fda8c02186e9caa1e920efa`. The Python files differ. |
| [ethereum/execution-specs PR #4175 `58842f9bea939c4cd08236e688b3b97b0c11752b`](https://github.com/ethereum/execution-specs/tree/58842f9bea939c4cd08236e688b3b97b0c11752b/src/ethereum/forks/bogota) | `transactions/frame_transaction.py` resolves claims and computes both hashes. `vm/frame_interpreter.py:429` dispatches via `vm/protocol_verifiers/mapping.py` to `leansphincs.py`. `src/ethereum/crypto/lean_sphincs.py` calls `py-lean-pq` (`uv.lock`: `0.23.0b3`). This is the candidate state-transition oracle. |
| [ethereum/go-ethereum PR #36384 `320820f4a90507cf040d17fa90af9dca2dee1c96`](https://github.com/ethereum/go-ethereum/blob/320820f4a90507cf040d17fa90af9dca2dee1c96/core/vm/protocol_verifiers.go#L114-L129) | `leanSphincsVerifier` checks length and key hash, copies the digest into a zeroed message and calls `crypto/leansphincs.Verify`. Independent claim check, not by itself transaction approval. |

**Incompatible control:** [execution-specs `404b3b9fe695a3d4c6d0cccdce379c00ec105e4f`](https://github.com/ethereum/execution-specs/blob/404b3b9fe695a3d4c6d0cccdce379c00ec105e4f/src/ethereum/crypto/lean_sphincs.py)
uses leanVM `f26be5b12a353776deca4bd44c5834c9bc773691`, 32-byte key and
message, 7,740-byte signature. Its Bogota wrapper expects 7,804 bytes, not
5,746. The same verifier address does not establish compatibility.

## Exactly what the draft signs

1. For the proposed case use a leading `PROOF` targeting provisional `0x81a3`,
   zero flags, value and state limit. `pk = PK.seed || PK.root` (18 bytes each),
   `key = keccak256(pk)`. Wire data is `key || zero32 || pk || signature`.
   The zero word selects the canonical hash. An explicit nonzero message is
   a different claim, not automatic authorization of the transaction.
2. In a copy replace **every** proof frame's data with the RLP list
   `[original first 64 bytes, unsigned proof byte length]`. Preserve the zero
   word here. Our length is `36 + 5646 = 5682`, not the signature length or
   total data length. Preserve all other data, fields and order.
3. `H = Keccak256(0x06 || RLP([chain_id, nonce_keys, nonce, sender, frames,
   fees, blob_versioned_hashes]))` on that copy. `nonce_keys = []`; each frame
   is `[mode, flags, target, [execution, state], value, data]`; fees are
   `[max_fee, max_priority_fee_per_gas]`. Use Ethereum Keccak, not SHA3-256.
4. Resolve the sentinel **after** hashing. Verifier input is
   `key || H || pk || signature` (5,746 bytes). Check the key hash and verify
   **`H || 0x00000000`** (36 bytes). This suffix comes from the draft, not
   scheme framing. No extra prefix, rehash or witness-binding transaction ID.
   The scheme applies its own context internally.
5. Account code must require `HASCLAIM(0x81a3, stored_key, TXPARAM(0x08))`
   before granting the intended approval. A valid proof alone neither selects
   the owner nor pays fees. The transition checks chain ID and sender nonce;
   execution approval advances the nonce. The device's standard-profile
   340,000-attempt budget is not replay protection.

## Decisions required before implementation

- Confirm this draft snapshot or supply another verifier and its byte contract.
  Choose fork rules, chain ID, genesis/prestate and supported account lifecycle.
  No mainnet, devnet deployment or EOA support is assumed.
- Pin sender, account runtime code hash, owner-key storage and initialization,
  payer, approval scopes, permitted frame sequence, fees and target semantics.
  Decide whether to exclude sponsorship, deployment, blobs and multiple proofs.
- Specify trusted rendering and confirmation of chain, sender, nonce, each
  recipient, value, decoded action, limits and fee exposure. Determine how
  account state and contract semantics are authenticated. Reject unsupported
  intent, opaque host summaries and changes between display and release.

## Checks

Run offline from the signer root with sibling Git object stores `lean-sphincs`,
`geth` and `execution-specs` containing the pins. No external Python packages
are needed for these checks.

```sh
set -eu
(cd refs/lean-sphincs && sha256sum -c SHA256SUMS)
git -C ../lean-sphincs diff --exit-code "$(cat refs/lean-sphincs/PIN)" \
  e03316dff00781c6e11a9ddaba15d3f6b63a87d5 -- formal/Scheme/Spec.lean
PYTHONPATH=refs/lean-sphincs/evm python3 -B - <<'PY'
import json, subprocess, sphincs
def read(repo, revision, path):
    return json.loads(subprocess.check_output(['git', '-C', '../'+repo, 'show', revision+':'+path]))
for prefix, count in [('', 4), ('fail-', 11)]:
    rows = read('geth', '320820f4a90507cf040d17fa90af9dca2dee1c96',
                'core/vm/testdata/precompiles/'+prefix+'leanSphincsVerify.json')
    assert len(rows) == count
    for row in rows:
        data = bytes.fromhex(row['Input'])
        pk, msg, sig = data[64:100], data[32:64], data[100:]
        valid = (len(data) == 5746 and data[:32] == sphincs.keccak256(pk)
                 and sphincs.verify(pk, msg+bytes(4), sig))
        assert valid == (not prefix), row['Name']
        if valid:
            assert not sphincs.verify(pk, bytes(4)+msg, sig)
base, empty, *mixed = read('execution-specs', '58842f9bea939c4cd08236e688b3b97b0c11752b',
    'tests/bogota/eip8141_frame_transactions/transaction_hash_vectors.json')
assert base['name'] == 'no-proofs'
assert sphincs.keccak256(bytes.fromhex(base['rawTransaction'][2:])).hex() == base['sigHash'][2:]
assert len({item['sigHash'] for item in mixed}) == 1
assert len({item['txHash'] for item in mixed}) == 3
PY
```

Observed: six manifest entries passed, no spec diff, four accepted and eleven
rejected claim vectors, four left-padding controls rejected. Recomputed the
no-proof hash; compared recorded mixed hashes only. These are not signed
transaction replays.

### Independent frame hash replay

Run `python3 -B scripts/check_frame_hash_vectors.py` from the signer root.
The embedded JSON matches the execution-specs pin byte-for-byte (SHA-256
`3a5360d7a05b1139e922e84ea5a9d1f4efe0c6f032a3a99df54b395c5316200d`).
All five raw transactions round-trip through RLP. The signing hash, ordered
proof digests, witness hash and transaction ID match the fixtures. All 17
hash mutations and nine malformed controls passed, including under `python3 -O`.
The synthetic signer-size case keeps the 64-byte claim and encodes the
elided length as `0x1632` (5,682). Its dummy signature is not valid. These
checks exercise hash construction only, not a transaction validity predicate.

`python3 -B scripts/test_frame_policy.py` adds six synthetic boundary tests.
They compare identical 5,746-byte payloads in proof and call frames, check
the retained 64-byte claim and encoded proof length, and vary the chain,
nonce, sender, fees, targets, value, frame order and mode. They exercise
the local hash implementation, not an independent account state transition.

### Next offline gates, not run

1. With dependencies already cached at the PR pins, run `GOPROXY=off GOTOOLCHAIN=local go test ./core/vm -run '^TestLeanSphincsVerifier$' -count=1`
   in Geth. Independently decode and re-encode all five hash vectors with
   `compute_frame_signature_hash` and `compute_frame_transaction_hash`.
   Same-length proof changes preserve `H` but change the ID; changing proof
   length or claim must change `H`.
2. In the PR #4175 Bogota state-test harness select
   `tests/bogota/eip8141_frame_transactions/test_proof_accounts.py::test_account_deploys_itself`
   with `scheme=leansphincs`, `sponsored=False`. Use its public test key and
   prestate, not a wallet. Require sender code and nonce 2 (deployment and
   approval), target `SLOT_EXECUTED = 1`. Freeze prestate, fork, raw bytes,
   elided RLP, `H`, message, key, proof, receipt and poststate with hashes.
   Compare the extracted resolved claim with Geth and the vendored oracle.
3. From identical prestate, retain the original signature and separately vary
   recipient, value, chain, nonce, payload, fees and frame order. Require changed
   `H` and rejection, recording the first failing layer. Flip a signature byte:
   unchanged `H`, failed proof. Reject wrong key, malformed length and explicit
   unrelated message at the appropriate verifier or account boundary. Replay
   the unchanged transaction against poststate: require nonce rejection and no
   second effect. Repeat for the chosen account before enabling any signer path.

## Human Spec Card

- **Sources:** pinned above. Evidence is source inspection and offline fixtures.
- **Kernel-checked, RTL-checked, silicon-checked:** no new results in this memo.
- **Trust boundary:** no transaction acceptance, informed confirmation, network
  support or firmware refinement demonstrated. The `a0..c3` KAT does not even
  end in four zero bytes. No milestone or review gate is closed.
