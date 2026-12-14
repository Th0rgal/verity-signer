#!/usr/bin/env python3
"""Offline hash regression only, not a transaction validator or signer.

Run: python3 -B scripts/check_frame_hash_vectors.py
Fixtures: ethereum/execution-specs PR #4175, commit
58842f9bea939c4cd08236e688b3b97b0c11752b, verbatim from
tests/bogota/eip8141_frame_transactions/transaction_hash_vectors.json.
See src/ethereum/forks/bogota/transactions/frame_transaction.py at that pin.
Only the Keccak primitive comes from the vendored scheme reference.
"""

import hashlib
import json
import runpy
import sys
from copy import deepcopy
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
FRAME_TYPE = b"\x06"
PROOF = b"\x03"
CLAIM_SIZE = 64
VECTOR_SHA256 = "3a5360d7a05b1139e922e84ea5a9d1f4efe0c6f032a3a99df54b395c5316200d"
REFERENCE_SHA256 = "fb4c8d2cb0f3e3ec741e907b50fa66de564bebc3104889948d21453da8ed89e4"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def load_keccak():
    path = ROOT / "refs/lean-sphincs/evm/sphincs.py"
    require(hashlib.sha256(path.read_bytes()).hexdigest() == REFERENCE_SHA256,
            "vendored Keccak reference digest mismatch")
    return runpy.run_path(str(path))["keccak256"]


def uint(value):
    return value.to_bytes((value.bit_length() + 7) // 8, "big")


def encode(item):
    if isinstance(item, list):
        payload = b"".join(map(encode, item))
        base = 0xc0
    else:
        if len(item) == 1 and item[0] < 0x80:
            return item
        payload = item
        base = 0x80
    if len(payload) < 56:
        return bytes([base + len(payload)]) + payload
    size = uint(len(payload))
    return bytes([base + 55 + len(size)]) + size + payload


def decode(raw, offset, limit):
    require(offset < limit, "missing RLP item")
    tag = raw[offset]
    offset += 1
    if tag < 0x80:
        return bytes([tag]), offset
    length = tag - (0xc0 if tag >= 0xc0 else 0x80)
    if length > 55:
        start = offset + length - 55
        require(start <= limit, "truncated RLP length")
        length = int.from_bytes(raw[offset:start], "big")
        offset = start
    end = offset + length
    require(end <= limit, "truncated RLP payload")
    if tag < 0xc0:
        return raw[offset:end], end
    items = []
    while offset < end:
        child, offset = decode(raw, offset, end)
        items.append(child)
    return items, end


def decode_transaction(raw):
    require(raw.startswith(FRAME_TYPE), "wrong transaction type")
    tx, end = decode(raw, 1, len(raw))
    require(end == len(raw) and FRAME_TYPE + encode(tx) == raw,
            "noncanonical RLP or trailing bytes")
    require(isinstance(tx, list) and len(tx) == 7 and isinstance(tx[4], list),
            "unexpected transaction shape")
    return tx


class Hashes(NamedTuple):
    preimage: bytes
    signature: bytes
    digests: list
    witness: bytes
    transaction: bytes


def hashes(tx, keccak):
    elided = deepcopy(tx)
    digests = []
    for frame in elided[4]:
        mode, flags, target, limits, value, data = frame
        if mode == PROOF:
            require(isinstance(data, bytes) and len(data) >= CLAIM_SIZE, "short proof claim")
            proof = data[CLAIM_SIZE:]
            frame[5] = [data[:CLAIM_SIZE], uint(len(proof))]
            digests.append(keccak(proof))
    preimage = FRAME_TYPE + encode(elided)
    signature = keccak(preimage)
    witness = keccak(b"".join(digests))
    transaction = keccak(FRAME_TYPE + encode([signature, witness]))
    return Hashes(preimage, signature, digests, witness, transaction)


def unhex(value):
    require(value.startswith("0x"), "missing hex prefix")
    return bytes.fromhex(value[2:])


def check_vector(row, keccak):
    name = row["name"]
    tx = decode_transaction(unhex(row["rawTransaction"]))
    result = hashes(tx, keccak)
    for field, actual in [("sigHash", result.signature), ("witnessHash", result.witness),
                          ("txHash", result.transaction)]:
        require(actual == unhex(row[field]), f"{name}: {field} mismatch")
    require(result.digests == list(map(unhex, row["proofDigests"])),
            f"{name}: ordered proof digests mismatch")
    if "partial" in row:
        partial = row["partial"]
        require(unhex(partial["signingPreimage"]) == result.preimage, f"{name}: preimage")
        digests = [unhex(item["digest"]) if "digest" in item else keccak(unhex(item["proof"]))
                   for item in partial["proofInputs"]]
        require(digests == result.digests, f"{name}: partial proof inputs")
    print(f"PASS {name}: RLP, sigHash, proofDigests, witnessHash, txHash")
    return tx, result


def check_mutations(tx, original, keccak):
    cases = []

    def replace(label, path, value, signed=True, witnessed=False):
        changed = deepcopy(tx)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        parent[path[-1]] = value
        cases.append((label, changed, signed, witnessed))

    frames = tx[4]
    replace("chain", [0], uint(2))
    replace("nonce", [2], uint(8))
    replace("sender", [3], bytes.fromhex("44" * 20))
    replace("recipient", [4, 3, 2], bytes.fromhex("55" * 20))
    replace("value", [4, 3, 4], uint(1))
    replace("payload", [4, 3, 5], frames[3][5] + b"\x00")
    replace("fee", [5, 0], uint(10**18 + 1))
    replace("execution order", [4], frames[:2] + frames[2:][::-1])
    replace("proof order", [4], frames[:2][::-1] + frames[2:], witnessed=True)
    for index in (0, 1):
        data = frames[index][5]
        path = [4, index, 5]
        replace(f"proof {index} bytes", path, data[:-1] + bytes([data[-1] ^ 1]),
                signed=False, witnessed=True)
        replace(f"proof {index} length", path, data + b"\x00", witnessed=True)
        for offset in (0, 63):
            flipped = data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]
            replace(f"claim {index} byte {offset}", path, flipped)

    for label, changed, signed, witnessed in cases:
        result = hashes(decode_transaction(FRAME_TYPE + encode(changed)), keccak)
        require((result.preimage != original.preimage) == signed, f"{label}: preimage")
        require((result.signature != original.signature) == signed, f"{label}: sigHash")
        require((result.witness != original.witness) == witnessed, f"{label}: witnessHash")
        require(result.transaction != original.transaction, f"{label}: txHash")
    print(f"PASS {len(cases)} hash mutations (not transaction acceptance tests)")


def check_rejections(tx, keccak):
    raw = FRAME_TYPE + encode(tx)
    malformed = {
        'wrong type': b'\x02' + raw[1:],
        'missing payload': FRAME_TYPE,
        'truncated length': FRAME_TYPE + b'\xf9\x01',
        'truncated payload': raw[:-1],
        'trailing data': raw + b'\x00',
        'wrong field count': FRAME_TYPE + encode(tx[:-1]),
    }
    payload = b'\x81\x01' + b''.join(map(encode, tx[1:]))
    size = uint(len(payload))
    malformed['noncanonical chain byte'] = FRAME_TYPE + bytes([0xf7 + len(size)]) + size + payload
    for label, data in [('short claim', bytes(63)), ('list claim', [bytes(64)])]:
        changed = deepcopy(tx)
        changed[4][0][5] = data
        malformed[label] = FRAME_TYPE + encode(changed)
    for label, candidate in malformed.items():
        try:
            hashes(decode_transaction(candidate), keccak)
        except ValueError:
            continue
        raise ValueError(f'accepted malformed fixture: {label}')
    print(f'PASS {len(malformed)} malformed input controls')


def check_signer_size(tx, keccak):
    candidate = deepcopy(tx)
    proof = candidate[4][0]
    proof[2] = bytes.fromhex('00' * 18 + '81a3')
    key = bytes(range(36))
    claim = keccak(key) + bytes(32)
    proof[5] = claim + key + bytes(5646)
    result = hashes(decode_transaction(FRAME_TYPE + encode(candidate)), keccak)
    elided = decode_transaction(result.preimage)
    require(elided[4][0][5] == [claim, b'\x16\x32'], 'expected 5682-byte proof length')
    proof[5] = proof[5][:-1] + b'\x01'
    flipped = hashes(candidate, keccak)
    require(flipped.signature == result.signature and flipped.transaction != result.transaction,
            'signer-size witness replacement')
    print('PASS synthetic 36 + 5646 byte proof elision (not a valid signature)')


def main():
    require(hashlib.sha256(VECTORS).hexdigest() == VECTOR_SHA256, "fixture digest mismatch")
    keccak = load_keccak()
    results = {row["name"]: check_vector(row, keccak) for row in json.loads(VECTORS)}
    mixed = [results[name][1] for name in ("mixed", "replace-sighash-proof", "replace-explicit-proof")]
    require(len({result.preimage for result in mixed}) == 1, "replacement changed preimage")
    require(len({result.transaction for result in mixed}) == 3, "replacement preserved txHash")
    check_mutations(*results["mixed"], keccak)
    check_rejections(results['mixed'][0], keccak)
    check_signer_size(results['mixed'][0], keccak)


VECTORS = b'''\
[
  {
    "name": "no-proofs",
    "rawTransaction": "0x06f85b01c007941111111111111111111111111111111111111111f2cf010380c58301388080808412345678e10280943333333333333333333333333333333333333333c48275308080830080ffce880de0b6b3a7640000843b9aca00c0",
    "sigHash": "0xafa279cff409f933fc1c7551c08bf7ec5f7cc35124f6d8ac62ccb7aa8578aa8d",
    "proofDigests": [],
    "witnessHash": "0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
    "txHash": "0x4a9d8f6d79d68cce3718e08df2317e39e5422098d54fbd4faa4fa37102d415a0"
  },
  {
    "name": "empty-proof",
    "rawTransaction": "0x06f8bd01c007941111111111111111111111111111111111111111f893f85f0380942222222222222222222222222222222222222222c4821f408080b84000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000cf010380c58301388080808412345678e10280943333333333333333333333333333333333333333c48275308080830080ffce880de0b6b3a7640000843b9aca00c0",
    "sigHash": "0x4204634a76c3462cbf6e5f52c6dc7136f0ee942c0df47a21d669eb4827a1bca4",
    "proofDigests": [
      "0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    ],
    "witnessHash": "0x10ca3eff73ebec87d2394fc58560afeab86dac7a21f5e402ea0a55e5c8a6758f",
    "txHash": "0x0a120eec750116dcba2c8c001d20ea388199c761339319ae48f17847923ed974"
  },
  {
    "name": "mixed",
    "rawTransaction": "0x06f9014301c007941111111111111111111111111111111111111111f8f8f8610380942222222222222222222222222222222222222222c4821f408080b842000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000001f8610380942222222222222222222222222222222222222222c4821f408080b842000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000030002cf010380c58301388080808412345678e10280943333333333333333333333333333333333333333c48275308080830080ffce880de0b6b3a7640000843b9aca00e1a0010657f37554c781402a22917dee2f75def7ab966d7b770905398eba3c444014",
    "sigHash": "0x0359a55e5b1a9adf3d23ce51ddbcb28730d019f2baf784adc420c0f634871cd6",
    "proofDigests": [
      "0x49d03a195e239b52779866b33024210fc7dc66e9c2998975c0aa45c1702549d5",
      "0x3f36a6d26b0e24b34ebff24e48cf83e846d3c7e6f8fc24b4c3536e4be3fe6e5b"
    ],
    "witnessHash": "0xef7e3d8196c47f96bce16b7384851b2f72df40e2ef39c1e3f778bc1e4e3dc9b2",
    "txHash": "0x917901eaab808f576364c038681fc7b3ce5e222611c6e93ba8156b2dafb89095",
    "partial": {
      "signingPreimage": "0x06f9014501c007941111111111111111111111111111111111111111f8faf8620380942222222222222222222222222222222222222222c4821f408080f843b8400000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000002f8620380942222222222222222222222222222222222222222c4821f408080f843b8400000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000302cf010380c58301388080808412345678e10280943333333333333333333333333333333333333333c48275308080830080ffce880de0b6b3a7640000843b9aca00e1a0010657f37554c781402a22917dee2f75def7ab966d7b770905398eba3c444014",
      "proofInputs": [
        {
          "digest": "0x49d03a195e239b52779866b33024210fc7dc66e9c2998975c0aa45c1702549d5"
        },
        {
          "proof": "0x0002"
        }
      ]
    }
  },
  {
    "name": "replace-sighash-proof",
    "rawTransaction": "0x06f9014301c007941111111111111111111111111111111111111111f8f8f8610380942222222222222222222222222222222222222222c4821f408080b842000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000002f8610380942222222222222222222222222222222222222222c4821f408080b842000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000030002cf010380c58301388080808412345678e10280943333333333333333333333333333333333333333c48275308080830080ffce880de0b6b3a7640000843b9aca00e1a0010657f37554c781402a22917dee2f75def7ab966d7b770905398eba3c444014",
    "sigHash": "0x0359a55e5b1a9adf3d23ce51ddbcb28730d019f2baf784adc420c0f634871cd6",
    "proofDigests": [
      "0x3f36a6d26b0e24b34ebff24e48cf83e846d3c7e6f8fc24b4c3536e4be3fe6e5b",
      "0x3f36a6d26b0e24b34ebff24e48cf83e846d3c7e6f8fc24b4c3536e4be3fe6e5b"
    ],
    "witnessHash": "0x529e2c9a8c1a79af4f9a0896205a1504eecab91a5702bfe38a49c75495658272",
    "txHash": "0x827665a287b0f8b41bd0627f4900f6fa63d77fecc6b450773d9208221001aef6"
  },
  {
    "name": "replace-explicit-proof",
    "rawTransaction": "0x06f9014301c007941111111111111111111111111111111111111111f8f8f8610380942222222222222222222222222222222222222222c4821f408080b842000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000001f8610380942222222222222222222222222222222222222222c4821f408080b842000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000030001cf010380c58301388080808412345678e10280943333333333333333333333333333333333333333c48275308080830080ffce880de0b6b3a7640000843b9aca00e1a0010657f37554c781402a22917dee2f75def7ab966d7b770905398eba3c444014",
    "sigHash": "0x0359a55e5b1a9adf3d23ce51ddbcb28730d019f2baf784adc420c0f634871cd6",
    "proofDigests": [
      "0x49d03a195e239b52779866b33024210fc7dc66e9c2998975c0aa45c1702549d5",
      "0x49d03a195e239b52779866b33024210fc7dc66e9c2998975c0aa45c1702549d5"
    ],
    "witnessHash": "0xbaffc1e6f31bbe4c1f834a7777eaecaa1b8006fd6618056a95b7b9f2cab43773",
    "txHash": "0xf757c8496517b98f9f179b953c0294f0ac24655095317a5c5c7a7728eb9372f0"
  }
]
'''


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(f"FAIL: {error}")
