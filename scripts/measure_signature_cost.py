"""Count reference Keccak calls for the captured public benchmark, without hardware."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from unittest.mock import patch

from scheme_kat import REFS, ROOT, load


TREE_HASH = 'b50b9e31713036e4113f2b9993f90e818f307c9e3a5e984002a943afa0e1ea8a'
SIGNATURE_HASH = '94123052ba512f6c224157847ac57f8c1753fd8217ba516b825e35ad2aa94a33'


def benchmark_key(reference, path):
    if path is None:
        return reference.keygen(bytes(range(32)), 10)
    tree = path.read_bytes()
    if sha256(tree).hexdigest() != TREE_HASH:
        raise ValueError('not the public benchmark tree')
    seed, public, prf, root = tree[:32], tree[32:50], tree[50:82], tree[82:100]
    surrogates = reference.chunks(tree[100:244], 18)
    nodes = reference.chunks(tree[244:], 18)
    levels = []
    for height in range(10, -1, -1):
        width = 1 << height
        levels.append(nodes[:width])
        nodes = nodes[width:]
    return public + root, (seed, public, prf, root, 10, levels, surrogates)


def measure(reference, operation, *args):
    permutation, sponge = reference.keccak_f, reference.sponge
    counts = Counter()
    calls = 0

    def counted_permutation(state):
        nonlocal calls
        calls += 1
        return permutation(state)

    def counted_sponge(data, suffix, length):
        before = calls
        output = sponge(data, suffix, length)
        counts[len(data)] += calls - before
        return output

    with patch.object(reference, 'keccak_f', counted_permutation), patch.object(reference, 'sponge', counted_sponge):
        result = operation(*args)
    if sum(counts.values()) != calls:
        raise ValueError('unattributed permutation calls')
    return result, {'permutations': calls, 'by_input_bytes': dict(sorted(counts.items()))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tree', type=Path, help='reuse pinned public tree.bin instead of recomputing keygen')
    args = parser.parse_args()
    source = REFS / 'evm/sphincs.py'
    sums = dict(reversed(line.split('  ', 1)) for line in (REFS / 'SHA256SUMS').read_text().splitlines() if line)
    if sha256(source.read_bytes()).hexdigest() != sums['evm/sphincs.py']:
        raise ValueError('reference implementation differs from the pin')
    reference = load('sphincs', source)
    capture = (ROOT / 'receipts/silicon/software.sig').read_bytes()
    if sha256(capture).hexdigest() != SIGNATURE_HASH:
        raise ValueError('public capture differs from the receipt')
    message = bytes(range(160, 196))
    public, key = benchmark_key(reference, args.tree)
    signature, signing = measure(reference, reference.sign, key, message)
    if signature != capture:
        raise ValueError('reference signature differs from the board capture')
    valid, verification = measure(reference, reference.verify, public, message, capture)
    if not valid or reference.verify(public, bytes(36), capture):
        raise ValueError('verification control failed')
    print(json.dumps({'capture_sha256': SIGNATURE_HASH, 'sign': signing, 'verify': verification}, indent=2))


if __name__ == '__main__':
    main()
