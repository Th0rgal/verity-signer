from pathlib import Path
from random import Random
import sys

from check import ARENA, SIZE, call, machine, oracle


def fixture():
    root = Path(__file__).resolve().parents[3]
    sys.path.insert(0, str(root / 'scripts'))
    import gen_scheme_kat
    blocks = gen_scheme_kat.collect((root / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
    public, signature = [bytes.fromhex(''.join(blocks[name]['hex'])) for name in ('publicKey', 'signature')]
    message = bytes(range(0xa0, 0xc4))
    if not oracle.verify(public, message, signature):
        raise AssertionError('invalid public fixture')
    seed = public[:18]
    index, indices = oracle.digest(signature[:18], seed, public[18:], message)
    node = oracle.fors_pk_from_sig(seed, *oracle.position(index, 0), indices, signature[18:3186])
    return seed, index, node, signature


def verify(cpu, source, layer, tree, leaf, src, label):
    case = f'layer={layer} {label}'
    key = oracle.wots_pk_from_sig(source[432:450], layer, tree, leaf, source[610:628], source[src:src + 652])
    expected = bytearray(source)
    if key is None:
        expected[646] = 1
    else:
        expected[610:628] = key
    cpu.mem_write(ARENA, source)
    if call(cpu, 'l_LeanKey_Fast_verifyWotsF', ARENA, layer, tree, leaf, src) != ARENA:
        raise AssertionError(f'{case}: wrong arena pointer')
    actual = cpu.mem_read(ARENA, SIZE)
    for start, stop in [(400, 700), (762, 3100), (3132, 3200), (3888, SIZE)]:
        if actual[start:stop] != expected[start:stop]:
            offset = next(index for index in range(start, stop) if actual[index] != expected[index])
            raise AssertionError(f'{case}: arena[{offset}] = {actual[offset]}, expected {expected[offset]}')
    return key


def main():
    cpu = machine()
    rng = Random(0x574f5453)
    seed, index, node, signature = fixture()
    for layer, src in enumerate((26186, 26928, 27670)):
        tree, leaf = oracle.position(index, layer)
        arena = bytearray(rng.randbytes(SIZE))
        arena[432:450] = seed
        arena[610:628] = node
        arena[23000:28646] = signature
        args = layer, tree, leaf, src
        arena[646] = 0
        key = verify(cpu, bytes(arena), *args, 'fixture')
        if key is None:
            raise AssertionError(f'layer={layer}: fixture rejected')
        for chain in range(36):
            offset = src + 4 + 18 * chain + rng.randrange(18)
            arena[offset] ^= 1
            arena[646] = (1, 0xa5, 255)[chain % 3]
            changed = verify(cpu, bytes(arena), *args, f'changed chain {chain}')
            if changed is None or changed == key:
                raise AssertionError(f'layer={layer}: expected distinct key at chain {chain}')
            arena[offset] ^= 1
        for byte in range(4):
            arena[src + byte] ^= 1
            arena[646] = (0, 0xa5, 255, 0)[byte]
            if verify(cpu, bytes(arena), *args, f'invalid counter byte {byte}') is not None:
                raise AssertionError(f'layer={layer}: counter mutation still valid')
            arena[src + byte] ^= 1
        start = src + 652
        path = oracle.chunks(bytes(arena[start:start + 18 * oracle.LAYERS[layer]]), 18)
        node = oracle.climb(key, leaf, path, oracle.tree_node(seed, layer, tree))
    print('PASS RV32IMAC verifyWotsF: 3 public fixture layers, 108 changed chains, 12 invalid counters, '
          'Python wots_pk_from_sig, status, frame and return')


if __name__ == '__main__':
    main()
