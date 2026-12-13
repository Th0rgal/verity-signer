#!/usr/bin/env python3
"""Check the linked squeeze blocks and refute each low-bit instruction mutation."""

import os

from validate_rv32_ack import check_source
from validate_rv32_target import DEFAULT, extract


def check_block(base, image, name, ranges):
    start = min(begin for begin, _ in ranges)
    end = max(stop for _, stop in ranges)
    if not base <= start < end <= base + len(image):
        raise ValueError(f'{name} outside sponge')
    data = image[start - base:end - base]
    source = f'''import verification.RV32{name}
open LeanKey.Machine LeanNative.RV32Leaf
set_option maxHeartbeats 3000000
def image : List UInt8 := {list(data)}
def bytesAt : Fetch := fun addr => image[(addr - {start}).toNat]?
theorem original : {name}.Code bytesAt := by decide +kernel
'''
    count = 0
    for pc, stop in ranges:
        while pc < stop:
            byte = data[pc - start]
            source += f'''theorem flip{pc} : ¬ {name}.Code
    (fun addr => if addr = {pc} then some {byte ^ 1} else bytesAt addr) := by decide +kernel
'''
            pc += 4 if byte & 3 == 3 else 2
            count += 1
        if pc != stop:
            raise ValueError(f'bad boundary in {name}')
    check_source(os.environ.copy(), source, False)
    print(f'{name}: original accepted, {count} mutations refuted', flush=True)


if __name__ == '__main__':
    digest, base, _, image = extract(DEFAULT, 'l_LeanKey_Fast_sponge', 0xba0, binding='LOCAL')
    print(f'ELF SHA256 {digest}', flush=True)
    check_block(base, image, 'SqueezeSetup', [(0x600657ea, 0x60065820)])
    check_block(base, image, 'SqueezeRead', [(0x6006583e, 0x600658d4)])
    check_block(base, image, 'SqueezeLast', [(0x600658d4, 0x600658f4)])
    check_block(base, image, 'SqueezePack', [(0x600658f4, 0x6006593a)])
    check_block(base, image, 'SqueezeTail', [(0x60065832, 0x6006583e), (0x6006593a, 0x6006594c)])
    check_block(base, image, 'SpongeReturn', [(0x60065954, 0x60065974)])
