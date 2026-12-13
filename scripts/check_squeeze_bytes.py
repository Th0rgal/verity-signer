#!/usr/bin/env python3
"""Check linked blocks and refute each low-bit instruction mutation."""

import os

from validate_rv32_ack import check_source
from validate_rv32_target import DEFAULT, extract


def check_block(base, image, name, ranges, predicate='Code', *, include_until=0, arguments=None):
    start = min(begin for begin, _ in ranges)
    end = max(include_until, max(stop for _, stop in ranges))
    if not base <= start < end <= base + len(image):
        raise ValueError(f'{name} outside symbol')
    data = image[start - base:end - base]
    blocks = {'LeafCopy': (32, 32), 'LeafPublicCopy': (40, 32), 'WholeRead': (8, None),
              'ParentCopy': (36, 32), 'WotsLoad': (9, 40), 'WotsPointers': (7, 38),
              'WotsBackSlots': (9, 34), 'WotsBackRegs': (7, 32), 'WotsGuard': (12, None)}
    indexed, stride = blocks.get(name, (None, None)) if predicate == 'Code' else (None, None)
    claim = f'∀ index : Fin {indexed}, {name}.Code bytesAt index' if indexed else f'{name}.{predicate} bytesAt'
    if arguments is not None and (len(arguments) != len(ranges) or indexed):
        raise ValueError(f'bad site arguments for {name}')
    source = f'''import verification.RV32{name}
open LeanKey.Machine LeanNative.RV32Leaf
set_option maxHeartbeats 3000000
def image : List (List UInt8) := {[list(data[i:i+32]) for i in range(0, len(data), 32)]}
def bytesAt : Fetch := fun addr =>
  let index := (addr - {start}).toNat
  (image[index / 32]?).bind (fun chunk => chunk[index % 32]?)
'''
    if arguments is None:
        source += f'theorem original : {claim} := by decide +kernel\n'
    else:
        for site, args in enumerate(arguments):
            source += f'theorem original{site} : {claim} {args} := by decide +kernel\n'
    count = 0
    for block, (pc, stop) in enumerate(ranges):
        while pc < stop:
            byte = data[pc - start]
            index = min((pc - start) // stride, indexed - 1) if stride else block
            suffix = f' {index}' if indexed else ''
            if arguments is not None:
                suffix = f' {arguments[block]}'
            source += f'''theorem flip{pc} : ¬ {name}.{predicate}
    (fun addr => if addr = {pc} then some {byte ^ 1} else bytesAt addr){suffix} := by decide +kernel
'''
            pc += 4 if byte & 3 == 3 else 2
            count += 1
        if pc != stop:
            raise ValueError(f'bad boundary in {name}')
    check_source(os.environ.copy(), source, False)
    print(f'{name}.{predicate}: original accepted, {count} mutations refuted', flush=True)


def check_extension(base, image):
    check_block(base, image, 'ExtendCall', [(0x60070e06, 0x60070e1a)], 'AddressCode')
    check_block(base, image, 'ExtendCall', [(pc, pc + 32) for pc in range(0x60070e1a, 0x6007121a, 32)],
                'ByteCode', arguments=range(32))
    check_block(base, image, 'ExtendCall', [(0x6007121a, 0x60071238)], 'SpongeCode')
    pc = 0x60071238
    for index in range(8):
        check_block(base, image, 'ExtendRound', [(pc, pc + 20)], 'AddrCode', arguments=[index])
        pc += 20
        ranges, arguments = [], []
        for side in ('false', 'true'):
            for pos in range(18):
                end = pc + (36 if index == 0 and side == 'true' and pos == 0 else 32)
                ranges.append((pc, end))
                arguments.append(f'{index} {side} {pos}')
                pc = end
        check_block(base, image, 'ExtendPairs', ranges, arguments=arguments)
        check_block(base, image, 'ExtendRound', [(pc, pc + 26)], 'HashCode', arguments=[index])
        pc += 26
    if pc != 0x600737ac:
        raise ValueError('bad extension end')
    check_block(base, image, 'ExtendExit', [(pc, 0x60073a08)])


if __name__ == '__main__':
    digest, base, _, image = extract(DEFAULT, 'l_LeanKey_Fast_sponge', 0xba0, binding='LOCAL')
    print(f'ELF SHA256 {digest}', flush=True)
    xor_digest, xor_pc, _, xor_image = extract(DEFAULT, 'l_LeanKey_Fast_xorLanes', 0xce8, binding='LOCAL')
    if xor_digest != digest:
        raise ValueError('ELF changed during xorLanes extraction')
    reads = [0x600642d0, 0x60064560, 0x60064308, 0x6006459a, 0x60064342, 0x600645d6, 0x6006460a, 0x6006465c]
    check_block(xor_pc, xor_image, 'WholeRead', [(pc, pc + 36) for pc in reads])
    check_block(xor_pc, xor_image, 'WholeHead', [(0x600642cc, 0x600642d0)])
    check_block(xor_pc, xor_image, 'WholeEarly', [
        (0x600642f4, 0x600642fc), (0x60064584, 0x6006458e), (0x6006432c, 0x60064336),
        (0x600645be, 0x600645c8), (0x60064366, 0x60064368)])
    check_block(xor_pc, xor_image, 'WholeLate', [
        (0x600645ca, 0x600645d6), (0x600645fa, 0x600645fc), (0x600645fe, 0x6006460a),
        (0x6006462e, 0x60064630), (0x60064632, 0x6006465c)], include_until=0x60064680)
    check_block(xor_pc, xor_image, 'WholeXor', [(0x60064680, 0x60064684)])
    check_block(xor_pc, xor_image, 'FullFirst', [
        (0x60064ad4, 0x60064b08), (0x60064caa, 0x60064cda), (0x60064b12, 0x60064b44)])
    check_block(xor_pc, xor_image, 'FullLast', [
        (0x60064ce4, 0x60064d12), (0x60064b4e, 0x60064b7e), (0x60064d1e, 0x60064d4c),
        (0x60064b8a, 0x60064bb0)])
    check_block(xor_pc, xor_image, 'FullPack', [(0x60064d4e, 0x60064da4), (0x60064dac, 0x60064db2)])
    check_block(base, image, 'WholeResume', [(0x600657ae, 0x600657b8)], 'RoundsCode')
    check_block(base, image, 'WholeResume', [(0x600657b8, 0x600657ca)], 'BackCode')
    check_block(base, image, 'WholeResume', [(0x600657ca, 0x600657e0)], 'FinalCode')
    check_block(base, image, 'WholeCall', [(0x6006577a, 0x60065796)])
    check_block(base, image, 'WholeCall', [(0x60065796, 0x600657ae)], 'Invoke')
    check_block(base, image, 'SqueezeSetup', [(0x600657ea, 0x60065820)])
    check_block(base, image, 'SqueezeRead', [(0x6006583e, 0x600658d4)])
    check_block(base, image, 'SqueezeLast', [(0x600658d4, 0x600658f4)])
    check_block(base, image, 'SqueezePack', [(0x600658f4, 0x6006593a)])
    check_block(base, image, 'SqueezeTail', [(0x60065832, 0x6006583e), (0x6006593a, 0x6006594c)])
    check_block(base, image, 'SqueezeCycle', [(0x60065820, 0x6006582c), (0x6006594c, 0x60065952)])
    check_block(base, image, 'SqueezeCycle', [(0x6006582c, 0x6006583e)], 'ResumeCode')
    check_block(base, image, 'SqueezeCycle', [(0x60065952, 0x60065954)], 'MoveCode')
    check_block(base, image, 'SpongeReturn', [(0x60065954, 0x60065974)])
    key_digest, base, _, image = extract(DEFAULT, 'l_LeanKey_Fast_keygenF', 0x31da)
    if key_digest != digest:
        raise ValueError('ELF changed during keygen extraction')
    check_block(base, image, 'LeavesCall', [(0x60070dd8, 0x60070df0)])
    check_block(base, image, 'LevelsCall', [(0x60070df0, 0x60070e06)])
    check_extension(base, image)
    levels_digest, base, _, image = extract(DEFAULT, 'l_LeanKey_Fast_levelsF', 0x858, binding='LOCAL')
    if levels_digest != digest:
        raise ValueError('ELF changed during levels extraction')
    check_block(base, image, 'LevelsFrame', [(0x600695ca, 0x600695f4)])
    check_block(base, image, 'LevelsSetup', [(0x600695f4, 0x60069612)])
    check_block(base, image, 'LevelsBack', [(0x60069612, 0x60069624)])
    check_block(base, image, 'LevelsAddressCall', [(0x60069624, 0x6006963e)])
    check_block(base, image, 'ParentSetup', [(0x6006963e, 0x60069664)])
    check_block(base, image, 'ParentBack', [(0x60069676, 0x60069686)])
    check_block(base, image, 'ParentIndex', [(0x60069686, 0x600696ea)])
    check_block(base, image, 'ParentCopy', [(0x600696f8, 0x60069b6c)])
    check_block(base, image, 'ParentHash', [(0x60069b6c, 0x60069b8c)])
    check_block(base, image, 'ParentHash', [(0x60069b8c, 0x60069b90)], 'BackCode')
    check_block(base, image, 'RootCopy', [(0x60069b90, 0x60069ba4), (0x60069bb8, 0x60069e02)])
    check_block(base, image, 'LevelsPop', [(0x60069e02, 0x60069e20)])
    leaf_digest, base, _, image = extract(DEFAULT, 'l_LeanKey_Fast_leavesF', 0xa18, binding='LOCAL')
    if leaf_digest != digest:
        raise ValueError('ELF changed during leaves extraction')
    check_block(base, image, 'LeavesFrame', [(0x60069e22, 0x60069e42), (0x6006a838, 0x6006a83a)])
    check_block(base, image, 'LeavesSetup', [(0x60069e42, 0x60069e76)])
    check_block(base, image, 'LeavesSetup', [(0x60069e92, 0x60069ea6)], 'CallCode')
    check_block(base, image, 'LeafCopy', [(0x60069ea6, 0x6006a2a6)])
    check_block(base, image, 'LeafCalls', [(0x6006a2a6, 0x6006a2c0)], 'SeedSponge.Code')
    check_block(base, image, 'LeafCalls', [(0x6006a2c0, 0x6006a2d4)], 'SecondAddress.Code')
    check_block(base, image, 'LeafCalls', [(0x6006a2d4, 0x6006a2e2)], 'WotsChains.Code')
    check_block(base, image, 'LeafCalls', [(0x6006a2e2, 0x6006a2f6)], 'ThirdAddress.Code')
    check_block(base, image, 'LeafPublicCopy', [(0x6006a2f6, 0x6006a7fa)])
    check_block(base, image, 'LeafHashCall', [(0x6006a7fa, 0x6006a814)])
    check_block(base, image, 'LeavesBack', [(0x6006a814, 0x6006a81c)])
    check_block(base, image, 'LeavesPop', [(0x6006a81c, 0x6006a83a)])
    wots_digest, base, _, image = extract(DEFAULT, 'l_LeanKey_Fast_wotsChains', 0xd1c, binding='LOCAL')
    if wots_digest != digest:
        raise ValueError('ELF changed during wotsChains extraction')
    check_block(base, image, 'WotsFrame', [(0x600660ce, 0x600660f4)])
    check_block(base, image, 'WotsMode', [(0x600660f4, 0x60066112), (0x6006612e, 0x60066136)])
    check_block(base, image, 'WotsIndex', [(0x6006614a, 0x6006619e)])
    check_block(base, image, 'WotsHead', [(0x6006619e, 0x600661bc)])
    check_block(base, image, 'WotsHead', [(0x600661bc, 0x600661c0)], 'SaveCode')
    check_block(base, image, 'WotsLoad', [(0x600661c0, 0x60066328)])
    check_block(base, image, 'WotsPointers', [(0x60066328, 0x60066432)])
    check_block(base, image, 'WotsPointers', [(0x60066432, 0x60066458)], 'FinalCode')
    check_block(base, image, 'WotsInvoke', [(0x60066458, 0x6006646e)])
    check_block(base, image, 'WotsBackHead', [(0x6006646e, 0x6006649a)])
    check_block(base, image, 'WotsBackSlots', [(0x6006649a, 0x600665cc)])
    check_block(base, image, 'WotsBackRegs', [(0x600665cc, 0x600666ac)])
    check_block(base, image, 'WotsBackRegs', [(0x600666ac, 0x600666d8)], 'LastCode')
    check_block(base, image, 'WotsExit', [(0x600666d8, 0x600666f8)], 'ReturnCode')
    check_block(base, image, 'WotsNext', [(0x600666f8, 0x60066710)], 'SetupCode')
    check_block(base, image, 'WotsExit', [(0x60066718, 0x60066726)])
    check_block(base, image, 'WotsNext', [(0x60066726, 0x6006672a), (0x60066752, 0x60066756),
                                         (0x60066758, 0x600667b0)])
    check_block(base, image, 'WotsGuardHead', [(0x600667b0, 0x600667e0)])
    guards = [0x600667e0 + 42 * index - (2 if index > 6 else 0) for index in range(13)]
    check_block(base, image, 'WotsGuard', list(zip(guards, guards[1:])))
    check_block(base, image, 'WotsGuardTail', [(0x600669d6, 0x60066a9e)])
    check_block(base, image, 'WotsInvoke', [(0x60066a9e, 0x60066ab4)], 'NextCode')
    stores = [(0x60066ab4, 0x60066afa), (0x60066b08, 0x60066b10)]
    for index in range(15):
        start = 0x60066b10 + 46 * index
        stores.extend([(start, start + 32), (start + 42, start + 46)])
    stores.append((0x60066dc2, 0x60066de8))
    check_block(base, image, 'WotsPut', stores)
    chain_digest, base, _, image = extract(DEFAULT, 'l_LeanKey_Fast_chainF___redArg', 0xf6)
    if chain_digest != digest:
        raise ValueError('ELF changed during chainF extraction')
    check_block(base, image, 'ChainFrame', [(0x60065976, 0x60065990)])
    check_block(base, image, 'ChainSetup', [(0x60065990, 0x600659c6)])
    check_block(base, image, 'ChainWord', [(0x600659c6, 0x60065a22)])
    check_block(base, image, 'ChainCall', [(0x60065a22, 0x60065a38)])
    check_block(base, image, 'ChainCall', [(0x60065a38, 0x60065a40)], 'BackCode')
    check_block(base, image, 'ChainFrame', [(0x60065a40, 0x60065a5e)], 'ReturnCode')
