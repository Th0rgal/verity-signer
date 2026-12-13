"""Validate a developer image and restrict every write to the low application pages."""

from hashlib import sha256
import struct

from nacl.bindings import crypto_sign_ed25519ph_state, crypto_sign_ed25519ph_update, crypto_sign_ed25519ph_final_verify
import baosign_uf2 as bao


def records(path, expected):
    raw = path.read_bytes()
    if not raw or len(raw) > 0x20000 - 768 or sha256(raw).hexdigest() != expected:
        raise ValueError('payload size or digest mismatch')
    image = bao.sign_baremetal_image(raw, 1)
    state = crypto_sign_ed25519ph_state()
    crypto_sign_ed25519ph_update(state, image[132:])
    crypto_sign_ed25519ph_final_verify(state, image[4:68], bao.DEV_ED25519_PUB)
    if image[768:] != raw or struct.unpack_from('<III', image, 144) != (len(raw) + 636, 6, 1):
        raise ValueError('wrong signed fields')
    uf2 = bao.bin_to_uf2(image)
    count = (len(image) + 255) // 256
    if len(uf2) != count * 512:
        raise ValueError('incorrect record count')
    blocks = []
    for index in range(count):
        address = 0x60060000 + index * 256
        packet = uf2[index * 512:(index + 1) * 512]
        header = (0x0a324655, 0x9e5d5157, 0x2000, address, 256, index, count, 0xa7d76373)
        data = image[index * 256:(index + 1) * 256].ljust(476, b'\0')
        if packet != struct.pack('<8I476sI', *header, data, 0x0ab16f30):
            raise ValueError('incorrect UF2 packet')
        blocks.append((address, packet))
    print('payload', expected, 'UF2', sha256(uf2).hexdigest(), 'blocks', count, flush=True)
    return blocks
