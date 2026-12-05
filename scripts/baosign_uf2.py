#!/usr/bin/env python3
"""
Zero-Rust Baochip-1x `Bao1xV1` baremetal image signer and UF2 packer.

Implements the exact `SignatureInFlash` (768-byte SIGBLOCK_LEN at 0x6006_0000,
code entry at 0x6006_0300) + Ed25519ph developer-key signing + UF2 packing
(`BAOCHIP_1X_UF2_FAMILY = 0xa7d76373`) specified in `betrusted-io/xous-core`:
  - libs/bao1x-api/src/signatures.rs
  - libs/bao1x-api/src/pubkeys/{mod,bao1,bao2,beta,developer}.rs
  - tools/src/sign_image.rs
"""

from __future__ import annotations

import argparse
import hashlib
import pathlib
import struct

BAOCHIP_1X_UF2_FAMILY = 0xA7D76373
BAREMETAL_START = 0x60060000
SIGBLOCK_LEN = 768
UNSIGNED_LEN = 4 + 64 + 4 + 60  # _jal_instruction + signature + aad_len + aad = 132 bytes

UF2_MAGIC_START0 = 0x0A324655
UF2_MAGIC_START1 = 0x9E5D5157
UF2_MAGIC_END = 0x0AB16F30
UF2_FLAG_FAMILY_ID_PRESENT = 0x00002000

BAOCHIP_SIG_VERSION = 0x00000100
BAOCHIP_CORRECTED_VERSION = 0x01000000
FUNCTION_CODE_BAREMETAL = 6
MAGIC_YUMY_BAO3 = (0x79756D79, 0x42616F33)  # u32::from_be_bytes(*b"yumy"), *b"Bao3"

# Well-known Baochip developer Ed25519 private seed (from devkey/dev.key PKCS#8 DER:
# base64 "MC4CAQAwBQYDK2VwBCIEIKindlyNoteThisIsADevKeyDontUseForProduction")
import base64 as _b64

_DEV_PKCS8_DER = _b64.b64decode(
    "MC4CAQAwBQYDK2VwBCIEIKindlyNoteThisIsADevKeyDontUseForProduction"
)
assert _DEV_PKCS8_DER[-34:-32] == b"\x04\x20"
DEV_ED25519_SEED = _DEV_PKCS8_DER[-32:]

DEV_ED25519_PUB = bytes([
    0x1C, 0x9B, 0xEA, 0xE3, 0x2A, 0xEA, 0xC8, 0x75,
    0x07, 0xC1, 0x80, 0x94, 0x38, 0x7E, 0xFF, 0x1C,
    0x74, 0x61, 0x42, 0x82, 0xAF, 0xFD, 0x81, 0x52,
    0xD8, 0x71, 0x35, 0x2E, 0xDF, 0x3F, 0x58, 0xBB,
])


# --- Pure-Python RFC 8032 Ed25519ph (SHA-512 prehashed) signer ---

_P = 2**255 - 19
_L = 2**252 + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _P - 2, _P)) % _P
_I = pow(2, (_P - 1) // 4, _P)


def _xrecover(y: int) -> int:
    xx = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    x = pow(xx, (_P + 3) // 8, _P)
    if (x * x - xx) % _P != 0:
        x = (x * _I) % _P
    if x % 2 != 0:
        x = _P - x
    return x


_BY = 4 * pow(5, _P - 2, _P) % _P
_BX = _xrecover(_BY)
_B = (_BX, _BY, 1, (_BX * _BY) % _P)


def _ed_add(p1: tuple[int, int, int, int], p2: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (t1 * 2 * _D * t2) % _P
    d = (z1 * 2 * z2) % _P
    e = (b - a) % _P
    f = (d - c) % _P
    g = (d + c) % _P
    h = (b + a) % _P
    return (e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P


def _ed_scalarmult(pt: tuple[int, int, int, int], e: int) -> tuple[int, int, int, int]:
    res = (0, 1, 1, 0)
    cur = pt
    while e > 0:
        if e & 1:
            res = _ed_add(res, cur)
        cur = _ed_add(cur, cur)
        e >>= 1
    return res


def _encode_point(pt: tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = pow(z, _P - 2, _P)
    xp = (x * zi) % _P
    yp = (y * zi) % _P
    out = bytearray(yp.to_bytes(32, "little"))
    out[31] |= (xp & 1) << 7
    return bytes(out)


def ed25519ph_sign(seed32: bytes, message: bytes, context: bytes = b"") -> tuple[bytes, bytes]:
    """RFC 8032 §5.1.7 Ed25519ph signature matching `ed25519_dalek::DigestSigner<Sha512>`."""
    assert len(seed32) == 32 and len(context) <= 255
    prehash = hashlib.sha512(message).digest()
    dom2 = b"SigEd25519 no Ed25519 collisions" + bytes([1, len(context)]) + context

    h = hashlib.sha512(seed32).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    prefix = h[32:]
    pub = _encode_point(_ed_scalarmult(_B, a))

    r = int.from_bytes(hashlib.sha512(dom2 + prefix + prehash).digest(), "little") % _L
    r_bytes = _encode_point(_ed_scalarmult(_B, r))
    k = int.from_bytes(hashlib.sha512(dom2 + r_bytes + pub + prehash).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_bytes + s.to_bytes(32, "little"), pub


def generate_jal_x0(signed_offset: int) -> int:
    assert signed_offset % 2 == 0 and -(1 << 20) <= signed_offset <= (1 << 20) - 2
    imm = signed_offset & 0xFFFFFFFF
    imm_20 = (imm >> 20) & 1
    imm_19_12 = (imm >> 12) & 0xFF
    imm_11 = (imm >> 11) & 1
    imm_10_1 = (imm >> 1) & 0x3FF
    return (imm_20 << 31) | (imm_10_1 << 21) | (imm_11 << 20) | (imm_19_12 << 12) | 0x6F


def build_sealed_fields(code_len: int, anti_rollback: int = 1) -> bytes:
    signed_len = code_len + SIGBLOCK_LEN - UNSIGNED_LEN
    min_semver = bytes(16)
    semver = struct.pack("<HHHH8s", 0, 1, 0, 0, bytes(8))

    # Populate slot 3 with developer pubkey (slots 0..2 zeroed / skipped on dev mode)
    pubkeys_blob = bytearray(36 * 4)
    pubkeys_blob[36 * 3 : 36 * 3 + 32] = DEV_ED25519_PUB
    pubkeys_blob[36 * 3 + 32 : 36 * 3 + 36] = b"dev "

    toolchain = bytes(20)
    # Keep zeroed so the 768-byte SIGBLOCK matches both v0.10.0 (5397e1b48) and HEAD
    corrected_version = 0
    pq_enabled = 0
    pubkeys_pq_blob = bytes(36 * 4)

    sealed = struct.pack(
        "<I2I3I16s16s144s20sII144s",
        BAOCHIP_SIG_VERSION,
        MAGIC_YUMY_BAO3[0],
        MAGIC_YUMY_BAO3[1],
        signed_len,
        FUNCTION_CODE_BAREMETAL,
        anti_rollback,
        min_semver,
        semver,
        bytes(pubkeys_blob),
        toolchain,
        corrected_version,
        pq_enabled,
        pubkeys_pq_blob,
    )
    return sealed


def sign_baremetal_image(raw_bin: bytes, anti_rollback: int = 1) -> bytes:
    sealed = build_sealed_fields(len(raw_bin), anti_rollback=anti_rollback)
    padding_len = SIGBLOCK_LEN - (UNSIGNED_LEN + len(sealed))
    assert padding_len >= 0, f"SealedFields overflow: {padding_len}"

    protected = sealed + bytes(padding_len) + raw_bin
    sig, derived_pub = ed25519ph_sign(DEV_ED25519_SEED, protected)
    assert derived_pub == DEV_ED25519_PUB, "Derived dev.key pubkey mismatch!"

    jal = generate_jal_x0(SIGBLOCK_LEN)
    unsigned_hdr = struct.pack("<I64sI60s", jal, sig, 0, bytes(60))
    assert len(unsigned_hdr) == UNSIGNED_LEN
    image = unsigned_hdr + protected
    assert len(image) == SIGBLOCK_LEN + len(raw_bin)
    return image


def bin_to_uf2(blob: bytes, base_addr: int = BAREMETAL_START, family_id: int = BAOCHIP_1X_UF2_FAMILY) -> bytes:
    chunk_size = 256
    chunks = [blob[i : i + chunk_size] for i in range(0, len(blob), chunk_size)]
    nblocks = len(chunks)
    out = bytearray()
    for blockno, chunk in enumerate(chunks):
        padded = chunk + bytes(476 - len(chunk))
        block = struct.pack(
            "<8I476sI",
            UF2_MAGIC_START0,
            UF2_MAGIC_START1,
            UF2_FLAG_FAMILY_ID_PRESENT,
            base_addr + blockno * chunk_size,
            chunk_size,
            blockno,
            nblocks,
            family_id,
            padded,
            UF2_MAGIC_END,
        )
        assert len(block) == 512
        out.extend(block)
    return bytes(out)


def main() -> int:
    ap = argparse.ArgumentParser(description="Sign & pack a baremetal RV32IMAC binary into a Baochip-1x UF2")
    ap.add_argument("input_bin", type=pathlib.Path, help="Raw RV32IMAC binary linked at 0x60060300")
    ap.add_argument("-o", "--output", type=pathlib.Path, required=True, help="Output .uf2 path")
    ap.add_argument("--anti-rollback", type=int, default=1, help="Anti-rollback counter value (default: 1)")
    args = ap.parse_args()

    raw = args.input_bin.read_bytes()
    signed_img = sign_baremetal_image(raw, anti_rollback=args.anti_rollback)
    uf2 = bin_to_uf2(signed_img, base_addr=BAREMETAL_START)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(uf2)
    print(
        f"[baosign_uf2] Signed {len(raw)} B -> {len(signed_img)} B image -> "
        f"{len(uf2)} B ({len(uf2)//512} UF2 blocks) at {args.output}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
