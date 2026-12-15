"""Unicorn RV32IMAC verification & C-accelerated SCE simulator for sce-fast-probe.

Run: python3 -B plugins/bao1x/offline/test_sce_fast.py
"""

from __future__ import annotations

import ctypes as ct
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
VENV_SITE = ROOT.parent / "leankey/plugins/bao1x/build/venv/lib/python3.12/site-packages"
if VENV_SITE.is_dir() and str(VENV_SITE) not in sys.path:
    sys.path.append(str(VENV_SITE))

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_HOOK_CODE, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE
from unicorn.riscv_const import UC_RISCV_REG_A0, UC_RISCV_REG_PC, UC_RISCV_REG_RA, UC_RISCV_REG_SP
from unicorn.unicorn_py3.unicorn import uclib, uc_hook_h

TREE_SHA256 = "b50b9e31713036e4113f2b9993f90e818f307c9e3a5e984002a943afa0e1ea8a"
SIG_SHA256 = "94123052ba512f6c224157847ac57f8c1753fd8217ba516b825e35ad2aa94a33"
STOP = 0x60050000
SRAM = 0x61000000
STACK = SRAM + 0x1fff00
MSG_ADDR = 0x40020400
HOUT_ADDR = 0x40020600
GLOBAL_ADDR = 0x40028000
HASH_ADDR = 0x4002b000
HCLKGR_ADDR = 0x40040064

HOOK_C = r"""
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef int (*uc_mem_fn)(void *, uint64_t, void *, size_t);
typedef int (*uc_mem_wfn)(void *, uint64_t, const void *, size_t);

typedef struct {
    void *uch;
    uc_mem_fn mem_read;
    uc_mem_wfn mem_write;
    uint64_t insn_count;
    uint64_t msg_words_written;
    uint64_t hout_words_read;
    uint64_t csr_writes;
    uint64_t csr_reads;
    uint64_t starts;
    uint32_t flags;
    uint32_t clobber_msg33;
    uint32_t inject_error;
    uint32_t retain_msg;
    uint32_t count_insns;
    uint32_t msg[50];
    uint32_t hout[50];
} SceSim;

static inline uint64_t rotl64(uint64_t x, unsigned n) {
    return n ? ((x << n) | (x >> (64 - n))) : x;
}

static void keccak_f1600(uint64_t s[25]) {
    static const uint64_t rc[24] = {
        0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
        0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
        0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
        0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
        0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
        0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
    };
    static const unsigned rho[24] = {
        1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
    };
    static const unsigned pi[24] = {
        10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
    };
    for (unsigned r = 0; r < 24; ++r) {
        uint64_t c[5], d[5], t;
        for (unsigned x = 0; x < 5; ++x)
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        for (unsigned x = 0; x < 5; ++x) {
            d[x] = c[(x + 4) % 5] ^ rotl64(c[(x + 1) % 5], 1);
            for (unsigned y = 0; y < 25; y += 5)
                s[y + x] ^= d[x];
        }
        t = s[1];
        for (unsigned i = 0; i < 24; ++i) {
            unsigned j = pi[i];
            uint64_t tmp = s[j];
            s[j] = rotl64(t, rho[i]);
            t = tmp;
        }
        for (unsigned y = 0; y < 25; y += 5) {
            uint64_t b0 = s[y], b1 = s[y + 1], b2 = s[y + 2], b3 = s[y + 3], b4 = s[y + 4];
            s[y + 0] = b0 ^ ((~b1) & b2);
            s[y + 1] = b1 ^ ((~b2) & b3);
            s[y + 2] = b2 ^ ((~b3) & b4);
            s[y + 3] = b3 ^ ((~b4) & b0);
            s[y + 4] = b4 ^ ((~b0) & b1);
        }
        s[0] ^= rc[r];
    }
}

void on_code(void *uc, uint64_t address, uint32_t size, void *user) {
    (void)uc; (void)address; (void)size;
    SceSim *sim = (SceSim *)user;
    if (sim->count_insns)
        sim->insn_count++;
}

void on_msg_write(void *uc, int type, uint64_t addr, int size, int64_t value, void *user) {
    (void)uc; (void)type; (void)size;
    SceSim *sim = (SceSim *)user;
    unsigned idx = (unsigned)((addr - 0x40020400ULL) >> 2);
    if (idx < 50u) {
        sim->msg[idx] = (uint32_t)value;
        sim->msg_words_written++;
    }
}

void on_hout_read(void *uc, int type, uint64_t addr, int size, int64_t value, void *user) {
    (void)type; (void)size; (void)value;
    SceSim *sim = (SceSim *)user;
    sim->hout_words_read++;
    if (sim->inject_error == 2u) {
        uint32_t err = 1u;
        sim->mem_write(uc, 0x40028018ULL, &err, 4);
    }
}

void on_hash_write(void *uc, int type, uint64_t addr, int size, int64_t value, void *user) {
    (void)type; (void)size;
    SceSim *sim = (SceSim *)user;
    sim->csr_writes++;
    uint32_t val = (uint32_t)value;
    if (addr == 0x4002b00cULL) {
        sim->flags &= ~val;
    } else if (addr == 0x4002b004ULL && val == 0x5au) {
        uint64_t lanes[25];
        sim->starts++;
        for (unsigned i = 0; i < 25u; ++i)
            lanes[i] = ((uint64_t)sim->msg[2u * i] << 32) | (uint64_t)sim->msg[2u * i + 1u];
        keccak_f1600(lanes);
        for (unsigned i = 0; i < 25u; ++i) {
            sim->hout[2u * i] = (uint32_t)(lanes[i] >> 32);
            sim->hout[2u * i + 1u] = (uint32_t)lanes[i];
        }
        sim->mem_write(uc, 0x40020600ULL, sim->hout, 200);
        if (sim->clobber_msg33) {
            sim->msg[33u ^ 1u] ^= 1u;
            sim->mem_write(uc, 0x40020400ULL + 4ULL * (33u ^ 1u), &sim->msg[33u ^ 1u], 4);
        }
        if (!sim->retain_msg) {
            memset(sim->msg, 0, sizeof sim->msg);
            sim->mem_write(uc, 0x40020400ULL, sim->msg, 200);
        }
        if (sim->inject_error == 1u) {
            uint32_t err = 1u;
            sim->mem_write(uc, 0x40028018ULL, &err, 4);
        }
        sim->flags = 1u;
        sim->mem_write(uc, 0x4002b00cULL, &sim->flags, 4);
    }
}

void on_csr_read(void *uc, int type, uint64_t addr, int size, int64_t value, void *user) {
    (void)type; (void)size; (void)value;
    SceSim *sim = (SceSim *)user;
    if (addr == 0x4002b00cULL)
        sim->mem_write(uc, 0x4002b00cULL, &sim->flags, 4);
    if ((addr >= 0x4002b000ULL && addr <= 0x4002b03fULL) ||
        (addr >= 0x40028000ULL && addr <= 0x4002807fULL) ||
        addr == 0x40040064ULL) {
        sim->csr_reads++;
    }
}
"""


class SceSim(ct.Structure):
    _fields_ = [
        ("uch", ct.c_void_p),
        ("mem_read", ct.c_void_p),
        ("mem_write", ct.c_void_p),
        ("insn_count", ct.c_uint64),
        ("msg_words_written", ct.c_uint64),
        ("hout_words_read", ct.c_uint64),
        ("csr_writes", ct.c_uint64),
        ("csr_reads", ct.c_uint64),
        ("starts", ct.c_uint64),
        ("flags", ct.c_uint32),
        ("clobber_msg33", ct.c_uint32),
        ("inject_error", ct.c_uint32),
        ("retain_msg", ct.c_uint32),
        ("count_insns", ct.c_uint32),
        ("msg", ct.c_uint32 * 50),
        ("hout", ct.c_uint32 * 50),
    ]


_HOOK_LIB = None
_HOOK_TMP = None


def get_hook_lib():
    global _HOOK_LIB, _HOOK_TMP
    if _HOOK_LIB is None:
        _HOOK_TMP = tempfile.TemporaryDirectory()
        src = Path(_HOOK_TMP.name) / "hook.c"
        so = Path(_HOOK_TMP.name) / "hook.so"
        src.write_text(HOOK_C)
        subprocess.run(["cc", "-O3", "-std=c99", "-shared", "-fPIC", str(src), "-o", str(so)], check=True)
        _HOOK_LIB = ct.CDLL(str(so))
    return _HOOK_LIB


def load_elf(elf_path: Path):
    blob = elf_path.read_bytes()
    phoff, = struct.unpack_from("<I", blob, 28)
    stride, count = struct.unpack_from("<HH", blob, 42)
    segments = []
    for i in range(count):
        kind, off, addr, _, filesz, memsz = struct.unpack_from("<6I", blob, phoff + i * stride)
        if kind == 1:
            segments.append((addr, blob[off:off + filesz], memsz))
    nm_lines = subprocess.check_output(["llvm-nm-18", str(elf_path)], text=True).splitlines()
    symbols = {}
    for line in nm_lines:
        parts = line.split()
        if len(parts) == 3:
            symbols[parts[2]] = int(parts[0], 16)
    size_out = subprocess.check_output(["llvm-size-18", str(elf_path)], text=True).splitlines()[1].split()
    sizes = {"text": int(size_out[0]), "data": int(size_out[1]), "bss": int(size_out[2])}
    return segments, symbols, sizes


class UnicornRunner:
    def __init__(self, elf_path: Path, retain_msg: bool = True):
        self.elf_path = elf_path
        self.segments, self.symbols, self.sizes = load_elf(elf_path)
        self.cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
        self.cpu.mem_map(0x60000000, 0x100000)
        self.cpu.mem_map(SRAM, 0x200000)
        self.cpu.mem_map(0x40020000, 0x30000)
        for addr, data, memsz in self.segments:
            if data:
                self.cpu.mem_write(addr, data)
            if memsz > len(data):
                self.cpu.mem_write(addr + len(data), bytes(memsz - len(data)))

        self.cpu.mem_write(HCLKGR_ADDR, struct.pack("<I", 2))
        self.cpu.mem_write(GLOBAL_ADDR + 4, struct.pack("<I", 8))

        self.lib = get_hook_lib()
        self.sim = SceSim()
        self.sim.uch = self.cpu._uch.value if hasattr(self.cpu._uch, "value") else int(self.cpu._uch)
        self.sim.mem_read = ct.cast(uclib.uc_mem_read, ct.c_void_p).value
        self.sim.mem_write = ct.cast(uclib.uc_mem_write, ct.c_void_p).value
        self.sim.retain_msg = 1 if retain_msg else 0

        self._handles = []
        sim_ptr = ct.cast(ct.byref(self.sim), ct.c_void_p)
        for htype, fn, begin, end in [
            (UC_HOOK_CODE, self.lib.on_code, 0x60060000, 0x600a0000),
            (UC_HOOK_MEM_WRITE, self.lib.on_msg_write, MSG_ADDR, MSG_ADDR + 199),
            (UC_HOOK_MEM_READ, self.lib.on_hout_read, HOUT_ADDR, HOUT_ADDR + 199),
            (UC_HOOK_MEM_WRITE, self.lib.on_hash_write, HASH_ADDR, HASH_ADDR + 63),
            (UC_HOOK_MEM_READ, self.lib.on_csr_read, GLOBAL_ADDR, HCLKGR_ADDR + 3),
        ]:
            h = uc_hook_h()
            err = uclib.uc_hook_add(
                self.cpu._uch, ct.byref(h), htype, ct.cast(fn, ct.c_void_p),
                sim_ptr, ct.c_uint64(begin), ct.c_uint64(end),
            )
            if err != 0:
                raise RuntimeError(f"uc_hook_add failed: {err}")
            self._handles.append(h)

    def reset_counters(self, count_insns: bool = True):
        self.sim.insn_count = 0
        self.sim.msg_words_written = 0
        self.sim.hout_words_read = 0
        self.sim.csr_writes = 0
        self.sim.csr_reads = 0
        self.sim.starts = 0
        self.sim.count_insns = 1 if count_insns else 0

    def call(self, symbol: str, *args: int) -> int:
        for i, val in enumerate(args):
            self.cpu.reg_write(UC_RISCV_REG_A0 + i, val & 0xffffffff)
        self.cpu.reg_write(UC_RISCV_REG_SP, STACK)
        self.cpu.reg_write(UC_RISCV_REG_RA, STOP)
        self.cpu.emu_start(self.symbols[symbol], STOP)
        if self.cpu.reg_read(UC_RISCV_REG_PC) != STOP:
            raise RuntimeError(f"{symbol} did not return cleanly")
        return self.cpu.reg_read(UC_RISCV_REG_A0)

    def stage_public_and_msg(self, tree_bytes: bytes):
        arena = self.symbols["arena"]
        self.cpu.mem_write(arena + 400, tree_bytes[:100])
        self.cpu.mem_write(arena + 3900, tree_bytes[100:244])
        self.cpu.mem_write(arena + 28648, tree_bytes[244:37090])
        self.cpu.mem_write(arena + 500, bytes(range(160, 196)))
        return arena


def run_full_sign(elf_path: Path, tree_bytes: bytes, retain_msg: bool = True, check_boot: bool = True):
    runner = UnicornRunner(elf_path, retain_msg=retain_msg)
    if check_boot:
        assert runner.call("sce_check") == 1, f"sce_check failed on {elf_path}"
    assert runner.call("sce_init") == 1, f"sce_init failed on {elf_path}"
    arena = runner.stage_public_and_msg(tree_bytes)
    runner.reset_counters(count_insns=True)
    ret = runner.call("l_LeanKey_Fast_signF", arena)
    runner.sim.count_insns = 0
    metrics = {
        "insn_count": int(runner.sim.insn_count),
        "msg_words_written": int(runner.sim.msg_words_written),
        "msg_bytes_written": int(runner.sim.msg_words_written) * 4,
        "hout_words_read": int(runner.sim.hout_words_read),
        "hout_bytes_read": int(runner.sim.hout_words_read) * 4,
        "csr_writes": int(runner.sim.csr_writes),
        "csr_reads": int(runner.sim.csr_reads),
        "starts": int(runner.sim.starts),
        "sizes": runner.sizes,
    }
    assert ret == arena, "signF returned wrong pointer"
    assert runner.cpu.mem_read(arena + 646, 1) == b"\x00", "signF set failure flag"
    assert runner.call("sce_clear") == 1, "sce_clear failed"
    assert runner.call("l_LeanKey_Fast_sealReply", arena) == arena
    buf = bytes(runner.cpu.mem_read(arena, 65536))
    sig = buf[23000:28646]
    assert buf[:23000] == bytes(23000) and buf[28646:] == bytes(65536 - 28646), "arena not wiped"
    return sig, metrics


class FastSceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fast_dir = ROOT / "plugins/bao1x/build/sce-fast-probe"
        cls.fast_elf = cls.fast_dir / "sign.elf"
        cls.tree = (cls.fast_dir / "tree.bin").read_bytes()
        assert sha256(cls.tree).hexdigest() == TREE_SHA256
        cls.expected_sig = (ROOT / "receipts/silicon/software.sig").read_bytes()
        assert sha256(cls.expected_sig).hexdigest() == SIG_SHA256

    def test_boot_kat_pass_and_fail_closed(self):
        # 1. Retained MSG hardware passes
        r_ok = UnicornRunner(self.fast_elf, retain_msg=True)
        self.assertEqual(r_ok.call("sce_check"), 1)
        self.assertEqual(r_ok.call("sce_fast_retained"), 0)  # closed until sce_init
        self.assertEqual(r_ok.call("sce_init"), 1)
        self.assertEqual(r_ok.call("sce_fast_retained"), 1)

        # 2. MSG[33] clobber fails closed (0 start / refusal) and zeroes MSG
        r_clob = UnicornRunner(self.fast_elf, retain_msg=True)
        r_clob.sim.clobber_msg33 = 1
        self.assertEqual(r_clob.call("sce_check"), 0)
        self.assertEqual(bytes(r_clob.sim.msg), bytes(200))
        self.assertEqual(r_clob.call("sce_init"), 0)

        # 3. Non-retaining MSG hardware fails closed in sce_check
        r_noret = UnicornRunner(self.fast_elf, retain_msg=False)
        self.assertEqual(r_noret.call("sce_check"), 0)
        self.assertEqual(bytes(r_noret.sim.msg), bytes(200))

        # 4. HOUT error bit injection fails closed
        r_err = UnicornRunner(self.fast_elf, retain_msg=True)
        r_err.sim.inject_error = 2
        self.assertEqual(r_err.call("sce_check"), 0)
        self.assertEqual(bytes(r_err.sim.msg), bytes(200))

    def test_full_sign_82164_retained(self):
        sig, metrics = run_full_sign(self.fast_elf, self.tree, retain_msg=True, check_boot=True)
        self.assertEqual(sig, self.expected_sig)
        self.assertEqual(metrics["starts"], 82164)
        self.assertLess(metrics["msg_bytes_written"], 3_300_000)
        self.assertLess(metrics["hout_bytes_read"], 2_600_000)

    def test_full_sign_82164_non_retained_fallback(self):
        # If sce_init() is entered without retention_ok, non-retained 50-word staging still matches.
        sig, metrics = run_full_sign(self.fast_elf, self.tree, retain_msg=False, check_boot=False)
        self.assertEqual(sig, self.expected_sig)
        self.assertEqual(metrics["starts"], 82164)

    def test_session_locking_and_bridge_bounds(self):
        # 1. Double sce_init() while SESSION_READY fails closed and latches SESSION_FAILED.
        r_lock = UnicornRunner(self.fast_elf, retain_msg=True)
        self.assertEqual(r_lock.call("sce_check"), 1)
        self.assertEqual(r_lock.call("sce_init"), 1)
        self.assertEqual(r_lock.call("sce_init"), 0)
        self.assertEqual(bytes(r_lock.sim.msg), bytes(200))
        self.assertEqual(r_lock.call("sce_fast_retained"), 0)
        self.assertEqual(r_lock.call("sce_clear"), 0)
        self.assertEqual(r_lock.call("sce_init"), 0)

        # 2. leankey_sce_chainF 32-bit len underflow (off=65530, len=0xffff0010) traps fail-closed.
        r_oob = UnicornRunner(self.fast_elf, retain_msg=True)
        arena = r_oob.symbols["arena"]
        self.assertEqual(r_oob.call("sce_init"), 1)
        with self.assertRaises(Exception):
            r_oob.call("leankey_sce_chainF", 65530, 0xFFFF0010, arena, 0, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
