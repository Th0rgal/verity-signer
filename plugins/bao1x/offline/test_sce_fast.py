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
OFFLINE = Path(__file__).resolve().parent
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
        ("inject_after_starts", ct.c_uint64),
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
        src = OFFLINE / "sce_sim_hook.c"
        so = Path(_HOOK_TMP.name) / "hook.so"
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
        for field in ("insn_count", "msg_words_written", "hout_words_read", "csr_writes", "csr_reads", "starts"):
            setattr(self.sim, field, 0)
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
        r_ok = UnicornRunner(self.fast_elf, retain_msg=True)
        self.assertEqual(r_ok.call("sce_check"), 1)
        self.assertEqual(r_ok.call("sce_fast_retained"), 0)
        self.assertEqual(r_ok.call("sce_init"), 1)
        self.assertEqual(r_ok.call("sce_fast_retained"), 1)

        r_clob = UnicornRunner(self.fast_elf, retain_msg=True)
        r_clob.sim.clobber_msg33 = 1
        self.assertEqual(r_clob.call("sce_check"), 0)
        self.assertEqual(bytes(r_clob.sim.msg), bytes(200))
        self.assertEqual(r_clob.call("sce_init"), 0)

        r_noret = UnicornRunner(self.fast_elf, retain_msg=False)
        self.assertEqual(r_noret.call("sce_check"), 0)
        self.assertEqual(bytes(r_noret.sim.msg), bytes(200))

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
        sig, metrics = run_full_sign(self.fast_elf, self.tree, retain_msg=False, check_boot=False)
        self.assertEqual(sig, self.expected_sig)
        self.assertEqual(metrics["starts"], 82164)

    def test_session_locking_and_bridge_bounds(self):
        r_lock = UnicornRunner(self.fast_elf, retain_msg=True)
        self.assertEqual(r_lock.call("sce_check"), 1)
        self.assertEqual(r_lock.call("sce_init"), 1)
        self.assertEqual(r_lock.call("sce_init"), 0)
        self.assertEqual(bytes(r_lock.sim.msg), bytes(200))
        self.assertEqual(r_lock.call("sce_fast_retained"), 0)
        self.assertEqual(r_lock.call("sce_clear"), 0)
        self.assertEqual(r_lock.call("sce_init"), 0)

        r_oob = UnicornRunner(self.fast_elf, retain_msg=True)
        arena = r_oob.symbols["arena"]
        self.assertEqual(r_oob.call("sce_init"), 1)
        with self.assertRaises(Exception):
            r_oob.call("leankey_sce_chainF", 65530, 0xFFFF0010, arena, 0, 1)

    def test_hout_fault_arena_protection_and_arg_fail_closed(self):
        def clear_err(r):
            r.sim.inject_error = 0
            r.cpu.mem_write(GLOBAL_ADDR + 0x60, struct.pack("<I", 0))

        # 1. sce_fast_sponge multi-block 300-byte squeeze: fault on block 2 zeroizes all 300 dst bytes.
        r_sp = UnicornRunner(self.fast_elf, retain_msg=True)
        arena = r_sp.symbols["arena"]
        self.assertEqual(r_sp.call("sce_init"), 1)
        r_sp.cpu.mem_write(arena + 500, bytes(range(64)))
        r_sp.cpu.mem_write(arena + 1000, b"\xa5" * 300)
        r_sp.sim.starts, r_sp.sim.inject_error, r_sp.sim.inject_after_starts = 0, 2, 2
        self.assertEqual(r_sp.call("sce_fast_sponge", 0x1f, 500, 64, 1000, 300, arena), 0)
        self.assertEqual(bytes(r_sp.cpu.mem_read(arena + 1000, 300)), bytes(300))
        self.assertEqual(bytes(r_sp.sim.msg), bytes(200))
        clear_err(r_sp)
        self.assertEqual(r_sp.call("sce_fast_sponge", 0x1f, 500, 64, 1000, 32, arena), 0)

        # 2. sce_fast_fors_level: fault on iteration 1 zeroizes entire 18*width destination slice.
        r_fl = UnicornRunner(self.fast_elf, retain_msg=True)
        arena = r_fl.symbols["arena"]
        self.assertEqual(r_fl.call("sce_init"), 1)
        r_fl.cpu.mem_write(arena + 700, b"\x33" * 36)
        r_fl.cpu.mem_write(arena + 4096, b"\xa5" * 72)
        r_fl.sim.starts, r_fl.sim.inject_error, r_fl.sim.inject_after_starts = 0, 2, 2
        self.assertEqual(r_fl.call("sce_fast_fors_level", arena, 0, 4, 18, 0), 0)
        self.assertEqual(bytes(r_fl.cpu.mem_read(arena + 4096, 72)), bytes(72))
        self.assertEqual(bytes(r_fl.sim.msg), bytes(200))
        clear_err(r_fl)
        self.assertEqual(r_fl.call("sce_fast_fors_level", arena, 0, 1, 18, 0), 0)

        # 3. sce_fast_try_counter: fault on HOUT read zeroizes arena[3100..3132) and latches SESSION_FAILED.
        r_tc = UnicornRunner(self.fast_elf, retain_msg=True)
        arena, out_ptr = r_tc.symbols["arena"], SRAM + 0x100000
        self.assertEqual(r_tc.call("sce_init"), 1)
        r_tc.cpu.mem_write(arena + 700, b"\x55" * 58)
        r_tc.cpu.mem_write(arena + 3100, b"\xa5" * 32)
        r_tc.sim.inject_error, r_tc.sim.inject_after_starts = 2, 1
        self.assertEqual(r_tc.call("sce_fast_try_counter", arena, 0xffffffff, out_ptr), 0xffffffff)
        self.assertEqual(bytes(r_tc.cpu.mem_read(arena + 3100, 32)), bytes(32))
        self.assertEqual(bytes(r_tc.sim.msg), bytes(200))
        clear_err(r_tc)
        self.assertEqual(r_tc.call("sce_fast_try_counter", arena, 0xffffffff, out_ptr), 0xffffffff)

        # 4. Invalid arguments latch SESSION_FAILED, zero MSG[0..49], and reject subsequent valid calls.
        for label, call_args in [
            ("perm_null", ("sce_permute", 0)),
            ("sponge_oob", ("sce_fast_sponge", 0x01, 500, 32, 100, 32, None)),
            ("try_null_arena", ("sce_fast_try_counter", 0, 0, SRAM + 0x100000)),
            ("try_null_out", ("sce_fast_try_counter", None, 0, 0)),
            ("fors_oob", ("sce_fast_fors_level", None, 0, 5000, 18, 0)),
        ]:
            with self.subTest(case=label):
                r = UnicornRunner(self.fast_elf, retain_msg=True)
                arena = r.symbols["arena"]
                self.assertEqual(r.call("sce_init"), 1)
                r.cpu.mem_write(arena, bytes(range(1, 201)))
                self.assertEqual(r.call("sce_permute", arena), 1)
                self.assertNotEqual(bytes(r.sim.msg), bytes(200))
                sym, *raw = call_args
                args = [arena if a is None else a for a in raw]
                ret = r.call(sym, *args)
                expected = 0xffffffff if sym == "sce_fast_try_counter" else 0
                self.assertEqual(ret, expected)
                self.assertEqual(bytes(r.sim.msg), bytes(200))
                self.assertEqual(r.call("sce_permute", arena), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
