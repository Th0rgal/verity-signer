"""Full 82,164-permutation RV32IMAC Unicorn benchmark: baseline sce-probe vs sce-fast-probe.

Run: python3 -B plugins/bao1x/offline/bench_sce_fast.py
"""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from time import monotonic

OFFLINE = Path(__file__).resolve().parent
if str(OFFLINE) not in sys.path:
    sys.path.insert(0, str(OFFLINE))

import test_sce_fast as sim


def su_ceiling(probe_dir: Path) -> int:
    peak = 0
    for path in list(probe_dir.glob("*.su")) + [probe_dir.parent / "chain/fill.su"]:
        for line in path.read_text().splitlines():
            parts = line.split("\t")
            if len(parts) == 3:
                peak = max(peak, int(parts[1]))
    return peak


def main() -> int:
    root = sim.ROOT
    base_dir = root / "plugins/bao1x/build/sce-probe"
    fast_dir = root / "plugins/bao1x/build/sce-fast-probe"
    base_elf = base_dir / "sign.elf"
    fast_elf = fast_dir / "sign.elf"
    if not fast_elf.is_file():
        subprocess.run(["bash", str(OFFLINE / "sce_fast_probe.sh")], cwd=root, check=True)
    if not base_elf.is_file():
        subprocess.run(["bash", str(OFFLINE / "sign_probe.sh"), "sce"], cwd=root, check=True)
    tree = (fast_dir / "tree.bin").read_bytes()
    expected = (root / "receipts/silicon/software.sig").read_bytes()
    assert sha256(tree).hexdigest() == sim.TREE_SHA256
    assert sha256(expected).hexdigest() == sim.SIG_SHA256

    results = {}
    for label, elf, pdir in [
        ("baseline_sce", base_elf, base_dir),
        ("fast_sce", fast_elf, fast_dir),
    ]:
        t0 = monotonic()
        sig, metrics = sim.run_full_sign(elf, tree, retain_msg=True, check_boot=True)
        elapsed = monotonic() - t0
        assert sig == expected, f"{label} signature mismatch"
        metrics["emu_seconds"] = round(elapsed, 3)
        metrics["su_max_bytes"] = su_ceiling(pdir)
        results[label] = metrics

    b = results["baseline_sce"]
    f = results["fast_sce"]
    print("=== Full 82,164-Permutation RV32IMAC signF Benchmark ===")
    rows = [
        ("RV32 instructions (signF)", b["insn_count"], f["insn_count"]),
        ("HF_SHA3 starts (signF)", b["starts"], f["starts"]),
        ("MSG words written", b["msg_words_written"], f["msg_words_written"]),
        ("MSG bytes written", b["msg_bytes_written"], f["msg_bytes_written"]),
        ("HOUT words read", b["hout_words_read"], f["hout_words_read"]),
        ("HOUT bytes read", b["hout_bytes_read"], f["hout_bytes_read"]),
        ("CSR writes (HASH)", b["csr_writes"], f["csr_writes"]),
        ("CSR reads (GLOBAL/HASH/HCLKGR)", b["csr_reads"], f["csr_reads"]),
        ("Static .text (bytes)", b["sizes"]["text"], f["sizes"]["text"]),
        ("Static .bss (bytes)", b["sizes"]["bss"], f["sizes"]["bss"]),
        ("Max .su frame (bytes)", b["su_max_bytes"], f["su_max_bytes"]),
    ]
    print(f"{'Metric':<32} | {'Baseline (sce-probe)':>20} | {'Fast (sce-fast-probe)':>21} | {'Ratio':>8}")
    print("-" * 90)
    for name, bv, fv in rows:
        ratio = f"{bv / fv:.2f}x" if fv else "inf"
        print(f"{name:<32} | {bv:>20,} | {fv:>21,} | {ratio:>8}")
    print(f"Signature SHA-256 verified: {sim.SIG_SHA256}")
    print(f"Emulation wall time: baseline={b['emu_seconds']}s, fast={f['emu_seconds']}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
