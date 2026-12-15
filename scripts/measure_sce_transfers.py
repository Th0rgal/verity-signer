"""Offline public sign-probe model. Run with pinned lean and leanc on PATH:
python3 -B scripts/measure_sce_transfers.py

Calibration is a source audit, not a timing fit. Re-audit run, idle, the
bridge, KAT and marker boundaries before changing any source pin.
"""

from hashlib import sha256
import json

import measure_signer_phases as phases
from scheme_kat import ROOT


PINS = {
    'LeanKey/Fast/Sponge.lean': '14613b205649b138d97b9527c398cea66bce4f6ac2d44c2bfb283da2dc544f0e',
    'scripts/measure_signer_phases.py': '5b9c3fa335bf1b764415f2e2bc3db02c0a78a10201d783820b2e03c542a75cfe',
    'plugins/bao1x/offline/sign_probe.sh': '4080a56abaa14fa0d02cd579c5d6d0cedf68b9eed031670c800e223de976baca',
    'plugins/bao1x/offline/sce_link.sh': '9d4bdccf8b17a67ba58fbb5e161fd21b99eb4b4447d7efcdcd185151af362c7d',
    'plugins/bao1x/hal/sign_probe.c': '5e4ad87b816e2e3ba81012a83c3eeb08d379f683618835a9d31fa977f38c9ebc',
    'plugins/bao1x/hal/sce_bridge.c': '04894dad26fd7720b872f2f0867a140e5c6ecae72c84752d655af9b3f0b8432f',
    'plugins/bao1x/hal/sce_check.c': '4a48e86751b843911bc06864418d4c4d7520363f95c5d4327c8d2f45db630608',
    'plugins/bao1x/hal/sce.h': '82af5dd4a60062988b40a967e9502f43af88e2bc8c64b92cbd469ab3fba12088',
    'plugins/bao1x/hal/sce.c': '5728b4173c61fb2d49c96a7a2e345179c57883cfbb08ec072d367fa91053efd1',
}
STATE_WORDS = 50
WORD_BYTES = 4
IDLE_READS = 7
CONFIG_WORDS = 7


def check_sources(root=ROOT):
    for path, digest in PINS.items():
        if sha256((root / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f'SCE calibration source changed: {path}')


def transfers(permutes, clears=0, inits=0):
    """Successful volatile accesses. Count only the final successful poll.

    run writes and checks seven configuration registers, starts and acks.
    idle succeeds before staging and on completion, plus after HOUT for
    sce_permute. Each initialization adds one successful idle check.
    """
    runs = permutes + clears
    idle_calls = 2 * runs + permutes + inits
    writes = STATE_WORDS * runs
    reads = STATE_WORDS * permutes
    return {
        'sce_permute': permutes, 'sce_clear': clears, 'sce_init': inits, 'starts': runs,
        'msg_words_written': writes, 'hout_words_read': reads,
        'msg_bytes_written': WORD_BYTES * writes, 'hout_bytes_read': WORD_BYTES * reads,
        'payload_bytes_both_directions': WORD_BYTES * (writes + reads),
        'control_writes': (CONFIG_WORDS + 2) * runs,
        'control_reads_min': (CONFIG_WORDS + 1) * runs + IDLE_READS * idle_calls,
    }


def report(output, trace):
    check_sources()
    evidence = phases.report(output, trace)
    sign = evidence['sign']
    count = sign['permutations']
    return {
        'source_sha256': PINS,
        'host_replay': {key: evidence[key] for key in (
            'trace_sha256', 'tree_sha256', 'capture_sha256', 'instrumented_source_sha256')}
            | {'sponges': sign['sponges'], 'permutations': count},
        'model': {
            'scope': 'Successful public 00..1f SCE sign_probe only. Assume one bridge call per '
                     'host permutation. Source-level 32-bit volatile accesses, not bus transactions. '
                     'Payload excludes controls, RAM and USB. Totals overlap; do not sum scopes.',
            'calibration': {'permute': transfers(1), 'clear': transfers(0, 1), 'init': transfers(0, 0, 1)},
            'sign_by_phase': {name: transfers(row['permutations']) for name, row in sign['phases'].items()},
            'sign_only': transfers(count),
            'before_A_kat_and_init': transfers(3, clears=1, inits=2),
            'after_sign_before_B': transfers(0, clears=1),
            'A_to_B': transfers(count, clears=1),
            'whole_probe': transfers(count + 3, clears=2, inits=2),
        },
        'measurement': {
            'sce_access_counts': None, 'transfer_seconds': None,
            'limits': 'No device measurements. Extra FLAGS polls and short-circuit idle reads '
                      'are unknown. Historical marker time does not isolate transfers.',
            'historical_marker_receipt': evidence['silicon_receipt'],
        },
    }


if __name__ == '__main__':
    print(json.dumps(report(*phases.replay()), indent=2, sort_keys=True))
