"""Run python3 -B scripts/measure_signer_phases.py with the pinned Lean and leanc.

Trace a temporary native host build, not the board ELF. Only public benchmark
inputs are used. Work shares are not estimates of elapsed time.
"""

from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from measure_signature_cost import SIGNATURE_HASH, TREE_HASH, measure
from scheme_kat import REFS, ROOT, load


MODULES = 'Lanes Idx Permute Sponge Chain Work Wots Fors Signer'.split()
BENCHMARK_MARKER = 's.data[500]! = 160'
TRACE_SHA256 = 'e1d81fc335a7f19c099184cb8a49164d88170014c3ad0804912a31aed3300c57'
SIGN_PERMUTATIONS = {
    58: 51964, 62: 10213, 72: 2511, 76: 16430, 128: 1, 132: 658, 328: 3, 688: 384,
}
PHASE_PERMUTATIONS = {
    'randomizer': 1, 'index_search': 658, 'fors': 34931,
    'wots_counter.0': 6125, 'wots_counter.1': 3527, 'wots_counter.2': 561,
    'wots_sign.0': 345, 'wots_sign.1': 345, 'wots_sign.2': 345,
    'wots_pk.0': 17632, 'wots_pk.1': 17632, 'merkle.0': 31, 'merkle.1': 31,
    'path.5': 0, 'path.10': 0, 'surrogate': 0,
}
DRIVER = r'''
open LeanKey.Fast

def main : IO Unit := do
  let bytes := ByteArray.mk (Array.replicate 65536 (0 : UInt8))
  let mut state : Buf := ⟨bytes, by decide +kernel⟩
  for index in [:32] do
    state := store state (400 + index.toUInt32) index.toUInt8
  state := keygenF state
  if load state 646 != 0 then throw (IO.userError "keygen failed")
  let stdout ← IO.getStdout
  stdout.write (state.data.extract 400 500)
  stdout.write (state.data.extract 3900 4044)
  stdout.write (state.data.extract 28648 65494)
  for index in [:36] do
    state := store state (500 + index.toUInt32) (160 + index.toUInt8)
  state := signF state
  if replySize state != 5646 then throw (IO.userError "signing failed")
  stdout.write (state.data.extract 23000 28646)
'''


def instrument():
    parts = [(ROOT / 'LeanKey/Fast' / f'{name}.lean').read_text() for name in MODULES]
    source = re.sub(r'^import LeanKey.Fast\.\w+\n', '', '\n'.join(parts), flags=re.M)
    events = {
        'randomizerF': 'phase randomizer', 'selectF': 'phase index_search',
        'forsSignF': 'phase fors', 'wotsSignF': 'phase wots_counter.{layer}',
        'wotsValues': 'phase wots_values.{layer}.{signing}',
        'levelsF': 'phase merkle.{layer}',
        'pathF': 'phase path.{height}', 'copy': 'copy {len}',
        'sponge': 'sponge {dom} {src.len} {dst.len}', 'permute': 'permute',
    }
    for name, event in events.items():
        pattern = rf'(^def {name} .*? :=)\s*'
        replacement = r'\1' + f'''
  let s : Buf :=
    if {BENCHMARK_MARKER} then
      dbg_trace "{event}"
      s
    else s
  '''
        source, matches = re.subn(pattern, replacement, source, flags=re.M)
        if matches != 1:
            raise ValueError(f'expected one definition of {name}')
    source, matches = re.subn(r'^( +)copy s 3900 28502 144$', rf'''\1let s : Buf :=
\1  if {BENCHMARK_MARKER} then
\1    dbg_trace "phase surrogate"
\1    s
\1  else s
\g<0>''', source, flags=re.M)
    if matches != 1:
        raise ValueError('expected one final surrogate copy')
    return source + DRIVER


def replay():
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        source = folder / 'Profile.lean'
        source.write_text(instrument())
        binary = folder / 'profile'
        subprocess.run(['lean', '-j1', '-R', folder, '-c', source.with_suffix('.c'), source],
                       cwd=ROOT, check=True, stdout=sys.stderr)
        subprocess.run(['leanc', '-O3', '-o', binary, source.with_suffix('.c')], cwd=ROOT, check=True)
        run = subprocess.run([binary], check=True, capture_output=True)
        return run.stdout, run.stderr.decode().splitlines()


def attribute(trace):
    phases = defaultdict(Counter)
    histogram = Counter()
    phase = None
    pending = 0
    for event in trace:
        if pending:
            if event != 'permute':
                raise ValueError('missing permutation')
            phases[phase]['permutations'] += 1
            histogram[size] += 1
            pending -= 1
            continue
        fields = event.split()
        if len(fields) == 2 and fields[0] == 'phase':
            phase = fields[1]
            if not re.fullmatch(r'randomizer|index_search|fors|surrogate|path\.(5|10)|merkle\.[01]|'
                                r'wots_counter\.[012]|wots_values\.[012]\.(true|false)', phase):
                raise ValueError(f'unknown signing phase: {phase}')
            if phase.startswith('wots_values.'):
                _, layer, signing = phase.split('.')
                phase = ('wots_sign.' if signing == 'true' else 'wots_pk.') + layer
        elif not phase:
            raise ValueError('event outside signing phase')
        elif len(fields) == 2 and fields[0] == 'copy':
            length = int(fields[1])
            if not 0 <= length <= 65536:
                raise ValueError('invalid arena copy length')
            phases[phase]['copy_bytes'] += length
        elif len(fields) == 4 and fields[0] == 'sponge':
            domain, size, output = map(int, fields[1:])
            if domain not in (1, 31) or size < 0 or output <= 0:
                raise ValueError('invalid sponge')
            pending = size // 136 + 1 + (output - 1) // 136
            counts = phases[phase]
            counts['sponges'] += 1
            counts['input_bytes'] += size
            counts['output_bytes'] += output
            counts[f'{domain}:{size}:{output}'] += 1
        else:
            raise ValueError(f'unattributed event: {event}')
    if pending or not histogram:
        raise ValueError('incomplete trace')
    return {'phases': dict(phases), 'by_input_bytes': dict(sorted(histogram.items())),
            'sponges': sum(row['sponges'] for row in phases.values()),
            'permutations': histogram.total()}


def report(output, trace):
    tree, signature = output[:37090], output[37090:]
    capture = (ROOT / 'receipts/silicon/software.sig').read_bytes()
    if sha256(tree).hexdigest() != TREE_HASH:
        raise ValueError('unexpected benchmark tree')
    if sha256(capture).hexdigest() != SIGNATURE_HASH or signature != capture:
        raise ValueError('signature does not match pinned capture')
    signing = attribute(trace)
    if signing['by_input_bytes'] != SIGN_PERMUTATIONS or signing['sponges'] != 79414:
        raise ValueError('signing trace does not match benchmark counts')
    for phase, length in [('path.5', 180), ('path.10', 180), ('surrogate', 144)]:
        if signing['phases'].get(phase, {}).get('copy_bytes') != length:
            raise ValueError(f'unexpected copy count for {phase}')
    if {name: row['permutations'] for name, row in signing['phases'].items()} != PHASE_PERMUTATIONS:
        raise ValueError('unexpected benchmark phase partition')
    trace_digest = sha256(('\n'.join(trace) + '\n').encode()).hexdigest()
    if trace_digest != TRACE_SHA256:
        raise ValueError('unexpected ordered benchmark trace')
    receipt = ROOT / 'receipts/silicon/README.md'
    intervals = re.findall(r'^signF marker interval ([0-9.]+)s$', receipt.read_text(), re.M)
    if intervals != ['427.608172', '11.528571']:
        raise ValueError('unexpected benchmark markers')
    source = REFS / 'evm/sphincs.py'
    digest = sha256(source.read_bytes()).hexdigest()
    if f'{digest}  evm/sphincs.py' not in (REFS / 'SHA256SUMS').read_text().splitlines():
        raise ValueError('unexpected reference')
    reference = load('sphincs', source)
    public = tree[32:50] + tree[82:100]
    valid, verification = measure(reference, reference.verify, public, bytes(range(160, 196)), capture)
    if not valid or reference.verify(public, bytes(36), capture):
        raise ValueError('verification control failed')
    return {
        'capture_sha256': SIGNATURE_HASH, 'tree_sha256': TREE_HASH, 'reference_sha256': digest,
        'instrumented_source_sha256': sha256(instrument().encode()).hexdigest(),
        'trace_sha256': trace_digest,
        'sign': signing, 'verify_python_reference': verification,
        'scope': 'Host signF, 00..1f benchmark only, not the SW2 demo. Shape keys are domain:input_bytes:output_bytes. '
                 'copy_bytes counts explicit copy calls only. Path suffix is tree height. '
                 'No per-phase elapsed time inferred.',
        'sce_estimate': {
            'assumption': 'One successful sce_permute per host permutation, 50 32-bit words '
                          'each way (plugins/bao1x/hal/sce.c). Excludes setup, polling, KAT and cleanup.',
            'state_bytes_each_direction': 200 * signing['permutations'],
            'phase_state_bytes_each_direction': {
                name: 200 * row['permutations'] for name, row in signing['phases'].items()
            },
        },
        'silicon_receipt': {
            'source': str(receipt.relative_to(ROOT)), 'samples_per_mode': 1,
            'software_marker_seconds': float(intervals[0]),
            'sce_marker_seconds_including_cleanup': float(intervals[1]),
            'phase_seconds': None, 'end_to_end_seconds': None,
            'unmeasured': ['clock calibration', 'SCE setup/transfer/service', 'storage',
                           'on-device verification', 'transport', 'peak stack'],
        },
    }


if __name__ == '__main__':
    print(json.dumps(report(*replay()), indent=2))
