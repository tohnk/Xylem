"""CI policy for this repository, independent of the compiler's default proof policy."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
XYLEM = ROOT / '.lake/build/bin/xylem'
BASELINE = ROOT / 'Tests/stdlib-coverage.txt'


def coverage(directory, *args):
    raw = subprocess.check_output([XYLEM, 'verify', '--coverage', '--json', *args], cwd=directory)
    report = json.loads(raw)
    if report['version'] != 1 or not report['modules']:
        sys.exit(f'{directory}: missing or unsupported coverage report')
    return report


def examples():
    manifests = sorted((ROOT / 'examples').glob('*/xylem.toml'))
    if not manifests:
        sys.exit('No example projects found')
    for manifest in manifests:
        name = manifest.parent.name
        report = coverage(manifest.parent)
        core = [m for m in report['modules'] if m['layer'] == 'core']
        if report['target'] != 'project' or not report['strict'] or not core:
            sys.exit(f'{name}: expected a strict project with core code')
        if any(m['failure'] or m['unresolved'] for m in report['modules']):
            sys.exit(f'{name}: strict verification failed')
        print(f'{name}: strict, {sum(m["obligations"] for m in core)} obligations proved')


def guarantees(report):
    if report['target'] != 'std':
        sys.exit('Expected standard library coverage')
    api = {}
    for module in report['modules']:
        for fn in module['api']:
            name, status = fn['name'], fn['status']
            if name in api or status not in ('unconditional', 'conditional', 'unproven'):
                sys.exit(f'Unexpected coverage entry: {fn}')
            api[name] = fn['condition'] if status == 'conditional' else status
    plain = sum(v == 'unconditional' for v in api.values())
    proven = {n: v for n, v in api.items() if v != 'unproven'}
    print(f'Std: {len(proven)}/{len(api)} strict-compatible '
          f'({plain} unconditional, {len(proven) - plain} conditional)')
    return proven


def check_baseline(proven, update):
    # Compare individual claims, not counts. Changed conditions need review; we do not
    # attempt logical implication between old and new preconditions here.
    expected = dict(line.split('\t', 1) for line in BASELINE.read_text().splitlines())
    lost = []
    for name, old in expected.items():
        new = proven.get(name, 'missing or unproven')
        if new not in (old, 'unconditional'):
            lost.append(f'{name}: {old} -> {new}')
    if lost:
        sys.exit('Standard library guarantees lost or changed:\n' + '\n'.join(lost))
    if update:
        BASELINE.write_text(''.join(f'{n}\t{proven[n]}\n' for n in sorted(proven)))
    elif proven != expected:
        print('New guarantees available. Run python3 scripts/check_verification.py --update to protect them.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update', action='store_true', help='record new or stronger proofs after checking for losses')
    args = parser.parse_args()
    examples()
    check_baseline(guarantees(coverage(ROOT, 'std')), args.update)
