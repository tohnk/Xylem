#!/usr/bin/env python3
"""Measure wall time until a check verdict. Only edit disposable project copies."""
import argparse
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CASES = {
    'expr_vm': ('Graph', 'bad digit', 'bad input', 'Ast'),
    'session_engine': ('Style', '#006d60', '#006e61', 'Session'),
    'snake': ('Render', 'boardX () = 16.0', 'boardX () = 17.0', 'Game'),
}
# A behavior-preserving parameter rename still changes an exported definition
# used in another core module. Do not confuse it with an unused proof edit.
PUBLIC_RENAMES = {
    'Ast': ('checkedScale val factor = (val * factor) / 10',
            'checkedScale x factor = (x * factor) / 10'),
    'Session': ('cursor model = Array.length &model.history',
                'cursor m = Array.length &m.history'),
    'Game': ('restore st msg =\n  let (next, _) = update msg st',
             'restore game msg =\n  let (next, _) = update msg game'),
}

# Change executable behavior, without weakening any proof or altering a
# public signature. Each replacement must still pass the project's checks.
PUBLIC_BODIES = {
    'expr_vm': ('Ast', '(x * factor) / 10', '(x * factor) / 11'),
    'session_engine': ('Dispatch', 'pos == n && m.phase == Waiting',
                       'pos == n && k.frame > 0 && m.phase == Waiting'),
    'snake': ('Rules', '140 - apples * 5', '140 - apples * 4'),
}


def measure(name, timings):
    view, old, new, core = CASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        app = Path(tmp) / 'examples' / name
        (Path(tmp) / 'libs').symlink_to(ROOT / 'libs', target_is_directory=True)
        shutil.copytree(ROOT / 'examples' / name, app,
                        ignore=shutil.ignore_patterns('out', '.DS_Store'))
        src = app / 'src'
        xy = src / 'Core' / (core + '.xy')
        hol = xy.with_suffix('.hol')
        fmt = src / 'Format' / (view + '.xy')
        cmd = [ROOT / '.lake/build/bin/xylem', 'check', '--session']
        if timings:
            cmd.append('--timings')
        start = time.perf_counter()
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, cwd=app,
                              env=dict(os.environ, XYLEM_STD_DIR=str(ROOT / 'std'))) as proc:
            def verdict(begin):
                result = proc.stdout.readline()
                elapsed = (time.perf_counter() - begin) * 1000
                if not result.startswith(b'ok: '):
                    raise RuntimeError(f'{name} check failed: {result!r}')
                return elapsed

            def recheck():
                begin = time.perf_counter()
                proc.stdin.write(b'\n')
                proc.stdin.flush()
                return verdict(begin)

            cold = verdict(start)
            same = recheck()
            text = fmt.read_text()
            if old not in text:
                raise ValueError(f'update benchmark edit for {fmt}')
            fmt.write_text(text.replace(old, new, 1))
            presentation = recheck()
            xy.write_text(xy.read_text() + '\nbenchLocal : Int -> Int\nbenchLocal n = n\n')
            private_fn = recheck()
            # Force full proof replay without changing the exposed theorems.
            hol.write_text(hol.read_text() + '\n-- bench: isolated proof file edit\n')
            proof = recheck()
            # Change the verified interface, without changing any code or caller.
            hol.write_text(hol.read_text() + '\ntheorem bench_public : forall (n : Int). (n + 1) - 1 = n by arith\n')
            public_fact = recheck()
            before, after = PUBLIC_RENAMES[core]
            text = xy.read_text()
            if text.count(before) != 1:
                raise ValueError(f'update benchmark rename for {xy}')
            xy.write_text(text.replace(before, after))
            public_rename = recheck()
            mod, before, after = PUBLIC_BODIES[name]
            body = src / 'Core' / (mod + '.xy')
            text = body.read_text()
            if text.count(before) != 1:
                raise ValueError(f'update benchmark edit for {body}')
            body.write_text(text.replace(before, after))
            public_body = recheck()
            proc.stdin.close()
            if proc.wait(timeout=10):
                raise RuntimeError(f'{name} session failed')
        return cold, same, presentation, private_fn, proof, public_fact, public_rename, public_body


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=3)
    parser.add_argument('--timings', action='store_true')
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    print(f'Median ms ({args.runs} independent sessions): cold, unchanged, view, private core, proof file, public fact, public rename, public body')
    for case in CASES:
        times = [measure(case, args.timings) for _ in range(args.runs)]
        print(f'{case:16}', *(f'{statistics.median(t):8.1f}' for t in zip(*times)), flush=True)
