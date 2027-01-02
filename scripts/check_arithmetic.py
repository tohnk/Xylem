"""Optional extended check: compare both strict drivers and the interpreter to Python integers."""

import argparse
from collections import Counter
from itertools import product
import operator
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
XYLEM = ROOT / '.lake/build/bin/xylem'
ENV = dict(os.environ, XYLEM_STD_DIR=str(ROOT / 'std'))
MANIFEST = '[package]\nname = "arithmetic"\nentry = "Main.xy"\n'
LOW, HIGH = -(2**63), 2**63 - 1
OPS = {'+': operator.add, '-': operator.sub, '*': operator.mul}


def cases():
    # Include the last integer whose square fits and its successor.
    xs = [LOW, LOW + 1, -3037000500, -2, -1, 0, 1, 2, 3037000499, 3037000500, HIGH - 1, HIGH]
    ys = [LOW, -1, 0, 1, 2, 3037000500, HIGH]
    for a, b, op, other, right in product(xs, ys, OPS, OPS, [True, False]):
        if right:
            inner = OPS[other](b, 2)
            final = OPS[op](a, inner)
            expr = f's.item.x {op} (s.other {other} 2)'
        else:
            inner = OPS[op](a, b)
            final = OPS[other](inner, 2)
            expr = f'(s.item.x {op} s.other) {other} 2'
        # The guard pins down both fields on the only branch that computes.
        # Call it with exactly that input, so every unsafe case actually traps.
        safe = LOW <= inner <= HIGH and LOW <= final <= HIGH
        kind = 'verified' if safe else 'intermediate overflow only' if LOW <= final <= HIGH else 'overflow'
        yield kind, final, f'''core module Main exposing (main)
record Item = {{ x : Int }}
record State = {{ other : Int, item : Item }}
compute : &State -> Int
compute s =
  case
    | s.item.x == ({a}) && s.other == ({b}) -> {expr}
    | otherwise -> 0
main : Int
main = compute &(State {{ other = {b}, item = Item {{ x = {a} }} }})
'''


def guarded():
    """Compare order and reachability, not just the final arithmetic result."""
    cmps = {'==': operator.eq, '!=': operator.ne, '<': operator.lt,
            '<=': operator.le, '>': operator.gt, '>=': operator.ge}
    points = [LOW, LOW + 1, -1, 0, 1, HIGH - 1, HIGH]
    for x, op, step, join, flip, arm in product(points, cmps, '+-', ['&&', '||'], [False, True], '+-'):
        def checked(value, site):
            if not LOW <= value <= HIGH:
                raise OverflowError(site)
            return value

        def right():
            return checked(OPS[step](x, 1), 'right test') < 0

        # The first guard excludes other inputs, so a rejection should be
        # witnessed on exactly the input used for executable evaluation.
        try:
            left = cmps[op](x, 0)
            take = (left and right()) if join == '&&' else (left or right())
            if take != flip:
                final = checked(OPS[arm](x, 1), 'first body')
            elif checked(OPS[step](x, 1), 'later test') >= 0:
                final = 3
            else:
                final = checked(x * 2, 'fallback')
            kind = 'verified'
        except OverflowError as exc:
            kind, final = str(exc), None
        cond = f's.x {op} 0 {join} s.x {step} 1 < 0'
        if flip:
            cond = f'not ({cond})'
        yield kind, final, f'''core module Main exposing (main)
record State = {{ x : Int }}
compute : &State -> Int
compute s =
  case
    | s.x != ({x}) -> 17
    | {cond} -> s.x {arm} 1
    | s.x {step} 1 >= 0 -> 3
    | otherwise -> s.x * 2
main : Int
main = compute &(State {{ x = {x} }})
'''


def run(root, programs):
    strict, plain = root / 'strict', root / 'plain'
    for directory in [strict, plain]:
        directory.mkdir()
        policy = '[verify]\nno_traps_in_core = true\n' if directory == strict else ''
        (directory / 'xylem.toml').write_text(MANIFEST + policy)
    counts = Counter()
    with subprocess.Popen([XYLEM, 'check', '--session', 'Main.xy'], cwd=strict, env=ENV,
                          text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as warm:
        # First check misses the file; the session must recover on the next request.
        def snapshot():
            diagnostics = []
            for line in warm.stdout:
                if line == 'failed\n' or line.startswith('ok: '):
                    return line, ''.join(diagnostics)
                diagnostics.append(line)
            raise RuntimeError(f'session exited: {diagnostics}')

        snapshot()
        for kind, final, source in programs:
            for directory in [strict, plain]:
                (directory / 'Main.xy').write_text(source)
            warm.stdin.write('\n')
            warm.stdin.flush()
            live = snapshot()
            cold = subprocess.run([XYLEM, 'check', 'Main.xy'], cwd=strict, env=ENV,
                                  text=True, capture_output=True, timeout=10)
            # Evaluate without strict mode, even when we expect an overflow.
            ev = subprocess.run([XYLEM, 'eval', 'Main.xy'], cwd=plain, env=ENV,
                                text=True, capture_output=True, timeout=10)
            if kind == 'verified':
                verified = cold.returncode == 0 and cold.stdout.startswith('ok: ')
                agrees = ev.returncode == 0 and ev.stdout.strip() == str(final)
            else:
                verified = cold.returncode == 1 and 'compute_int_overflow' in cold.stderr
                agrees = ev.returncode != 0 and 'xylem trap: integer overflow' in ev.stderr
            if not (verified and agrees and live == (cold.stdout or 'failed\n', cold.stderr)):
                raise RuntimeError(f'{source}kind={kind}, final={final}\n{live}\n{cold}\n{ev}')
            counts[kind] += 1
        warm.stdin.close()
        if warm.wait(timeout=10) != cold.returncode:
            raise RuntimeError('session exit code disagrees with last check')
    print(f'{sum(counts.values())} matching cases: {dict(counts)}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--guards', action='store_true', help='exercise short circuiting and ordered guards')
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), guarded() if options.guards else cases())
