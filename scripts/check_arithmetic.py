"""Optional extended check: compare both strict drivers and the interpreter to Python integers."""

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
        yield inner, final, f'''core module Main exposing (main)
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


def run(root):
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
        for inner, final, source in cases():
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
            safe = LOW <= inner <= HIGH and LOW <= final <= HIGH
            if safe:
                verified = cold.returncode == 0 and cold.stdout.startswith('ok: ')
                agrees = ev.returncode == 0 and ev.stdout.strip() == str(final)
                kind = 'verified'
            else:
                verified = cold.returncode == 1 and 'compute_int_overflow' in cold.stderr
                agrees = ev.returncode != 0 and 'xylem trap: integer overflow' in ev.stderr
                kind = 'intermediate overflow only' if LOW <= final <= HIGH else 'overflow'
            if not (verified and agrees and live == (cold.stdout or 'failed\n', cold.stderr)):
                raise RuntimeError(f'{source}inner={inner}, final={final}\n{live}\n{cold}\n{ev}')
            counts[kind] += 1
        warm.stdin.close()
        if warm.wait(timeout=10) != cold.returncode:
            raise RuntimeError('session exit code disagrees with last check')
    print(f'{sum(counts.values())} matching cases: {dict(counts)}')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
