"""Compare warm checks to fresh processes on the exact same filesystem snapshots."""
import os
from pathlib import Path
import subprocess as sp
import tempfile


X = Path('.lake/build/bin/xylem').resolve()
MANIFEST = '[package]\nname="small"\nentry="src/Main.xy"\n'
STRICT = MANIFEST + '[verify]\nno_traps_in_core = true\n'
CALC = '''core module Calc exposing (value, scale)
value : Int
value = 42
scale : Int -> Int
scale x = x
'''
PROOF = 'proof Calc\ntheorem answer : value = 42 by simp [value]\n'
MAIN = '''core module Main exposing (main)
import Calc
main : Int
main = Calc.scale Calc.value
'''


def run(root):
    src = root / 'src'
    src.mkdir()
    (src / 'Std').mkdir()
    manifest = root / 'xylem.toml'
    main, calc = src / 'Main.xy', src / 'Calc.xy'
    pf, client = calc.with_suffix('.hol'), main.with_suffix('.hol')
    manifest.write_text(MANIFEST)
    main.write_text(MAIN)
    calc.write_text(CALC)
    options = dict(cwd=root, text=True, env=dict(os.environ, XYLEM_STD_DIR=str(src)))
    count = 0
    with sp.Popen([X, 'check', '--session', '--timings'], stdin=sp.PIPE,
                  stdout=sp.PIPE, stderr=sp.STDOUT, **options) as warm:
        def check(error=None, reused=(), verified=()):
            nonlocal count
            if count:
                warm.stdin.write('\n')
                warm.stdin.flush()
            count += 1
            diagnostic, hits, ran = [], [], []
            for line in warm.stdout:
                if line.startswith('check: reuse verify '):
                    hits.append(line.split()[-1])
                elif line.startswith('check: '):
                    if ' us verify ' in line:
                        ran.append(line.split()[-1])
                elif line == 'failed\n' or line.startswith('ok: '):
                    break
                else:
                    diagnostic.append(line)
            else:
                raise AssertionError(f'session exited at {count}: {diagnostic}')
            cold = sp.run([X, 'check'], capture_output=True, timeout=15, **options)
            observed = (int(line == 'failed\n'), ''.join(diagnostic), '' if line == 'failed\n' else line)
            expected = (cold.returncode, cold.stderr, cold.stdout)
            assert observed == expected, (count, observed, expected)
            assert cold.returncode == int(error is not None), (count, expected)
            if error:
                assert error in cold.stderr, (count, error, cold.stderr)
            assert set(reused) <= set(hits) and set(verified) <= set(ran), (count, hits, ran)
            return cold.stderr

        check()  # no proofs, default mode
        pf.write_text(PROOF)
        check(verified=['Calc', 'Main'])
        check(reused=['Calc', 'Main'])
        pf.write_text(PROOF + '-- edit\n')
        check(verified=['Calc'], reused=['Main'])
        pf.write_text(PROOF.replace('42', '41'))
        check('theorem `answer`')
        check('theorem `answer`')  # failure must not create a successful node
        pf.write_text(PROOF)
        check()
        stamp = calc.stat()
        calc.write_text(CALC.replace('42', '41'))
        os.utime(calc, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        check('theorem `answer`')  # same length and mtime
        calc.write_text(CALC)
        check()
        client.write_text('proof Main\ntheorem from_dep : Calc.value = 42 by exact Calc.answer\n')
        check(reused=['Calc'])
        pf.unlink()
        check('Calc.answer')
        pf.write_text(PROOF)
        check()
        client.unlink()
        pf.write_text('proof Calc\nrequires scale (x : Int) : x > 42\n')
        check('precondition_Calc.scale', verified=['Calc', 'Main'])
        pf.write_text('proof Other\n')
        check('does not match')
        pf.unlink()
        check()
        calc.write_text(CALC.replace('scale x = x', 'scale x = x + 1'))
        check()
        manifest.write_text(STRICT)
        check('int_overflow')
        calc.write_text(CALC)
        check()
        calc.write_text(CALC + '\nhidden : Int -> Int\nhidden x = x\n')
        check(verified=['Calc'], reused=['Main'])
        calc.write_text(CALC + '\nhidden : Int -> Int\nhidden x = x + 1\n')
        check('hidden_int_overflow')
        calc.write_text(CALC)
        check()
        main.write_text(MAIN.replace('Calc.scale Calc.value', 'Calc.value +'))
        check('error:')
        main.write_text(MAIN.replace('Calc.scale Calc.value', 'True'))
        check('type mismatch')
        main.write_text(MAIN)
        check()
        calc.unlink()
        check('Calc')
        calc.write_text(CALC)
        check()
        # Changing the last caller can change the required safety analysis of the FIRST module.
        (src / 'Std/Demo.xy').write_text('core module Std.Demo exposing (neg)\nneg : Int -> Int\nneg x = -x\n')
        simple = 'format module Main exposing (main)\nimport Std.Demo as Demo\nmain : Int\nmain = Demo.neg 1\n'
        main.write_text(simple)
        check()
        main.write_text(simple.replace('format module', 'core module'))
        check('not proven', verified=['Std.Demo'])
        main.write_text(simple)
        check(verified=['Std.Demo'])
        # Invalid project inputs and subsequent recovery in the same process.
        manifest.write_text(STRICT + 'no_traps_in_core = OOPS\n')
        check('error:')
        manifest.write_text(STRICT)
        check()
        main.write_text('''core module Main exposing (f)
record State = { n : Int }
f : &State -> Int
f s = case
  | s.n > 0 -> s.n + 1
  | otherwise -> s.n
''')
        msg = check('f_int_overflow')
        for text in ['Main.xy:5:', 'cannot establish', 'Required:', 'Known on this path:', 's.n + 1']:
            assert text in msg, (text, msg)
        assert 'match s with' not in msg and 'counterexample' not in msg
        warm.stdin.close()
        assert warm.wait(timeout=10) == 1
    main.write_text(MAIN)
    ok = sp.run([X, 'check', '--session'], input='\n', capture_output=True, timeout=15,
                **dict(options, cwd=src))
    assert ok.returncode == 0 and ok.stdout.count('ok: ') == 2 and not ok.stderr
    # Explicit bad flags must neither start a session nor leak into other commands.
    for args in [['check', '--timings', '--timings'], ['check', '--session', '--session'],
                 ['build', '--session'], ['verify', '--timings']]:
        res = sp.run([X, *args], input='', capture_output=True, timeout=15, **options)
        assert res.returncode == 1 and ('flag' in res.stderr or 'only supported' in res.stderr)
    print(f'{count} warm checks matched clean checks, including dependency and policy edits')


with tempfile.TemporaryDirectory() as tmp:
    run(Path(tmp))
