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
        from_dep = 'proof Main\ntheorem from_dep : Calc.value = 42 by exact Calc.answer\n'
        client.write_text(from_dep)
        check(reused=['Calc'])
        # A changed interface need not invalidate an unrelated proof. Names
        # inside either kind of comment or a string literal are not lookups.
        extra = 'theorem unrelated : forall (n : Int). n + 0 = n by arith\n'
        client.write_text(from_dep + '-- Calc.unrelated\n{- {- Calc.unrelated -} -}\n'
                          'theorem str : "Calc.unrelated" = "Calc.unrelated" by refl\n')
        check()
        pf.write_text(PROOF + extra)
        check(verified=['Calc'], reused=['Main'])
        pf.write_text(PROOF)
        check(verified=['Calc'], reused=['Main'])
        pf.write_text(PROOF.replace('42', 'value'))
        check('exact Calc.answer', verified=['Calc', 'Main'])  # same name, different statement
        pf.write_text(PROOF)
        check()
        # A missing name in simp can become a theorem next time. Verify
        # even if the first proof did not need it and the verdict is unchanged.
        client.write_text(from_dep + 'theorem maybe : 1 = 1 by simp [Calc.unrelated]\n')
        check()
        pf.write_text(PROOF + extra)
        check(verified=['Calc', 'Main'])
        pf.write_text(PROOF)
        check(verified=['Calc', 'Main'])
        client.write_text(from_dep)
        check()
        # A local loop cannot change the availability of a public theorem.
        calc.write_text(CALC + '\nhelper : Int -> Int\nhelper n = loop scan i = n decreases i in '
                        'case | i <= 0 -> 0 | otherwise -> recur { i = i - 1 }\n')
        check(verified=['Calc'], reused=['Main'])
        calc.write_text(CALC)
        check(verified=['Calc'], reused=['Main'])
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
        # The implicit final pass needs a range law about a function that
        # cannot be unfolded in the client. There is no client proof file.
        limit = '''core module Calc exposing (limit)
privateValue : Int -> Int
privateValue _x = 41
limit : Int -> Int
limit x = privateValue x
'''
        bound = ('proof Calc\ntheorem bounded : forall (x : Int). '
                 '0 <= limit x /\\ limit x <= 41 by grind [limit, privateValue]\n')
        advance = '''core module Main exposing (advance)
import Calc
advance : Int -> Int
advance n = Calc.limit n + 1
'''
        calc.write_text(limit)
        main.write_text(advance)
        pf.write_text(bound)
        check()
        pf.write_text(bound + extra)
        check(verified=['Calc'], reused=['Main'])
        pf.write_text('proof Calc\n' + extra)
        check('advance_int_overflow', verified=['Main'])
        pf.write_text(bound)
        check(verified=['Calc', 'Main'])
        # The same dependency in the *library* safety pass. The new trap
        # status blocks a transitive caller, even though no .xy file changed.
        library = src / 'Std/Consumer.xy'
        library.write_text(advance.replace('module Main', 'module Std.Consumer'))
        main.write_text('core module Main exposing (main)\nimport Std.Consumer\n'
                        'main : Int\nmain = Consumer.advance 1\n')
        check()
        pf.write_text(bound + extra)
        check(verified=['Calc'], reused=['Std.Consumer', 'Main'])
        pf.unlink()
        check('not proven', verified=['Calc', 'Std.Consumer', 'Main'])
        pf.write_text(bound)
        check()
        # A proof-only dependency can skip an unobserving module. Do not
        # assume lookup is restricted to a client's direct executable imports.
        other = src / 'Middle.xy'
        other.write_text('core module Middle exposing (n)\nimport Calc\nn : Int\nn = Calc.value\n')
        calc.write_text(CALC)
        pf.write_text(PROOF)
        main.write_text('core module Main exposing (main)\nimport Middle\nmain : Int\nmain = Middle.n\n')
        client.write_text(from_dep)
        check()
        pf.write_text(PROOF + extra)
        check(verified=['Calc'], reused=['Middle', 'Main'])
        pf.write_text('proof Calc\n' + extra)
        check('Calc.answer', verified=['Calc', 'Main'], reused=['Middle'])
        pf.write_text(PROOF)
        check()
        # The client *mentions* Calc.value, not the other member of Calc.
        calc.write_text(CALC.replace('scale x = x', 'scale x = 1 - 1 + x'))
        check(verified=['Calc'], reused=['Middle', 'Main'])
        calc.write_text(CALC)
        check(verified=['Calc'], reused=['Middle', 'Main'])
        # No direct import and no theorem name. An executable call through
        # Middle doesn't read a body; unfolding the very same call does.
        pf.unlink()
        chain = ('proof Main\ntheorem chain : main = 42\nproof\n'
                 '  unfold main\n  unfold Middle.n\n  unfold Calc.value\n  by refl\nqed\n')
        client.write_text(chain)
        check()
        changed = CALC.replace('42', '41')
        calc.write_text(changed)
        check('theorem `chain`', verified=['Calc', 'Main'], reused=['Middle'])
        calc.write_text(CALC)
        check()
        # Previously transparent; type and value unchanged, but the body
        # now mentions a private helper. A parser stub cannot be unfolded.
        opaque = CALC.replace('value = 42', 'value = secret') + 'secret : Int\nsecret = 42\n'
        calc.write_text(opaque)
        check('theorem `chain`', verified=['Calc', 'Main'], reused=['Middle'])
        client.write_text('proof Main\ntheorem visible : Calc.value = Calc.value by refl\n')
        check()
        calc.write_text(CALC)
        check(verified=['Calc', 'Main'], reused=['Middle'])
        # Comments and quoted strings don't create dependencies. Main and
        # Middle still run the changed code; the frontend always lowers anew.
        client.write_text('proof Main\n{- Calc.value -}\ntheorem text : "Calc.value" = "Calc.value" by refl\n')
        check()
        calc.write_text(changed)
        check(verified=['Calc'], reused=['Middle', 'Main'])
        client.write_text('proof Main\ntheorem v : main = 41 by grind [main, Middle.n, Calc.value]\n')
        check()
        calc.write_text(CALC)
        check('theorem `v`', verified=['Calc', 'Main'], reused=['Middle'])
        # Only the full dotted projection occurs in the proof. All candidate
        # bases are lookups, for opaque and transparent definitions alike.
        point = '''core module Calc exposing (value, point, Cell(..), Item(..))
record Cell = { n : Int }
record Item = { cell : Cell }
point : Item
point = Item { cell = Cell { n = 1 } }
value : Int
value = 42
'''
        calc.write_text(point)
        main.write_text('core module Main exposing (main)\nimport Calc\n'
                        'main : Int\nmain = Calc.value\n')
        client.write_text('proof Main\ntheorem read : Calc.point.cell.n = Calc.point.cell.n by refl\n')
        check()
        calc.write_text(point.replace('n = 1', 'n = 2'))
        check(verified=['Calc', 'Main'])
        calc.write_text(point.replace('point = Item', 'point = secret\nsecret : Item\nsecret = Item'))
        check(verified=['Calc', 'Main'])
        calc.write_text(point.replace('point : Item', 'point : Int -> Item').replace('point =', 'point _ ='))
        check('Calc.point.cell.n', verified=['Calc', 'Main'])
        # A retained equation is structurally compared, including binders.
        main.write_text(MAIN)
        calc.write_text(CALC)
        client.write_text('proof Main\ntheorem scaled : Calc.scale 42 = 42 by simp [Calc.scale]\n')
        check()
        calc.write_text(CALC.replace('scale x = x', 'scale y = y'))
        check(verified=['Calc', 'Main'])
        calc.write_text(CALC.replace('scale x = x', 'scale _ = 0'))
        check('theorem `scaled`', verified=['Calc', 'Main'])
        client.unlink()
        calc.write_text(CALC)
        main.write_text(MAIN)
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
