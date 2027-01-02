"""Black-box tests: every invocation opens and closes its own connection."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import time

BINARY = Path(sys.argv[1]).resolve()
ENV = dict(os.environ, XYLEM_CHECK_LEAKS='1')


def run(*args, status=0):
    out = subprocess.run([BINARY, *map(str, args)], env=ENV, capture_output=True, timeout=15)
    assert out.returncode == status, (args, out.returncode, out.stderr[:300])
    assert not (out.stdout if status else out.stderr), (args, out)
    return (out.stderr if status else out.stdout).decode().strip()


def doc(session, events):
    return json.dumps([1, session, events], ensure_ascii=False, separators=(',', ':'))


def fixture(path, session, events):
    path.write_text(doc(session, events), encoding='utf-8')
    return path


def interrupt(db, args, trigger, observe):
    # Slow down an actual SQLite transaction, not the application.
    # Observe the write lock before terminating it. A fresh reader during the
    # transaction must also see the previous, *committed* prefix.
    db.execute(f'''CREATE TRIGGER hold AFTER {trigger} BEGIN
        SELECT sum(i) FROM (WITH RECURSIVE wait(i) AS
          (SELECT 0 UNION ALL SELECT i+1 FROM wait WHERE i<100000000) SELECT i FROM wait);
        END''')
    db.execute('PRAGMA busy_timeout=0')
    with subprocess.Popen([BINARY, *map(str, args)], env=ENV,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        try:
            deadline = time.monotonic() + 8
            while time.monotonic() < deadline:
                time.sleep(0.01)
                try:
                    db.execute('BEGIN IMMEDIATE')
                    db.rollback()
                except sqlite3.OperationalError as e:
                    assert 'locked' in str(e), e
                    # A worker uses multiple transactions. Wait until we
                    # see the requested prefix, not just any held lock.
                    if observe():
                        break
            else:
                raise AssertionError('never observed writer')
            assert proc.poll() is None
        finally:
            if proc.poll() is None:
                proc.kill()
            stdout, stderr = proc.communicate(timeout=5)
        assert proc.returncode < 0 and not stdout and not stderr
    db.execute('DROP TRIGGER hold')


def exercise(root):
    path = root / 'log.sqlite'
    _, s, events = json.loads(run())
    assert run('read', path, s, 0, status=1) and not path.exists()
    first = fixture(root / 'first', s, events[:2])
    assert run('append', ':memory:', 0, first, status=1)
    assert run('append', path, 0, first) == 'saved session=7 cursor=2'
    assert run('read', path, s, 0) == doc(s, events[:2])
    tail = fixture(root / 'tail', s, events[2:])
    with closing(sqlite3.connect(path, isolation_level=None)) as db:
        interrupt(db, ('append', path, 2, tail), 'INSERT ON event_v1 WHEN NEW.pos=4',
                  lambda: run('read', path, 7, 2) == doc(7, []))
        assert run('read', path, s, 0) == doc(s, events[:2])
        # Abort, silent ignored row, and a constraint that fails only at
        # COMMIT. Neither the head nor a prefix of the batch may survive.
        db.execute('CREATE TABLE late (k INTEGER REFERENCES session_v1(session) DEFERRABLE INITIALLY DEFERRED)')
        for statement in ["SELECT raise(ABORT, 'injected')", 'SELECT raise(IGNORE)', 'INSERT INTO late VALUES(12345)']:
            db.execute(f'CREATE TRIGGER fail BEFORE INSERT ON event_v1 WHEN NEW.pos=4 BEGIN {statement}; END')
            assert run('append', path, 2, tail, status=1)
            assert db.execute('SELECT head FROM session_v1').fetchall() == [(2,)]
            assert db.execute('SELECT pos FROM event_v1 ORDER BY pos').fetchall() == [(1,), (2,)]
            db.execute('DROP TRIGGER fail')
        assert db.execute('PRAGMA integrity_check').fetchone() == ('ok',)
    # A lost acknowledgement is recoverable even *after* a subsequent write.
    tool = fixture(root / 'tool', s, events[2:3])
    run('append', path, 2, tool)
    assert run('read', path, s, 0) == doc(s, events[:3])  # no synthetic clock result
    assert run('append', path, 3, fixture(root / 'result', s, events[3:])) == 'saved session=7 cursor=9'
    for pos, batch in [(0, first), (2, tool), (2, tail)]:
        assert run('append', path, pos, batch) == 'duplicate session=7 cursor=9'
    for i in range(len(events) + 1):
        assert run('read', path, s, i) == doc(s, events[i:])
    for i in [-1, 10, 2**63 - 1]:
        assert run('read', path, s, i, status=1) == 'invalid session cursor'
    bad = root / 'bad'
    for base, rows in [(0, [[1, 'submit', 0, 'other']]), (3, events[2:]), (9, []), (10, events),
                       (9, [[3, 'submit', 0, 'ok'], [3, 'finish', 1, '']]),
                       (8, events[8:] + [[3, 'submit', 0, 'extra']])]:
        assert run('append', path, base, fixture(bad, s, rows), status=1) == 'batch conflict'
    bad.write_bytes(b'[1,7,[]]' + b' ' * (2**21))
    assert run('append', path, 9, bad, status=1).startswith('invalid')
    # Limit a single row, total encoded bytes, and event count independently.
    for count, size in [(1, 16384), (70, 16000), (1024, 0)]:
        rows = [[3, 'submit', 0, 'test']] + [[3, 'delta', i+1, 'x'*size] for i in range(count)]
        assert run('append', path, 9, fixture(bad, s, rows), status=1) == 'session limit exceeded'
    assert run('read', path, s, 0) == doc(s, events)

    # Race distinct inputs at the same base, then race identical retries.
    other = -(2**63)
    gen = 2**63 - 1
    starts = [[[gen, 'submit', 0, "'; \x00💬\n" + str(i)]] for i in range(4)]
    inputs = [fixture(root / str(i), other, rows) for i, rows in enumerate(starts)]
    def race(file):
        out = subprocess.run([BINARY, 'append', path, '0', file], env=ENV, capture_output=True, timeout=15)
        if out.returncode == 1:
            assert out.stderr == b'batch conflict\n' and not out.stdout, out
            return False
        assert out.returncode == 0 and not out.stderr, out
        return True
    with ThreadPoolExecutor(6) as pool:
        won = list(pool.map(race, inputs))
        assert sum(won) == 1, won
        assert run('read', path, other, 0) == doc(other, starts[won.index(True)])
        cancel = fixture(bad, other, [[gen, 'cancel', 0, '']])
        replies = list(pool.map(lambda _: run('append', path, 1, cancel), range(6)))
        assert sum(r.startswith('saved ') for r in replies) == 1
        assert sum(r.startswith('duplicate ') for r in replies) == 5
    assert run('read', path, 33, 0, status=1) == 'unknown session'
    assert run('read', path, s, 0) == doc(s, events)
    # A truncated tail, a gap, an invalid event, a malformed payload and
    # an orphaned row must not be repaired silently or leak across sessions.
    with closing(sqlite3.connect(path, isolation_level=None)) as db:
        db.execute('PRAGMA foreign_keys=OFF')
        for change in ['DELETE FROM event_v1 WHERE pos=9', 'DELETE FROM event_v1 WHERE pos=3',
                       '''UPDATE event_v1 SET payload='[1,"finish",0,""]' WHERE pos=4''',
                       "UPDATE event_v1 SET payload='[' WHERE pos=2 AND session=7",
                       'DELETE FROM session_v1 WHERE session=7']:
            db.execute(change)
            assert run('read', path, s, 0, status=1) == 'corrupt session'
            assert run('append', path, 0, first, status=1) == 'corrupt session'
            assert run('read', path, other, 1) == doc(other, [[gen, 'cancel', 0, '']])
            db.execute('DELETE FROM event_v1 WHERE session=7')
            db.execute('DELETE FROM session_v1 WHERE session=7')
            assert run('append', path, 0, fixture(bad, s, events)).startswith('saved ')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp))
    print('session store: cursors, restart, interrupted writer, rollback, concurrent delivery, limits and corruption passed')
