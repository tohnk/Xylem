"""The synthetic clock is an SQL receipt. Test process crashes, not just pure steps."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import json
import sqlite3
import subprocess
import tempfile

from SessionStore import BINARY, ENV, doc, fixture, interrupt, run

SUBMIT = [1, 'submit', 0, 'time?']
CLOCK = [1, 'tool', 1, 'clock']
ANSWER = [1, 'returned', 1, '12:00']
CANCEL = [1, 'cancel', 0, '']
ACK = [1, 'cancelled', 0, '']
DENIED = 'attempt conflict; check status'


def receipt(db, s, gen=1, frame=1):
    return db.execute('SELECT attempt,result FROM clock_v1 WHERE session=? AND generation=? AND frame=?',
                      (s, gen, frame)).fetchall()


def check(path, key, stage, attempt=1):
    s, g, f = key
    expected = f'{stage} session={s} generation={g} frame={f} attempt={attempt}'
    assert run('status', path, *key) == expected
    with closing(sqlite3.connect(path)) as db:
        ticked = stage in ('Recorded', 'Completed', 'StoppedAfterTick')
        assert receipt(db, *key) == ([(attempt, '12:00')] if ticked else [])


def crash_boundaries(root, path, db):
    key = (7, 1, 1)
    first = fixture(root / 'first', 7, [SUBMIT])
    schedule = ('schedule', path, 1, fixture(root / 'tool', 7, [CLOCK]))
    submit = ('append', path, 0, first)
    work = ('work', path, *key, 1)
    read = ('read', path, 7, 0)
    run(*submit)
    interrupt(db, schedule, 'INSERT ON task_v1', lambda: run(*read) == doc(7, [SUBMIT]))
    assert run(*read) == doc(7, [SUBMIT])
    assert run('status', path, *key, status=1) == 'no scheduled clock'
    # Failure at commit, after staging BOTH the event and the ticket.
    db.execute('CREATE TABLE late (k INTEGER REFERENCES session_v1(session) DEFERRABLE INITIALLY DEFERRED)')
    db.execute('CREATE TRIGGER fail AFTER INSERT ON task_v1 BEGIN INSERT INTO late VALUES(12345); END')
    assert run(*schedule, status=1) == 'database error'
    db.execute('DROP TRIGGER fail')
    assert run(*read) == doc(7, [SUBMIT])
    with ThreadPoolExecutor(4) as pool:
        replies = list(pool.map(lambda _: run(*schedule), range(4)))
        assert replies.count('saved session=7 cursor=2') == 1
        assert replies.count('duplicate session=7 cursor=2') == 3
    check(path, key, 'Queued')
    # Each interrupted worker has its own connection. Observe the committed
    # state from a separate read-only process while it holds the writer lock.
    def stop(args, trigger, stage, n=1):
        interrupt(db, args, trigger, lambda: run('status', path, *key).startswith(stage + ' '))
        check(path, key, stage, n)
        assert run(*read) == doc(7, [SUBMIT, CLOCK])
        assert run(*schedule) == 'duplicate session=7 cursor=2'
        assert run('append', path, 2, fixture(root / 'fake', 7, [ANSWER]), status=1) == DENIED

    stop(work, 'UPDATE ON task_v1 WHEN NEW.stage=1', 'Queued')
    assert run('retry', path, *key, 1, status=1) == DENIED
    stop(work, 'INSERT ON clock_v1', 'Uncertain')
    assert run(*work, status=1) == DENIED
    assert run('recover', path, *key, 1, status=1) == DENIED
    assert run('retry', path, *key, 1).startswith('Queued ')
    check(path, key, 'Queued', 2)
    for cmd in ['retry', 'work', 'recover']:
        assert run(cmd, path, *key, 1, status=1) == DENIED
    stop(('work', path, *key, 2), 'INSERT ON event_v1 WHEN NEW.pos=3', 'Recorded', 2)
    for cmd, n in [('retry', 2), ('work', 2), ('recover', 1)]:
        assert run(cmd, path, *key, n, status=1) == DENIED
    # A publication commit failure cannot consume the receipt or advance
    # the task alone. Repeating a successful publication emits no new row.
    db.execute('CREATE TRIGGER fail AFTER INSERT ON event_v1 BEGIN INSERT INTO late VALUES(12345); END')
    recover = ('recover', path, *key, 2)
    assert run(*recover, status=1) == 'database error'
    db.execute('DROP TRIGGER fail')
    check(path, key, 'Recorded', 2)
    assert run(*read) == doc(7, [SUBMIT, CLOCK])
    with ThreadPoolExecutor(5) as pool:
        replies = list(pool.map(lambda _: run(*recover), range(5)))
        assert all(r == replies[0] and r.startswith('Completed ') for r in replies)
    check(path, key, 'Completed', 2)
    assert run(*read) == doc(7, [SUBMIT, CLOCK, ANSWER])
    assert run(*schedule) == 'duplicate session=7 cursor=3'
    assert run('recover', path, 7, 2, 1, 2, status=1) == 'no scheduled clock'
    assert run('recover', path, 7, 1, 2, 2, status=1) == 'no scheduled clock'
    # A new tool in the same generation cannot inherit the last receipt.
    run('schedule', path, 3, fixture(root / 'another', 7, [[1, 'tool', 2, 'clock']]))
    assert run(*recover) == replies[0]
    check(path, (7, 1, 2), 'Queued')
    # A corrupt, inconsistent or absent clock row is not grounds for retry.
    for edit in ["UPDATE clock_v1 SET result='noon' WHERE session=7", 'UPDATE clock_v1 SET attempt=1 WHERE session=7',
                 'UPDATE task_v1 SET pos=1 WHERE session=7 AND frame=1']:
        db.execute(edit)
        assert run('status', path, *key, status=1) == 'corrupt session'
        db.execute("UPDATE clock_v1 SET result='12:00',attempt=2 WHERE session=7")
        db.execute('UPDATE task_v1 SET pos=2 WHERE session=7 AND frame=1')
    db.execute('DELETE FROM clock_v1 WHERE session=7 AND frame=1')
    assert run(*recover, status=1) == 'corrupt session'
    assert run('retry', path, *key, 2, status=1) == 'corrupt session'
    check(path, (7, 1, 2), 'Queued')


def cancellations(root, path, db):
    for s, stage, trigger in [(10, 'Queued', None), (11, 'Uncertain', 'INSERT ON clock_v1'),
                              (12, 'Recorded', 'INSERT ON event_v1')]:
        key = (s, 1, 1)
        write = root / 'write'
        run('append', path, 0, fixture(write, s, [SUBMIT]))
        run('schedule', path, 1, fixture(write, s, [CLOCK]))
        if trigger:
            db.execute(f"CREATE TRIGGER fail BEFORE {trigger} BEGIN SELECT raise(ABORT, 'stop'); END")
            assert run('work', path, *key, 1, status=1) == 'database error'
            db.execute('DROP TRIGGER fail')
        check(path, key, stage)
        stop = ('append', path, 2, fixture(write, s, [CANCEL, ACK]))
        db.execute('CREATE TRIGGER fail BEFORE INSERT ON event_v1 WHEN NEW.pos=4 BEGIN SELECT raise(IGNORE); END')
        assert run(*stop, status=1) == 'corrupt session'
        db.execute('DROP TRIGGER fail')
        check(path, key, stage)
        assert run(*stop).startswith('saved ')
        assert run(*stop).startswith('duplicate ')
        check(path, key, 'StoppedAfterTick' if stage == 'Recorded' else 'Stopped')
        # Same frame, new generation. Nothing the old worker does may
        # publish a result into the new generation or discard a receipt.
        next_submit = [2, 'submit', 0, 'new']
        next_tool = [2, 'tool', 1, 'clock']
        run('append', path, 4, fixture(write, s, [next_submit]))
        run('schedule', path, 5, fixture(write, s, [next_tool]))
        for cmd in ['retry', 'work', 'recover']:
            assert run(cmd, path, *key, 1, status=1) == DENIED
        check(path, (s, 2, 1), 'Queued')
        assert run('read', path, s, 0) == doc(s, [SUBMIT, CLOCK, CANCEL, ACK, next_submit, next_tool])


def race_cancellation(root, path, db):
    # Competing writers may take either order. Completing the ticket must
    # lose the old-base cancellation, and vice versa. Never accept both.
    def invoke(args):
        proc = subprocess.run([BINARY, *map(str, args)], env=ENV, capture_output=True, timeout=15)
        assert proc.returncode in (0, 1) and not (proc.stdout if proc.returncode else proc.stderr), proc
        return proc.returncode, (proc.stderr or proc.stdout).decode().strip()

    f = root / 'race'
    for s, action in [(30, 'work'), (31, 'recover')]:
        key = (s, 1, 1)
        run('append', path, 0, fixture(f, s, [SUBMIT]))
        run('schedule', path, 1, fixture(f, s, [CLOCK]))
        if action == 'recover':
            db.execute("CREATE TRIGGER fail BEFORE INSERT ON event_v1 BEGIN SELECT raise(ABORT, 'stop'); END")
            assert run('work', path, *key, 1, status=1) == 'database error'
            db.execute('DROP TRIGGER fail')
            check(path, key, 'Recorded')
        cmd = (action, path, *key, 1)
        cancel = ('append', path, 2, fixture(f, s, [CANCEL, ACK]))
        with ThreadPoolExecutor(2) as pool:
            command, stopping = pool.map(invoke, [cmd, cancel])
        if command[0] == 0:
            assert command[1].startswith('Completed ') and stopping == (1, 'batch conflict')
            check(path, key, 'Completed')
            assert run('read', path, s, 2) == doc(s, [ANSWER])
        else:
            assert command == (1, DENIED) and stopping == (0, f'saved session={s} cursor=4')
            stage = run('status', path, *key).split()[0]
            assert stage == 'StoppedAfterTick' or (action == 'work' and stage == 'Stopped')
            check(path, key, stage)
            assert run('read', path, s, 2) == doc(s, [CANCEL, ACK])


def admission(root, path):
    f = root / 'batch'
    run('append', path, 0, fixture(f, 9, [SUBMIT, CLOCK]))
    assert run('schedule', path, 1, fixture(f, 9, [CLOCK]), status=1) == 'no scheduled clock'
    assert run('work', path, 9, 1, 1, 1, status=1) == 'no scheduled clock'
    assert run('append', path, 2, fixture(f, 9, [ANSWER])).startswith('saved ')
    for rows in [[], [SUBMIT, CLOCK], [ANSWER], [[1, 'tool', 1, 'clock\0']], [[1, 'tool', 1, 'other']]]:
        assert run('schedule', path, 0, fixture(f, 9, rows), status=1) == 'batch conflict'
    s, g = -(2**63), 2**63 - 1
    run('append', path, 0, fixture(f, s, [[g, 'submit', 0, 'hi']]))
    run('schedule', path, 1, fixture(f, s, [[g, 'tool', 1, 'clock']]))
    def worker(_):
        out = subprocess.run([BINARY, 'work', path, str(s), str(g), '1', '1'], env=ENV, capture_output=True, timeout=15)
        if out.returncode == 0:
            assert out.stdout.startswith(b'Completed ') and not out.stderr
            return True
        assert out.returncode == 1 and not out.stdout and out.stderr.decode().strip() == DENIED, out
        return False
    with ThreadPoolExecutor(5) as pool:
        assert sum(pool.map(worker, range(5))) == 1
    check(path, (s, g, 1), 'Completed')
    assert run('read', path, s, 2) == doc(s, [[g, 'returned', 1, '12:00']])
    # Never schedule with no room left to record the outcome.
    full = [SUBMIT] + [[1, 'delta', i, ''] for i in range(1, 1022)]
    run('append', path, 0, fixture(f, 22, full))
    assert run('schedule', path, 1022, fixture(f, 22, [[1, 'tool', 1022, 'clock']]), status=1) == 'session limit exceeded'
    assert run('read', path, 22, 1022) == doc(22, [])


def receipt_space(root, path):
    # Fill 64 rows up to the byte reservation boundary. Use a maximum-width
    # generation number and confirm there is room for a return and finish.
    g = 2**63 - 1
    f = root / 'capacity'
    for session, remaining in [(40, 255), (41, 256)]:
        rows = [[g, 'submit', 0, '']] + [[g, 'delta', i, ''] for i in range(1, 64)]
        for i, row in enumerate(rows):
            size = 16384 - (remaining if i == 0 else 0)
            row[-1] = 'x' * (size - len(json.dumps(row, separators=(',', ':'))))
        run('append', path, 0, fixture(f, session, rows))
        schedule = ('schedule', path, 64, fixture(f, session, [[g, 'tool', 64, 'clock']]))
        if remaining < 256:
            assert run(*schedule, status=1) == 'session limit exceeded'
            assert run('read', path, session, 64) == doc(session, [])
        else:
            run(*schedule)
            run('work', path, session, g, 64, 1)
            finish = [g, 'finish', 64, '']
            run('append', path, 66, fixture(f, session, [finish]))
            assert run('read', path, session, 65) == doc(session, [[g, 'returned', 64, '12:00'], finish])


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    path = root / 'worker.sqlite'
    with closing(sqlite3.connect(path, isolation_level=None)) as db:
        crash_boundaries(root, path, db)
        cancellations(root, path, db)
        race_cancellation(root, path, db)
        admission(root, path)
        receipt_space(root, path)
        assert not db.execute('PRAGMA foreign_key_check').fetchall()
        assert db.execute('PRAGMA integrity_check').fetchone() == ('ok',)
print('session attempts: interrupted schedule/claim/tick/publication, recovery, cancellation, isolation and races passed')
