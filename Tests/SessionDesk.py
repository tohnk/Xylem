"""Read-only multi-session navigation. Only use fresh synthetic journals."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
from pathlib import Path
import re
import sqlite3
import tempfile
from threading import Event

from SessionPreview import append, get, launch, markup, raw, run

FIXTURES = Path(__file__).resolve().parents[1] / 'examples/session_engine/fixtures/desk'
LOW, HIGH = -2**63, 2**63 - 1
IDS = [63, 57, 82, 41, LOW, 0, -9, HIGH]


def status(row):
    style, name = {'submit': ('streaming', 'Streaming'), 'delta': ('streaming', 'Streaming'),
                   'returned': ('streaming', 'Streaming'), 'tool': ('waiting', 'Awaiting tool'),
                   'cancel': ('waiting', 'Cancelling'), 'cancelled': ('stopped', 'Cancelled'),
                   'finish': ('complete', 'Completed')}[row[1]]
    return f'<span class="badge {style}">{name}</span>'


def timeline(page):
    items, = re.findall('<ol aria-label="Accepted events">(.*?)</ol>', page, re.S)
    return items


def page(url, db, ids, slot):
    key = ids[slot]
    doc = get(url, str(slot), 'text/html').decode()
    assert f'<h1>Session {key}</h1>' in doc and 'unlisted journal' not in doc
    assert '<img' not in doc and '<form' not in doc and url.path not in doc
    assert re.findall(r'<a href="(\d+)" aria-current="page">', doc) == [str(slot)]
    assert re.findall(r'<a href="(.*?)"', doc) == list(map(str, range(len(ids))))
    assert re.findall(r'<span class="sid">(.*?)</span>', doc) == list(map(str, ids))
    with closing(sqlite3.connect(db.as_uri() + '?mode=ro', uri=True)) as conn:
        for session in ids:
            rows = [json.loads(v) for v, in conn.execute(
                'SELECT payload FROM event_v1 WHERE session=? ORDER BY pos', (session,))]
            assert status(rows[-1]) + f'<span class="sid">{session}</span>' in doc
            if session == key:
                journal = run('read', db, key, 0)
                assert json.loads(journal) == [1, key, rows]
                source = db.parent / 'selected.json'
                source.write_bytes(journal)
                assert status(rows[-1]) + '<span class="count">' in doc
                assert timeline(doc) == timeline(run('view', source).decode())
    return doc


def follow(url, ids, slot, rows, after, last=None, commit=None):
    key = ids[slot]
    headers = {} if last is None else {'Last-Event-ID': f'{key}:{last}'}
    response = get(url, f'{slot}/changes?after={after}', 'text/event-stream', headers=headers, on_headers=commit)
    hello, *frames, sync, end = response.decode().split('\n\n')
    assert hello == 'retry: 1000\n: connected' and not end
    start = after if last is None else last
    assert len(frames) == min(64, len(rows) - start)
    assert sync == f'event: sync\ndata: {key}:{start + len(frames)}'
    items = []
    for i, frame in enumerate(frames, start + 1):
        data, eid = frame.split('\n')
        assert eid == f'id: {key}:{i}' and data.startswith('data: ')
        item, badge, count = json.loads(data[6:])
        assert markup(badge) == status(rows[i - 1])
        assert count == f'{i} accepted event' + ('s' if i > 1 else '')
        items.append(markup(item))
    return ''.join(items)


def boundaries(db):
    for args in [(1,), (1, 'x'), (1, 41, 41), (1, 41, HIGH + 1), (1, *IDS, 7), ('x', 41)]:
        run('desk', db, *args, status=2)
    for args in [(1, 41, 5), (257, 41), (0, 41), (-1, 41)]:
        run('desk', db, *args, status=1)
    paths = ['snapshot', 'events?after=0', 'changes?after=0', '0/snapshot', '1/events?after=0', '1/work',
             '1/', '1/0', '../0', '00', '-1', '8', '63', '7/changes?after=01', '0/changes?after=-1']
    bad = ['57:2', '2', '63:-1', '+63:2', '063:2', '63:02', '63:1:1', '63:', '63:0,63:1', f'63:{HIGH+1}']
    with launch(db, len(paths) + len(bad) + 7, sessions=IDS) as url:
        for path in paths:
            assert get(url, path, status=404) == b'Not found.\n'
        watch = '0/changes?after=2'
        for last in bad:
            get(url, watch, headers={'Last-Event-ID': last}, status=404)
        for last in ['63:1', '63:3']:
            get(url, watch, headers={'Last-Event-ID': last}, status=409)
        get(url, '0/changes?after=3', status=409)
        get(url, '0', headers={'Last-Event-ID': '63:2'}, status=404)
        get(url, '1', headers={'Sec-Fetch-Site': 'cross-site'}, status=404)
        get(url, watch, headers={'Origin': 'null'}, status=404)
        request = (f'GET {url.path}{watch} HTTP/1.1\r\nHost: {url.netloc}\r\n'
                   'Last-Event-ID: 63:2\r\nLast-Event-ID: 63:2\r\n\r\n')
        assert raw(url, request.encode()).startswith(b'HTTP/1.1 404 ')
    with launch(db, 3, 63) as url:
        get(url, '0', status=404)
        get(url, '0/changes?after=0', status=404)
        get(url, 'changes?after=0', headers={'Last-Event-ID': '63:1'}, status=404)


def navigation(db, logs):
    with closing(sqlite3.connect(db.as_uri() + '?mode=ro', uri=True)) as conn:
        before = list(conn.iterdump())
        with launch(db, 1 + 2 * len(IDS), sessions=IDS) as url:
            home = get(url, '', 'text/html').decode()
            assert '<span class="topic">' + markup('"<&\0' + '💬' * 43 + '…') + '</span>' in home
            assert 'Untitled session' in home and 'second line' not in home and 'tick 2' not in home
            for i, key in enumerate(IDS):
                doc = page(url, db, IDS, i)
                if i == 0:
                    assert home == doc
                assert follow(url, IDS, i, logs[key], 0) == timeline(doc)
        assert list(conn.iterdump()) == before
    old = url.path
    with launch(db, 8, sessions=IDS) as url:
        assert old != url.path
        assert raw(url, f'GET {old}1 HTTP/1.1\r\nHost: {url.netloc}\r\n\r\n'.encode()).startswith(b'HTTP/1.1 404 ')
        # Both start at 2. A commit to the old selection is not the next
        # event of the new one, even when both advance during one response.
        first = timeline(page(url, db, IDS, 1))
        more = [[1, 'delta', i, f'frame {i} \r\n\nid: 63:4\n</script>\x00'] for i in range(2, 132)]
        more.append([1, 'finish', 131, ''])
        rows = logs[57] + more

        def commit():
            append(db, 63, 2, [[1, 'returned', 1, 'previous session only']])
            append(db, 57, 2, more)

        first += follow(url, IDS, 1, rows, 2, commit=commit)
        first += follow(url, IDS, 1, rows, 2, 66)
        first += follow(url, IDS, 1, rows, 130)
        assert first == timeline(page(url, db, IDS, 1)) and 'previous session only' not in first
        old_doc = page(url, db, IDS, 0)
        assert 'previous session only' in old_doc and 'frame 131' not in old_doc
        assert follow(url, IDS, 1, rows, 131, len(rows)) == ''
    with launch(db, 4, sessions=[HIGH, LOW]) as url:
        for i, key in enumerate([HIGH, LOW]):
            tail = follow(url, [HIGH, LOW], i, logs[key], 0, 1)
            assert tail and timeline(page(url, db, [HIGH, LOW], i)).endswith(tail)


def unavailable(db):
    with launch(db, 5, sessions=[57, 63]) as url, closing(sqlite3.connect(db, isolation_level=None)) as conn:
        def interrupt():
            conn.execute('ALTER TABLE event_v1 RENAME TO offline')
        stream = get(url, '1/changes?after=3', 'text/event-stream', on_headers=interrupt)
        assert stream == b'retry: 1000\n: connected\n\n'
        get(url, '1/changes?after=3', status=503)
        conn.execute('ALTER TABLE offline RENAME TO event_v1')
        assert b'id: 63:3\n\n' in get(url, '1/changes?after=2', 'text/event-stream')
        conn.execute('DELETE FROM event_v1 WHERE session=57 AND pos=1')
        get(url, '1', status=503)  # even an unselected corrupt log fails the whole page
        get(url, '0/changes?after=1', status=503)
    # A foreign SQLite writer may delete the WAL side files on close.
    # Reopen via the *writer*, not a writable fallback in the reader.
    assert run('append', db, 0, FIXTURES / '63.json').startswith(b'duplicate ')
    run('desk', db, 1, 63, 57, status=1)
    with launch(db, 1, sessions=[63]) as url:
        assert 'previous session only' in page(url, db, [63], 0)


def snapshot(db):
    # In this fixture only, replace every topic atomically during reads.
    # A page must never mix different commits across its eight slots.
    for key in IDS:
        append(db, key, 0, [[1, 'submit', 0, 'commit 0']])

    ready, done = Event(), Event()

    def writer():
        with closing(sqlite3.connect(db, isolation_level=None)) as conn:
            for i in range(1, 500):
                conn.execute('UPDATE event_v1 SET payload=?', (json.dumps([1, 'submit', 0, f'commit {i}']),))
                ready.set()
                if done.wait(0.001):
                    return

    with closing(sqlite3.connect(db)) as conn, launch(db, 24, sessions=IDS) as url, ThreadPoolExecutor(1) as pool:
        assert conn.execute('PRAGMA journal_mode').fetchone() == ('wal',)
        pending = pool.submit(writer)
        try:
            assert ready.wait(5), 'no committed snapshot'
            for i in range(24):
                page = get(url, str(i % 8), 'text/html')
                stamps = re.findall(rb'commit (\d+)<', page)
                assert len(stamps) == 9 and len(set(stamps)) == 1, stamps
        finally:
            done.set()
            pending.result()


def exercise(root):
    db = root / 'test.sqlite'
    run('desk', db, 3, 41, status=1)
    assert not db.exists()
    logs = {}
    for key in IDS[:4]:
        source = FIXTURES / f'{key}.json'
        logs[key] = json.loads(source.read_bytes())[2]
        run('append', db, 0, source)
    for key, title in [(LOW, '"<&\0' + '💬' * 48), (0, '  '), (-9, '</a><img>'), (HIGH, 'A\rsecond line')]:
        logs[key] = [[HIGH, 'submit', 0, title + '\nsecond line'], [HIGH, 'delta', 1, str(key)]]
        append(db, key, 0, logs[key])
    append(db, 7, 0, [[1, 'submit', 0, 'unlisted journal']])
    boundaries(db)
    navigation(db, logs)
    unavailable(db)
    snapshot(root / 'atomic.sqlite')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp))
    print('session desk: scoped replay, CLI/SQLite parity, allowlist, navigation, recovery and atomic pages passed')
