"""Read-only viewer: test only the short-lived loopback process we launch."""
from contextlib import closing, contextmanager
import base64
import hashlib
import html
import http.client
import json
import os
from pathlib import Path
import re
import select
import socket
import sqlite3
import subprocess
import sys
import tempfile
import time
from urllib.parse import urlsplit

BINARY = Path(sys.argv[1]).resolve()
ENV = dict(os.environ, XYLEM_CHECK_LEAKS='1')


def run(*args, status=0):
    out = subprocess.run([BINARY, *map(str, args)], env=ENV, capture_output=True, timeout=12)
    assert out.returncode == status and not (out.stdout if status else out.stderr), (args, out)
    return out.stdout


def append(db, session, base, rows):
    batch = db.parent / 'input'
    batch.write_text(json.dumps([1, session, rows], ensure_ascii=False), encoding='utf-8')
    assert run('append', db, base, batch).startswith(b'saved ')


@contextmanager
def launch(db, budget, session=7, *, sessions=None):
    args = ['serve', db, session, budget] if sessions is None else ['desk', db, budget, *sessions]
    proc = subprocess.Popen([BINARY, *map(str, args)], env=ENV,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        assert select.select([proc.stdout], [], [], 8)[0], 'no viewer URL'
        url = urlsplit(proc.stdout.readline().decode().strip())
        assert url.scheme == 'http' and url.hostname == '127.0.0.1' and url.port
        assert re.fullmatch(r'/[0-9a-f]{48}/', url.path)
        yield url
        # The last allowed connection has been used. Require a clean exit
        # (including the runtime leak check) with no access logs.
        stdout, stderr = proc.communicate(timeout=6)
        assert proc.returncode == 0 and not stdout and not stderr, (proc.returncode, stderr)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.communicate(timeout=5)


def get(url, tail, media='text/plain', status=200, headers=None, on_headers=None):
    with closing(http.client.HTTPConnection(url.netloc, timeout=7)) as conn:
        conn.request('GET', url.path + tail, headers=headers or {})
        response = conn.getresponse()
        assert response.status == status, (tail, response.status)
        assert response.getheader('Content-Type') == media + '; charset=utf-8'
        assert response.getheader('Connection') == 'close'
        assert response.getheader('Referrer-Policy') == 'no-referrer'
        assert response.getheader('Cache-Control') == 'no-store'
        assert response.getheader('X-Content-Type-Options') == 'nosniff'
        assert response.getheader('Cross-Origin-Resource-Policy') == 'same-origin'
        assert "frame-ancestors 'none'" in response.getheader('Content-Security-Policy')
        assert not response.getheader('Access-Control-Allow-Origin')
        assert not response.getheader('Set-Cookie')
        if on_headers:
            on_headers()
        data = response.read()
        length = response.getheader('Content-Length')
        assert length is None if media == 'text/event-stream' else length == str(len(data))
        if media == 'text/html':
            # Only the exact, constant adapter is executable. In particular
            # the database contents are never interpolated into a script.
            policy = response.getheader('Content-Security-Policy')
            script, = re.findall(rb'<script>(.*?)</script>', data, re.S)
            digest = base64.b64encode(hashlib.sha256(script).digest()).decode()
            assert f"script-src 'sha256-{digest}'; connect-src 'self';" in policy
            assert b'innerHTML' not in script and b'document.write' not in script
            assert b"new EventSource('changes?after='" in script
        if status != 200:
            assert url.path.encode() not in data and b'Time?' not in data
        return data


def events(url, rows, after, last=None, on_headers=None):
    headers = {'Origin': 'http://' + url.netloc, 'Sec-Fetch-Site': 'same-origin'}
    if last is not None:
        headers['Last-Event-ID'] = str(last)
    offset = after if last is None else last
    body = get(url, f'events?after={after}', 'text/event-stream', headers=headers, on_headers=on_headers)
    hello, *frames, sync, end = body.split(b'\n\n')
    assert hello == b'retry: 1000\n: connected' and not end
    assert len(frames) == min(64, len(rows) - offset), (len(frames), len(rows), offset)
    for i, frame in enumerate(frames, start=offset):
        data, eid = frame.split(b'\n')
        assert eid == b'id: %d' % (i + 1) and data.startswith(b'data: ')
        assert json.loads(data[6:]) == rows[i]
    assert sync == b'event: sync\ndata: %d' % (offset + len(frames))
    return frames


def markup(value):
    # Independently serialize the restricted append vocabulary. It must
    # match the offline renderer, including apostrophes and NUL display.
    if isinstance(value, str):
        return html.escape(value.replace('\0', '�')).replace('&#x27;', '&#39;')
    tag, attrs, children = value
    assert tag in ['li', 'h2', 'div', 'span', 'code', 'p']
    assert all(k in ['class', 'aria-label'] and isinstance(v, str) for k, v in attrs)
    fields = ''.join(f' {k}="{markup(v)}"' for k, v in attrs)
    inside = ''.join(map(markup, children))
    return f'<{tag}{fields}>{inside}</{tag}>'


def changes(url, rows, after=0, last=None):
    start = after if last is None else last
    headers = {'Last-Event-ID': str(last)} if last is not None else {}
    data = get(url, f'changes?after={after}', 'text/event-stream', headers=headers)
    hello, *frames, sync, end = data.decode().split('\n\n')
    assert hello == 'retry: 1000\n: connected' and not end
    assert len(frames) == min(64, len(rows) - start)
    assert sync == f'event: sync\ndata: {start + len(frames)}'
    items = []
    for pos, frame in enumerate(frames, start + 1):
        body, eid = frame.split('\n')
        assert eid == f'id: {pos}' and body.startswith('data: ')
        row, badge, count = json.loads(body[6:])
        items.append(markup(row))
        phase = {'submit': 'Streaming', 'delta': 'Streaming', 'tool': 'Waiting for tool result',
                 'returned': 'Streaming', 'finish': 'Idle', 'cancel': 'Cancelling',
                 'cancelled': 'Idle'}[rows[pos - 1][1]]
        style = 'badge' if phase == 'Idle' else 'badge pending'
        assert markup(badge) == f'<span class="{style}">{phase}</span>'
        assert count == f'{pos} accepted event' + ('s' if pos > 1 else '')
    return ''.join(items)


def presentation(db, session, rows):
    source = db.parent / 'source.json'
    source.write_text(json.dumps([1, session, rows]), encoding='utf-8')
    offline = run('view', source).decode()
    assert '<script' not in offline and 'EventSource(' not in offline
    beginning = offline.index('<main>')
    main = offline[beginning:offline.index('</body>')]
    with launch(db, 5 + (len(rows) + 63) // 64, session) as url:
        live = get(url, '', 'text/html').decode()
        assert main + '<script>' in live
        items = ''.join(changes(url, rows, i) for i in range(0, len(rows), 64))
        assert '<ol aria-label="Accepted events">' + items + '</ol>' in main
        assert items.endswith(changes(url, rows, 1, len(rows) - 2))
        get(url, 'changes?after=3', headers={'Last-Event-ID': '2'}, status=409)
        get(url, 'changes?after=3', headers={'Origin': 'null'}, status=404)
        get(url, 'changes?after=-1', status=404)


def connect(url):
    return socket.create_connection((url.hostname, url.port), timeout=7)


def raw(url, message, split=False):
    with connect(url) as sock:
        if split:
            for chunk in [message[:-4], *[bytes([b]) for b in message[-4:]]]:
                sock.sendall(chunk)
                time.sleep(0.01)
        else:
            sock.sendall(message)
        answer = b''
        while True:
            try:
                chunk = sock.recv(8192)
            except ConnectionResetError:
                return answer
            if not chunk:
                return answer
            answer += chunk


def boundaries(db, rows):
    bad = [b'Host: {host}\r\n', b'hOsT: other\r\n', b'Origin: null\r\n', b'Origin: https://{host}\r\n',
           b'Origin: http://{host}\r\norigin: http://{host}\r\n', b'Sec-Fetch-Site: cross-site\r\n',
           b'Sec-Fetch-Site: same-site\r\n', b'Sec-Fetch-Site: none\r\nsec-fetch-site: none\r\n',
           b'Content-Length: 0\r\n', b'TRANSFER-Encoding: chunked\r\n', b'Upgrade: websocket\r\n',
           b'Expect: 100-continue\r\n', b'Trailer: x\r\n', b' Host: {host}\r\n', b'Host : {host}\r\n',
           b'X:\x00\r\n', b'X:\x80\r\n', b'X:\x7f\r\n', b'X:\tthing\r\n', b'X: a\rb\r\n', b'X: a\nb\r\n',
           b'X: x\r\n' * 48, b'Last-Event-ID: 7\r\n']
    with launch(db, len(bad) + 11) as url:
        host = url.netloc.encode()
        first = b'GET ' + url.path.encode() + b'snapshot HTTP/1.1\r\n'
        prefix = first + b'Host: ' + host + b'\r\n'
        invalid = [prefix + line.replace(b'{host}', host) + b'\r\n' for line in bad] + [
            first + b'\r\n', first + b'Host: localhost\r\n\r\n', first + b'Host: 127.0.0.1\r\n\r\n',
            prefix.replace(b'GET ', b'POST ') + b'\r\n', prefix.replace(b'1.1', b'1.0') + b'\r\n',
            prefix.replace(url.path.encode(), b'/') + b'\r\n', prefix.replace(b'snapshot', b'../snapshot') + b'\r\n']
        for request in invalid:
            reply = raw(url, request)
            assert not reply or reply.startswith(b'HTTP/1.1 404 '), (request[:5], reply[:30])
            assert b'Time?' not in reply and url.path.encode() not in reply
        block = prefix + b'X:'
        exact = block.ljust(8188, b'x') + b'\r\n\r\n'
        assert raw(url, exact).startswith(b'HTTP/1.1 200 ')
        assert not raw(url, block.ljust(8192, b'x'))
        assert raw(url, prefix + b'X: x\r\n' * 47 + b'\r\n', True).startswith(b'HTTP/1.1 200 ')
        # A byte arriving regularly must not reset the request deadline.
        with connect(url) as sock:
            start = time.monotonic()
            while True:
                # A write racing the deadline may leave unread data at the
                # peer, causing TCP reset rather than EOF. Still check for
                # any response bytes, and keep the absolute deadline.
                try:
                    sock.sendall(b'G')
                except (BrokenPipeError, ConnectionResetError):
                    pass
                if select.select([sock], [], [], 0.15)[0]:
                    try:
                        assert not sock.recv(100)
                    except ConnectionResetError:
                        pass
                    break
                assert time.monotonic() - start < 5
            assert time.monotonic() - start < 5
    assert json.loads(run('read', db, 7, 0)) == [1, 7, rows]


def exercise(root):
    db = root / 'log.sqlite'
    run('serve', db, 7, 1, status=1)
    assert not db.exists()
    rows = json.loads(run())[2]
    append(db, 7, 0, rows[:3])
    append(db, 8, 0, [[1, 'submit', 0, 'different session']])
    for budget in [0, -1, 257]:
        run('serve', db, 7, budget, status=1)
    run('serve', db, 9, 1, status=1)
    with launch(db, 6) as url:
        page = get(url, '', 'text/html', headers={'Sec-Fetch-Site': 'none'})
        assert b'Waiting for tool result' in page and b'12:00' not in page and b'different session' not in page
        opening = json.loads(get(url, 'snapshot', 'application/json'))
        assert opening == [1, 7, rows[:3]]
        # Commit in the gap between the snapshot and subscription.
        append(db, 7, 3, rows[3:5])
        events(url, rows[:5], len(opening[2]))
        # This time the write happens AFTER subscription headers arrive.
        events(url, rows, 3, 5, lambda: append(db, 7, 5, rows[5:]))
        events(url, rows, 3, 9)
        events(url, rows, 0, 8)
    old = url.path
    bad_offsets = ['-1', '00', '+2', '2&after=3', '2#x', '%32', '9223372036854775808', '']
    with launch(db, 1 + len(bad_offsets) + 6) as url:
        assert old != url.path
        assert raw(url, f'GET {old} HTTP/1.1\r\nHost: {url.netloc}\r\n\r\n'.encode()).startswith(b'HTTP/1.1 404 ')
        for value in bad_offsets:
            get(url, 'events?after=' + value, status=404)
        get(url, 'events?after=10', status=409)
        for last, status in [('1', 409), ('10', 409), ('-1', 404), ('9,8', 404)]:
            get(url, 'events?after=2', status=status, headers={'Last-Event-ID': last})
        msg = f'GET {url.path}events?after=0 HTTP/1.1\r\nHost: {url.netloc}\r\nLast-Event-ID: 3\r\nlast-event-ID: 3\r\n\r\n'
        assert raw(url, msg.encode()).startswith(b'HTTP/1.1 404 ')
    boundaries(db, rows)
    presentation(db, 7, rows)
    # A scheduled clock is private to the CLI. The stream sees only
    # accepted journal events, not claims, receipts or the queue itself.
    append(db, 10, 0, rows[:2])
    f = root / 'clock.json'
    f.write_text(json.dumps([1, 10, rows[2:3]]))
    run('schedule', db, 2, f)
    with launch(db, 5, 10) as url:
        assert json.loads(get(url, 'snapshot', 'application/json')) == [1, 10, rows[:3]]
        for path in ['status', 'work', 'retry']:
            get(url, path, status=404)
        assert run('status', db, 10, 1, 2).startswith(b'Queued ')
        events(url, rows[:4], 3, on_headers=lambda: run('work', db, 10, 1, 2, 1))
    with launch(db, 1, 10) as url:
        assert json.loads(get(url, 'snapshot', 'application/json')) == [1, 10, rows[:4]]
    assert run('status', db, 10, 1, 2).startswith(b'Completed ')
    # A failed follow-up read after HTTP 200 is not a successful empty
    # page. Preserve the last applied ID, then resume once storage is back.
    with launch(db, 3, 8) as url:
        with closing(sqlite3.connect(db, isolation_level=None)) as conn:
            def interrupt():
                conn.execute('ALTER TABLE event_v1 RENAME TO offline_fixture')
            partial = get(url, 'changes?after=1', 'text/event-stream', on_headers=interrupt)
            assert partial == b'retry: 1000\n: connected\n\n'
            get(url, 'changes?after=1', status=503)
            conn.execute('ALTER TABLE offline_fixture RENAME TO event_v1')
        tail = [[1, 'delta', 1, 'back online'], [1, 'finish', 1, '']]
        append(db, 8, 1, tail)
        assert 'back online' in changes(url, [[1, 'submit', 0, 'different session']] + tail, 1)
    # Halfway through a page, go away, reconnect with the last completed ID
    # and ensure the rest starts there. No ID is advanced by sync notices.
    g = 2**63 - 1
    text = '\'"&💬\r\nid: 900\n\nevent: sync\n\x00</script>\u2028' + 'x' * 12000
    large = [[g, 'submit', 0, text]] + [[g, 'delta', i, text] for i in range(1, 70)]
    append(db, 9, 0, large)
    presentation(db, 9, large)
    with launch(db, 5, 9) as url:
        events(url, large, 0)
        with connect(url) as sock:
            sock.sendall(f'GET {url.path}events?after=0 HTTP/1.1\r\nHost: {url.netloc}\r\n\r\n'.encode())
            data = b''
            while b'\nid: 31\n\n' not in data:
                part = sock.recv(2048)
                assert part
                data += part
        events(url, large, 0, 31)
        events(url, large, 64)
        assert json.loads(get(url, 'snapshot', 'application/json')) == [1, 9, large]
    # A reader that never drains a large page must not own the sole
    # worker indefinitely. Hold the socket open until another request wins.
    with launch(db, 2, 9) as url:
        with socket.socket() as slow:
            slow.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1024)
            slow.settimeout(7)
            slow.connect((url.hostname, url.port))
            slow.sendall(f'GET {url.path} HTTP/1.1\r\nHost: {url.netloc}\r\n\r\n'.encode())
            assert slow.recv(16).startswith(b'HTTP/1.1 200')
            get(url, 'events?after=999', status=409)
    with launch(db, 2) as url:
        with closing(sqlite3.connect(db, isolation_level=None)) as conn:
            conn.execute('DELETE FROM event_v1 WHERE session=7 AND pos=2')
        get(url, 'snapshot', status=503)
        get(url, 'events?after=1', status=503)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp))
    print('session preview: bounded HTTP, isolation, live vs offline view, SSE handoff, reconnect, pagination, restart and corruption passed')
