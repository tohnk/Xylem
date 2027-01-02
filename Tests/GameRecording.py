"""Run the actual input handlers and replay the saved tape without devices."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BINARY = Path(sys.argv[1]).resolve()
ENV = dict(os.environ, XYLEM_CHECK_LEAKS='1')


def run(*args, status=0):
    proc = subprocess.run([BINARY, *args], env=ENV, capture_output=True, timeout=15)
    assert proc.returncode == status, (args, proc.returncode, proc.stderr)
    if status == 0:
        assert not proc.stderr, proc.stderr
        return proc.stdout
    assert not proc.stdout and proc.stderr.startswith(
        b'invalid or unreadable recording' if status == 1 else b'usage: snake'), proc


sample = run('--headless', '--record')
assert sample == run('--record', '--headless')
assert run('--replay', status=2) is None
doc = json.loads(sample)
messages = ['tick', 'tick', 'up', 'pause', 'tick', 'pause', 'tick', ['restart', 99],
            'down', 'tick', ['restart', 7], 'up', 'tick']
ending = [[[10, 7], [10, 8], [9, 8]], 'up', 'up', [3, 2], 0, 10, 'playing', 1, -7046029254386353124]
assert doc == [1, 339, messages, ending], doc
summary = b'replay_ok:score=0:best=10:ticks=1:status=Playing\n'

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / 'game.json'
    run('--replay', path, status=1)

    def check(data, valid=False):
        path.write_bytes(data if isinstance(data, bytes) else json.dumps(data).encode())
        result = run('--replay', path, status=0 if valid else 1)
        if valid:
            assert result == summary, result

    check(sample, valid=True)
    # All fields matter, even if the summary (and the head) would match.
    for i, changed in enumerate([[[10, 7]], 'left', 'down', [4, 2], 1, 11, 'over', 2, ending[8] + 1]):
        bad = deepcopy(doc)
        bad[3][i] = changed
        check(bad)
    for bad in [b'', b'\xff', sample[:-2], sample + b'[]', doc[:-1], doc + [None],
                [2, *doc[1:]], [1, True, *doc[2:]], [1, 339.0, *doc[2:]],
                [1, 339, messages[:-1], ending]]:
        check(bad)
    for invalid in [None, 'eat', [], ['restart', 99, 99], ['restart', 9.5],
                    ['restart', 2**63], ['restart', -(2**63)-1]]:
        # If silently skipped, these would reproduce the expected ending.
        check([1, 339, [invalid] + messages, ending])
    check(sample.ljust(3 * 1024**2), valid=True)
    check(sample.ljust(3 * 1024**2 + 1))
    # Repeated queued turns don't change the first tick. Only the message
    # limit distinguishes these two otherwise replayable logs.
    turns = ['right'] * (65536 - len(messages))
    check([1, 339, turns + messages, ending], valid=True)
    check([1, 339, ['right'] + turns + messages, ending])
print('Snake: headless capture, replay, data validation and tape limits passed')
