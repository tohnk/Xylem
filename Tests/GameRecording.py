"""Run the actual input handlers and replay the saved tape without devices."""
from copy import deepcopy
import json
import os
import random
from pathlib import Path
import subprocess
import sys
import tempfile

BINARY = Path(sys.argv[1]).resolve()
ENV = dict(os.environ, XYLEM_CHECK_LEAKS='1')


def run(*args, status=0, error=None):
    proc = subprocess.run([BINARY, *args], env=ENV, capture_output=True, timeout=15)
    assert proc.returncode == status, (args, proc.returncode, proc.stderr)
    if status == 0:
        assert not proc.stderr, proc.stderr
        return proc.stdout
    expected = error or (b'invalid or unreadable recording' if status == 1 else b'usage: snake')
    assert not proc.stdout and proc.stderr.startswith(expected), proc


# Independent, immutable snapshots. No use of the inspector's answer or a
# saved state as a starting point. Keep signed 64-bit RNG bits exact.
MASK = 2**64 - 1
DIRECTIONS = {'right': (1, 0), 'up': (0, -1), 'left': (-1, 0), 'down': (0, 1)}


def spawn(bits, body):
    bits = (bits + 0x9e3779b97f4a7c15) & MASK
    x = (bits ^ (bits >> 30)) * 0xbf58476d1ce4e5b9 & MASK
    x = (x ^ (x >> 27)) * 0x94d049bb133111eb & MASK
    start = ((x ^ (x >> 31)) >> 1) % 320
    for offset in range(321):
        tile = (start + offset) % 320
        food = [tile % 20, tile // 20]
        if food not in body:
            break
    return food, bits - 2**64 if bits >= 2**63 else bits


def initial(seed, best=0):
    body = [[10, 8], [9, 8], [8, 8]]
    food, bits = spawn(seed, body)
    return [body, 'right', 'right', food, 0, best, 'playing', 0, bits]


def advance(state, msg):
    body, direction, queued, food, score, best, phase, moves, bits = state
    if isinstance(msg, list):
        return initial(msg[1], best)
    if msg in DIRECTIONS:
        # Always resolve against current motion, not a pending turn.
        opposite = tuple(-n for n in DIRECTIONS[msg])
        queued = direction if DIRECTIONS[direction] == opposite else msg
    elif msg == 'pause':
        phase = {'playing': 'paused', 'paused': 'playing', 'over': 'over'}[phase]
    elif phase == 'playing':
        moves += 1
        direction = queued
        dx, dy = DIRECTIONS[direction]
        x, y = body[0][0] + dx, body[0][1] + dy
        ate = [x, y] == food
        kept = body if ate else body[:-1]
        if not (0 <= x < 20 and 0 <= y < 16) or [x, y] in kept:
            phase = 'over'
        else:
            body = [[x, y]] + kept
            if ate:
                score += 10
                best = max(score, best)
                food, bits = spawn(bits, body)
                if len(body) == 320:
                    phase = 'over'
    return [body, direction, queued, food, score, best, phase, moves, bits]


def recording(seed, events):
    states, ticks = [initial(seed)], [0]
    for i, event in enumerate(events, 1):
        states.append(advance(states[-1], event))
        if event == 'tick':
            ticks.append(i)
    return [1, seed, events, states[-1]], states, ticks


def pixel(path, cell):
    data = path.read_bytes()
    assert data[:2] == b'BM' and len(data) == 54 + 640 * 480 * 4
    # 32-bit bottom-up BMP. Use a point in the head clear of the eyes.
    x, y = 16 + 24 * cell[0] + 10, 48 + 24 * cell[1] + 12
    start = 54 + 4 * ((479 - y) * 640 + x)
    return data[start+2], data[start+1], data[start]


def inspect_all(path, seed, events, rng):
    tape, states, ticks = recording(seed, events)
    path.write_text(json.dumps(tape))
    queries = [('--input', i, i) for i in range(len(states))]
    queries += [('--tick', n, i) for n, i in enumerate(ticks)]
    rng.shuffle(queries)
    for base in range(0, len(queries), 256):
        batch = queries[base:base+256]
        opts = [arg for mode, n, _ in batch for arg in (mode, str(n))]
        result = json.loads(run('--inspect', path, *opts))
        assert result['inputs'] == len(events) and result['ticks'] == len(ticks)-1
        assert len(result['samples']) == len(batch)
        for (mode, n, i), sample in zip(batch, result['samples']):
            assert sample == [i, states[i]], (mode, n, sample, i, states[i])
    return len(queries)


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

    # Validate the *whole* input, even for an initial-state-only query.
    bmp = path.with_name('still.bmp')
    opts = ('--input', '0', '--bmp', bmp)
    rejected = [*doc[:3], [*ending[:-1], ending[-1] + 1]]
    for invalid in [rejected, [1, 339, messages + ['bad'], ending],
                    [1, 339, ['right'] + turns + messages, ending]]:
        path.write_text(json.dumps(invalid))
        run('--inspect', path, *opts, status=1)
        assert not bmp.exists()
    # Maximum tape: hit the exact boundary, both sides of it, the initial
    # state, and visit the last checkpoint a second time in the same query.
    path.write_text(json.dumps([1, 339, turns + messages, ending]))
    samples = json.loads(run('--inspect', path, '--input', '65536', '--input', '65535',
                             '--input', '0', '--tick', '6', '--input', '65472'))
    _, states, ticks = recording(339, messages)
    assert states[-1] == ending
    assert samples['samples'] == [[65536, ending], [65535, states[-2]], [0, states[0]],
                                  [65536, ending], [65472, states[0]]]
    path.write_bytes(sample)
    assert json.loads(run('--inspect', path)) == {'inputs': 13, 'ticks': 6, 'samples': []}
    for bad in [('--tick',), ('--tick', '7'), ('--input', '14'), ('--tick', '-1'),
                ('--input', '01'), ('--input', '0.0'), ('--input', str(2**63)),
                ('--input', '0', '--input', '99'), ('--input', '0') * 257,
                ('--bmp', bmp), ('--input', '1', '--tick', '1', '--bmp', bmp)]:
        run('--inspect', path, *bad, status=2, error=b'invalid inspection')
        assert not bmp.exists()
    for mode, k, i in [('--input', 0, 0), ('--tick', 1, 1), ('--tick', 6, 13)]:
        still = json.loads(run('--inspect', path, mode, str(k), '--bmp', bmp))
        assert still['samples'] == [[i, states[i]]]
        r, g, b = pixel(bmp, states[i][0][0])
        assert g > 150 and g > r and g > b
        r, g, b = pixel(bmp, states[i][3])
        assert r > 150 and r > g and r > b
        bmp.unlink()
    run('--inspect', path, '--tick', '0', '--bmp', path, status=1, error=b'cannot render')
    assert path.read_bytes() == sample
    run('--inspect', path, '--tick', '0', '--bmp', path / 'missing', status=1, error=b'cannot render')

    rng = random.Random(75)
    queries = inspect_all(path, 339, [], rng) + inspect_all(path, 339, messages, rng)
    # Check every cursor, not just those that change a visible field. Cross
    # checkpoints with queued turns, ignored moves, a crash and seeded restarts.
    events = ['tick'] * 62 + ['pause', ['restart', 339], 'tick', 'up', 'left', 'tick']
    for _ in range(8192 if '--extended' in sys.argv else 384):
        events.append(rng.choice(['tick'] * 7 + ['pause'] + list(DIRECTIONS) + [
            ['restart', rng.choice([-(2**63), 2**63-1, 339, rng.randrange(-2**63, 2**63)])]]))
    queries += inspect_all(path, -(2**63), events, rng)
print(f'Snake: capture, validation, tape limits, BMP and {queries} sequential model comparisons passed')
