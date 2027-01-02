# Snake: replay the simulation, not the devices

From the repository root on macOS, after `lake build xylem`:

```sh
mkdir -p out
.lake/build/bin/xylem verify --coverage examples/snake/src/Main.xy
.lake/build/bin/xylem build examples/snake/src/Main.xy -o out/snake
out/snake --headless
out/snake
```

Use the arrows or WASD to turn, Space to pause or resume, R to restart,
Enter to restart after game over, and Escape to close. The headless path
needs no window or audio stream. It compares the full state of a scripted
run to replay, checks pixels and sound data, and writes `out/snake_frame.qoi`.
It can use the CPU fallback if Metal is unavailable.

## Record and replay

```sh
# Without a window or devices: generate a repeatable keyboard and mouse run.
out/snake --headless --record > out/scripted.json
out/snake --replay out/scripted.json
# replay_ok:score=0:best=10:ticks=1:status=Playing

# Record your own game: close the window or press Escape to finish.
out/snake --record > out/game.json
out/snake --replay out/game.json
```

`--record` is opt-in and writes **one JSON document on normal exit**. Shell
redirection truncates a file before launch, so use a new file. A crash loses
the recording. Capture stops after 65,536 simulation messages; going over
that limit doesn't end the game, but saving fails instead of emitting an
incomplete run. The scripted mode uses the same input handlers, hit tests
and clock logic as the window, with synthetic events and elapsed time.

`--replay FILE` takes a regular UTF-8 file of at most 3 MiB. It reconstructs
the simulation without any clock, window, GPU or audio device. It prints a
summary only if **all** final state fields match. It does not play a movie,
trust a saved state as input, authenticate the log or detect edits that
produce the same outcome. The tick count belongs to the last game; the
best score survives restarts.

[The v1 format](src/Format/Recording.xy) is `[1, initialSeed, inputs, ending]`.
Inputs are `"tick"`, `"pause"`, a direction (`"up"`, `"down"`, `"left"`, `"right"`)
or `["restart", seed]`. The ending contains `[body, direction, queuedDirection,
food, score, bestScore, phase, tickCount, rngBits]`. Positions are `[x,y]`.
Keep integers exact: the generator's 64 bits are stored as a **signed**
integer. A JSON round trip through binary64 can alter them.

## Inspect a recording

Use the same v1 file. An inspection validates the **whole** recording and
its ending before returning any sample, even when asking for input zero.

```sh
out/snake --inspect out/scripted.json
# {"inputs":13,"ticks":6,"samples":[]}
out/snake --inspect out/scripted.json --tick 3 --input 0 --tick 1 --input 13
out/snake --inspect out/scripted.json --tick 3 --bmp out/paused.bmp
```

- `--input N` asks for the state after exactly N messages. Zero is the
  initial game; `--input 13` is the end of this example.
- `--tick N` asks for the state immediately after the Nth recorded `Tick`.
  Zero also means the initial game. The ordinal counts ticks even during a
  pause or after a collision and never resets. It excludes turns and restarts.
  For example, tick 3 is input 5, **paused** with only 2 attempted moves.
  Tick 6 is input 13, one move into a new game, with the high score still 10.
- Each sample is `[inputCursor, state]`, with the same state layout as the
  v1 ending. Use up to 256 selectors in any order, including repeats. Use
  plain nonnegative decimal integers without leading zeros. No selectors
  returns counts only. One bad selector rejects the batch.
- With exactly one selector, append `--bmp NEW_FILE` to save a 640×480
  still via the ordinary [renderer](src/Format/Render.xy) with a neutral
  pointer. It uses Metal or the CPU fallback. Without `--bmp`, inspection
  doesn't render. Neither mode opens a window, plays sounds or dispatches
  button actions. Use a fresh path in a directory you control: the existing
  file check and write are separate, not an atomic exclusive create.

Successful inspection prints one JSON document. Bad options or out-of-range
cursors exit 2; invalid recordings, I/O and rendering failures exit 1.

[`Core.History`](src/Core/History.xy) rebuilds an in-memory index **once per
invocation**. It stores the inputs, the input cursor of each tick and a
snapshot at zero and every 64 inputs (at most 1,025 snapshots). Constructing
and checking the ending together run one simulation step per input; tick
positions take a separate linear scan. Each additional lookup copies one
snapshot and applies at most 63 messages, discarding the commands. Batch
queries to share that initial work. Nothing is added to the recording.

## One step at a time

- [`Core.Game`](src/Core/Game.xy) consumes an owned state and borrows a
  message. `Tick` is one simulation step, not a rendered frame. `Turn`
  queues a direction relative to the **current** motion; an opposite turn
  cannot reverse the snake. `Restart` carries an explicit seed. The model
  owns the generator, body, food, scores, phase and attempted-move count.
- [`Format.Input`](src/Format/Input.xy) maps platform keys to actions.
  [`Format.Render`](src/Format/Render.xy) borrows the game to build the
  frame and UI responses. Neither controls time or plays audio.
- [`Core.Play`](src/Core/Play.xy) schedules zero or more ticks and queues
  the commands in order. If recording, it captures **every** simulation
  message, even an ignored turn or a tick while paused. It doesn't record
  pointer movement, pixels, wall-clock time or device output.
- [`Main`](src/Main.xy) samples the clock, handles keyboard events and then
  buttons, and supplies restart seeds. A restart resets the partial tick
  and discards this frame's elapsed time. Otherwise the player advances
  after handling inputs. Only live play dispatches commands to the audio device.

The same replay rule appears in the [session engine](../session_engine):
fold `update` over inputs, retaining the next model and discarding each command.
The two examples share the [proof about splitting a fold](../../std/Std/Array.hol)
without sharing a renderer, clock or event loop.

## Time and rendering

The player carries unused **nanoseconds**, not rounded milliseconds. Each
step spends the old interval, then checks the new score before the next
step. For seed 339, 140 ms eats the first apple; another 135 ms is enough
to move again. Spending 25 ms and then 250 ms produces both ticks and no
remainder, even if the second frame is drawn just once.

The [split-frame law](src/Core/Play.hol) holds for any starting game with
a carry in `[0,140 ms)` and two nonnegative intervals totalling at most
250 ms, with **no intervening inputs or command flush**. Advancing by the
two intervals or their sum gives equal games, tapes, command sequences
and remainders. The remainder is below the current tick interval. A
negative delta counts as zero; a suspension contributes **at most 250 ms
per frame**. For example, one 250,000,001 ns frame discards one nanosecond,
but 250,000,000 and 1 do not. Changing when a real key reaches the simulation
can also change a run. That is why replay uses resolved inputs and ticks.

## What is checked

[`Rules.hol`](src/Core/Rules.hol) supplies board dimensions and local motion,
score and interval laws. [`Game.hol`](src/Core/Game.hol) checks the scan
and copy bounds, the retained prefix, pause and game-over ticks, collision
and growth transitions, score and sound commands, and replay at arbitrary
batch boundaries. The move counter saturates at `Int.maxValue`, even if a
caller constructs a state directly. Strict checking covers the whole core.

[`Play.hol`](src/Core/Play.hol) also checks the recording limit and the
one-message invariant: given a live game equal to replay of a prefix and
space on the tape, sending a message produces the replay of that extended
tape and queues the actual command. This uses `Game.replay_push`, proved
from [`Std.Array.fold_push`](../../std/Std/Array.hol). [CLI tests](../../Tests/GameRecording.py)
check the serialized result, malformed input, size limits and edits to each
state field. Serialization itself isn't part of the core proof.

[`History.hol`](src/Core/History.hol) proves that **every** valid input
cursor gives the same complete game as sequential replay of that prefix,
including the exact end. The tick laws cover the empty tape, appending a
tick or another message, stability of existing lookups and invalid ordinals.
The proof doesn't certify JSON, rendering or file operations. For an extended
comparison of the native CLI against a separate Python simulation, run
`python3 Tests/GameRecording.py out/snake --extended` from the repo root.

[Regression tests](../../Tests/GameProofs.lean) also exercise a vacating
tail, moving into a retained segment, a full board and a seeded restart.
An occupied result requires *all* inspected tiles to be occupied. The
scan runs from a starting cursor `i` in `[0,319]` through `i + 320`,
including a final fallback equal to the first tile. The laws cover a
free witness in that interval and the mapping of `j` and `j + 320` to
the same square for `0 <= j < 320`. They don't establish that food is
reachable by legal turns, that every state constructed by a caller is a
legal play state, or that the window, audio device and shell execute correctly.
