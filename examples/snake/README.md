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

## One step at a time

- [`Core.Game`](src/Core/Game.xy) consumes an owned state and borrows a
  message. `Tick` is one simulation step, not a rendered frame. `Turn`
  queues a direction relative to the **current** motion; an opposite turn
  cannot reverse the snake. `Restart` carries an explicit seed. The model
  owns the generator, body, food, scores, phase and attempted-move count.
- [`Format.Input`](src/Format/Input.xy) maps platform keys to actions.
  [`Format.Render`](src/Format/Render.xy) borrows the game to build the
  frame and UI responses. Neither controls time or plays audio.
- [`Main`](src/Main.xy) samples the clock, supplies restart seeds, schedules
  ticks, draws and plays `PlayEat` or `PlayCrash` on live dispatch only.
  To reproduce a run, keep the same initial state and ordered messages,
  **including** ticks and restart seeds. `Game.replay` does not know about
  a GPU or audio device. This example doesn't record interactive runs to disk.

The same replay rule appears in the [session engine](../session_engine):
fold `update` over inputs, retaining the next model and discarding each command.
The two examples share the [proof about splitting a fold](../../std/Std/Array.hol)
without sharing a renderer, clock or event loop.

## What is checked

[`Rules.hol`](src/Core/Rules.hol) supplies board dimensions and local motion,
score and interval laws. [`Game.hol`](src/Core/Game.hol) checks the scan
and copy bounds, the retained prefix, pause and game-over ticks, collision
and growth transitions, score and sound commands, and replay at arbitrary
batch boundaries. The move counter saturates at `Int.maxValue`, even if a
caller constructs a state directly. Strict checking covers the whole core.

[Regression tests](../../Tests/GameProofs.lean) also exercise a vacating
tail, moving into a retained segment, a full board and a seeded restart.
An occupied result requires *all* inspected tiles to be occupied. The
scan runs from a starting cursor `i` in `[0,319]` through `i + 320`,
including a final fallback equal to the first tile. The laws cover a
free witness in that interval and the mapping of `j` and `j + 320` to
the same square for `0 <= j < 320`. They don't establish that food is
reachable by legal turns, that every state constructed by a caller is a
legal play state, or that the window, audio device and shell execute correctly.
