# Offline session engine

A small server-side model, not a Freehand client or an HTTP server. No API
key, network, clock, tool process or browser is needed. Try it from the
repository root, after `lake build xylem`:

```sh
mkdir -p out
.lake/build/bin/xylem verify --coverage examples/session_engine/src/Main.xy
.lake/build/bin/xylem build examples/session_engine/src/Main.xy -o out/session
out/session > out/session.json
out/session replay out/session.json
# session=7 generation=2 phase=Idle accepted=9
out/session view out/session.json > out/session.html
```

`out/session` emits a v1 JSON journal on standard output. In the first turn,
a synthetic stream delivers text and requests a `clock` tool. The live demo
supplies a constant result, receives more text and finishes. The second turn
is cancelled. `replay` and `view` only read the file. For example:

```sh
printf '%s\n' '[1,9,[[2,"submit",0,"x"],[2,"tool",1,"clock"]]]' > out/pending.json
out/session replay out/pending.json
# session=9 generation=2 phase=Waiting accepted=2
out/session view out/pending.json > out/pending.html
```

The clock is **not** answered again. Finishing recovery is not permission
to retry an external operation.

## Read the journal in a browser

Open `out/session.html` from disk. It shows the current phase and one entry
per accepted event. Generations start at submissions. The frame number on a
result identifies its tool call; the one on a finish identifies the last
provider frame. `out/pending.html` ends at the request, not a new result.
A phase like **Waiting for tool result** reports recorded state, not a
running worker. Invalid input gives a nonzero exit and no HTML on stdout.
Use a different output file from the input: shell redirection truncates first.

[`Format.View`](src/Format/View.xy) only borrows the restored model.
[`Format.Html`](src/Format/Html.xy) provides opaque fragments, a fixed list
of tags, `class` and `aria-label`. Titles, text and quoted attribute values
are escaped; a NUL displays as U+FFFD. There is no raw markup, script,
external asset, interactive control or server. Styles are fixed. This is a
small typed renderer for this example, not a validator for all HTML nesting
rules or a sanitizer for arbitrary HTML, CSS or links. **The export includes
all recorded text and tool results.** Treat it as privately as the journal.

## Where the decisions live

- [`Core.Session`](src/Core/Session.xy) owns one session. `update` borrows
  one typed message and consumes the old model, returning a new model and at
  most one command. The shell chooses the order in which events reach it.
- A submission must be idle and name a strictly newer generation (initially
  zero). The caller allocates generations; never wrap them. Pass the same
  interleaved input to two differently keyed models to recover two sessions.
- `Delta` and `Tool` frames start at 1 and must be contiguous. Duplicates,
  gaps, wrong routes and outdated generations are no-ops. No reorder buffer:
  a dropped frame must be resent before later frames can be accepted.
- While waiting for the single outstanding tool, only its matching result or
  cancellation is accepted. A result uses the request's sequence number.
  `Finish` names the last accepted frame, or 0 for an empty response.
- Cancellation emits `Stop` once. The owner must acknowledge with `Cancelled`
  (even if the worker already exited). Until then, no further messages take
  effect. This is a protocol rule, **not** a guarantee of worker progress.
- [`Format.Provider`](src/Format/Provider.xy) parses a fixture protocol: SSE
  `delta`, `tool` or `finish` with JSON `[frame, text]` data. The worker
  supplies the route, not the wire. It cannot send a `Returned` via SSE.
- [`Main`](src/Main.xy) folds events from a 1 KiB response through `update`,
  using two input chunks and an explicit EOF flush. It only simulates work.
  In a real application the shell would own sockets, workers and storage.

## What is durable

[`Format.Journal`](src/Format/Journal.xy) stores accepted **inputs**, not
commands or a mutable snapshot: `[1, session, [[generation, tag, frame, text], …]]`.
Unused fields are `0` or `""`. Use the exact integer representation, not a
floating-point conversion. Parsing rejects unknown versions, malformed rows
and histories that do not reproduce every input as accepted. This checks
internal consistency, not authenticity. The example reads a complete local
file into memory. No crash-safe commits, resource limits on journal files,
redaction, authorization or compatibility with real session data are implied.

[`Session.hol`](src/Core/Session.hol) checks the individual transitions and
that replay of two consecutive batches agrees with replay of their concatenation,
including the full history. Commands are discarded by construction. The
[regression suite](../../Tests/SessionEngine.lean) exercises real files,
checked negative mutations, the CLI, and interpreter/native agreement. Parsing,
serialization and shell behavior are tested, not covered by `core` trap proofs.
