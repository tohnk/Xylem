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

## Journal files

[`Format.Journal`](src/Format/Journal.xy) stores accepted **inputs**, not
commands or a mutable snapshot: `[1, session, [[generation, tag, frame, text], …]]`.
Unused fields are `0` or `""`. Use the exact integer representation, not a
floating-point conversion. Parsing rejects unknown versions, malformed rows
and histories that do not reproduce every input as accepted. This checks
internal consistency, not authenticity. The original `replay` and `view` read a complete local file into memory.
Redirecting stdout to a JSON file is not a crash-safe commit.

[`Session.hol`](src/Core/Session.hol) checks the individual transitions and
that replay of two consecutive batches agrees with replay of their concatenation,
including the full history. Commands are discarded by construction. The
[regression suite](../../Tests/SessionEngine.lean) exercises real files,
checked negative mutations, the CLI, and interpreter/native agreement. Parsing,
serialization and shell behavior are tested, not covered by `core` trap proofs.

## Durable sessions

Use a **fresh, dedicated, local SQLite file** and synthetic messages. From
this example's build instructions above:

```sh
out/session append out/demo.sqlite 0 out/session.json
# saved session=7 cursor=9
out/session append out/demo.sqlite 0 out/session.json
# duplicate session=7 cursor=9
out/session read out/demo.sqlite 7 0 > out/recovered.json
cmp out/session.json out/recovered.json
out/session read out/demo.sqlite 7 3  # begins with the result, not the tool
out/session read out/demo.sqlite 7 9  # [1,7,[]]
```

- A **v1 cursor** is a count of accepted events in **one session in this
  database**, initially `0`. The first event has position `1`. It does not
  reset on a new generation. Never reuse cursors across sessions, replace
  the database underneath a reader or recycle session IDs.
- `read DB SESSION AFTER` opens read-only. It returns a v1 **batch** of all
  rows strictly after `AFTER`, never a command. `0` gives a full journal.
  Negative/future positions, unknown sessions and corrupt logs fail. A
  suffix alone isn't generally a valid history. To resume, retain the
  previous prefix and advance the cursor only after applying its suffix.
- `append DB BASE FILE` reads a v1 batch in the same JSON shape. `BASE`
  is the length of the prefix **before** the proposed events. To supply
  a result for the pending example:

  ```sh
  out/session append out/demo.sqlite 0 out/pending.json
  printf '%s\n' '[1,9,[[2,"returned",1,"noon"],[2,"finish",1,""]]]' > out/reply.json
  out/session append out/demo.sqlite 2 out/reply.json
  out/session read out/demo.sqlite 9 2
  ```

  An empty batch, any rejected transition, a different value at the same
  position, a gap or a stale batch that also proposes new events rejects
  the **whole** batch. An identical sequence already present at `BASE`
  succeeds as `duplicate`, even after later commits. Receipts give the
  **current head**, not necessarily the end of the submitted batch. A
  writer that also displays events should still read from its last seen
  cursor. Retry an uncertain commit with exactly the original base and data.

[`Shell.Store`](src/Shell/Store.xy) takes a `BEGIN IMMEDIATE` writer lock
before replaying and validating the prefix. It stores the per-session head
and rows in one transaction (`synchronous=FULL`), acknowledges only after
commit, and never dispatches effects. A separate read transaction sees one
consistent snapshot. Gaps, missing tails and invalid event sequences are
errors. **This is not exactly-once execution.** A tool pending after recovery
might already have run; external work would need its own reconciliation and
idempotency policy. SQLite and its storage environment are trusted. Keep the
file and its WAL together; don't copy an open database as a single file.

Prototype limits: 2 MiB input batch including whitespace, 1,024 events and
1 MiB encoded row data per session, 16 KiB per row, UTF-8 byte counts.
Restore checks the entire log. There is no bound on the number of sessions,
no compaction, authentication, redaction or compatibility with real Freehand
files. [Integration tests](../../Tests/SessionStore.py) use temporary files,
interrupt a writer, force insert and commit failures, race independent CLI
processes, and check isolation after deliberately damaging one session.
