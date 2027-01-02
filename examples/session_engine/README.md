# Session engine

A small server-side model with a [single-session viewer](#temporary-loopback-viewer)
and a [read-only session desk](#session-desk).
The default demo needs no API key, network, tool process or browser. Try it from the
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
external asset, interactive control or server in the offline export. Styles are fixed. This is a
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
  using two input chunks and an explicit EOF flush. The default demo only
  simulates work. The optional CLI commands below use real SQLite storage.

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

The `append` path in [`Shell.Store`](src/Shell/Store.xy) takes a `BEGIN IMMEDIATE` writer lock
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

## Synthetic clock worker

This is a CLI-only experiment in **recovering a result without repeating an
operation**. It does not run a program, consult a real clock or call a provider.
The entire simulated effect is an SQLite receipt containing `12:00`. Use a
new local database, the same version of the CLI for all writers, and fake data.

```sh
printf '%s\n' '[1,23,[[1,"submit",0,"Time?"]]]' > out/start.json
printf '%s\n' '[1,23,[[1,"tool",1,"clock"]]]' > out/clock.json
out/session append out/clock.sqlite 0 out/start.json
out/session schedule out/clock.sqlite 1 out/clock.json
out/session status out/clock.sqlite 23 1 1
# Queued session=23 generation=1 frame=1 attempt=1
out/session work out/clock.sqlite 23 1 1 1
# Completed session=23 generation=1 frame=1 attempt=1
out/session recover out/clock.sqlite 23 1 1 1   # acknowledges the same completion
out/session read out/clock.sqlite 23 2
# [1,23,[[1,"returned",1,"12:00"]]]
```

The returned event puts the session back in `Streaming`. A later `finish`
can end that generation. The key is **session, generation, tool frame**;
the final argument to a write is the **attempt number**. Neither the frame
nor the attempt is a journal cursor. A ticket identifies work, not a user
or permission to access this file.

- `schedule DB BASE FILE` accepts **one** clock request when the live update
  issues the corresponding `RunTool`. It commits the input and first ticket
  together. Retrying the identical schedule at its original base confirms the
  existing job, even after completion. It never requeues it. Space must remain
  for the result and finish, or cancellation and acknowledgement. The
  store requires three free event slots and 256 free payload bytes before
  accepting the tool.
- Plain `append` is still journal-only. You cannot upgrade an old request by
  replaying it through `schedule`, or append your own result for a scheduled
  request. JSON export and import do **not** transfer worker state.
- `work DB SESSION GEN FRAME ATTEMPT` makes three independent commits: claim
  the queued ticket, record the effect, then publish the matching result and
  mark completion together. The browser only sees committed journal events.

### If a process stops

First read `status DB SESSION GEN FRAME`. Use that exact key and attempt for
any subsequent command. Another writer may win between the read and write;
on a conflict, check status again. Nothing runs on startup or reconnect.

| Status | Next step |
|---|---|
| `Queued` | `work` can claim this attempt. |
| `Uncertain` | Claimed, no committed receipt. **Only for this fixture**, `retry` replaces the attempt with a new queued one; it does not run it. Read the new number before using `work`. |
| `Recorded` | `recover` publishes the recorded result. No new tick, claim or retry. |
| `Completed` | Already published. `recover` confirms this without another event. |
| `Stopped` / `StoppedAfterTick` | Cancelled before / after recording the effect. No further work. A receipt, if present, is retained. |

To cancel while waiting, `append` a matching `cancel` at the current head.
The ticket stops in the same transaction. The session owner must still supply
`cancelled`, either in that batch or later. If publication won the race,
re-read the journal before making a new decision. Cancellation cannot undo
an effect that already happened.

**Why retry works here:** a worker must hold the same writer lock while it
checks its current ticket and inserts its unique receipt. Replacing the
attempt makes all older tickets fail. With a real external service, a missing
local receipt does **not** show that the effect didn't happen. You'd need a
service-specific status query, an idempotency guarantee or an explicit human
decision. Don't generalize this into an exactly-once claim.

The [attempt](src/Core/Attempt.hol) and [dispatch](src/Core/Dispatch.hol)
laws check the pure decisions. [Process tests](../../Tests/SessionAttempts.py)
exercise [the store](src/Shell/Store.xy) and [the queue](src/Shell/Queue.xy)
with competing writers, interrupted transactions and failed commits. The
proofs don't cover SQLite, platform durability or the CLI.

## Temporary loopback viewer

For **synthetic data only**, with the dedicated database from above:

```sh
out/session serve out/demo.sqlite 7
```

Open the printed address directly in a local browser. This `serve` URL grants
read access to **all** events in exactly this session. Don't share it, forward the port or use it with real data. The URL
can remain in terminal and browser history. Stop with Ctrl-C; otherwise
network activity ends after five minutes or 256 accepted connections, whichever
comes first. A fourth argument can reduce the connection budget to 1–256;
invalid requests and browser background requests count too. Restart with the
same database to get a **new** link, not to resume a worker.

### Watch an append

While viewing session 7 from the example, run this **once in a second
terminal** (the demo ends at cursor 9):

```sh
printf '%s\n' '[1,7,[[3,"submit",0,"Time?"],[3,"tool",1,"clock"]]]' > out/ask.json
out/session append out/demo.sqlite 9 out/ask.json
# Wait for “Waiting for tool result”, then supply a synthetic reply:
printf '%s\n' '[1,7,[[3,"returned",1,"noon"],[3,"finish",1,""]]]' > out/answer.json
out/session append out/demo.sqlite 11 out/answer.json
```

**Read only · live** means the browser is following the log. New entries
appear below the existing ones without scrolling you away from the text
you're reading. With scripts blocked or EventSource unavailable, the page
is still a complete snapshot: reload to see new commits. **Disconnected**
means the browser stopped retrying. The visible history stays put. If the
listener has expired, start a new one and open its new URL.

### Transport details

The four `serve` targets below are `GET`s relative to that URL, including its trailing
slash. Use HTTP/1.1. No POST, session selection, path lookup, commands, tool
execution or access to real Freehand data. `view FILE` remains entirely offline.

| Target | Result |
|---|---|
| `./` | HTML snapshot, progressively enhanced to follow new events. |
| `snapshot` | Full v1 JSON. The number of rows in **this response** is its cursor. |
| `events?after=N` | A short `text/event-stream` page strictly after cursor `N`. |
| `changes?after=N` | Same IDs and limits, with a presentation update instead of a journal row. |

`N` is a canonical nonnegative decimal (no leading zeros except `0`). Each
`events` message has `id: POSITION` and `data: [generation,tag,frame,text]`. Use a
JSON reader that preserves 64-bit integers. A reconnect can use the original
URL and a `Last-Event-ID` at least as large as `N`. Neither may be ahead of
the database. An inconsistent cursor gets 409; don't skip forward on error.

An SSE response carries **at most 64** events. When caught up, the viewer
waits briefly for new commits. A final `event: sync` has no new ID; its data
is the last position sent or the starting cursor if empty, **not** necessarily
the latest database head. Reopen from the last complete, applied event even
if a stream ends without `sync`. Do not advance on a partial message. Never
apply cursors across distinct sessions, files or process URLs.

[Transport notes](TRANSPORT.md) explain the interaction review, request limits
and trust boundary. This is a deliberately narrow HTTP subset, not a deployable
server, a complete WebUI or a security boundary against other local users.

## Session desk

Browse several synthetic sessions in one window. Build `out/session` as
[above](#session-engine), then from the repository root:

```sh
# Start with a fresh directory. Keep this path for the second terminal.
work=$(mktemp -d)
echo "$work"
for id in 41 57 63 82; do
  out/session append "$work/demo.sqlite" 0 "examples/session_engine/fixtures/desk/$id.json"
done
out/session desk "$work/demo.sqlite" 256 41 57 63 82
```

Open the printed loopback URL directly in a local browser. **Anyone with
that URL can read every event of all four sessions** until the process
exits. Don't use real data or share the link. No account, cookies, remote
assets, provider or running tools are involved. The [four fixtures](fixtures/desk)
show a completed conversation, a streaming reply, a pending tool call and a
cancelled turn. A badge describes the journal, not a running job.

Select **Library proofs**. In a second terminal, set `work` to the directory
printed above and finish the recorded reply:

```sh
printf '%s\n' '[1,57,[[1,"delta",2,"It also covers the empty prefix."],[1,"finish",2,""]]]' > "$work/finish.json"
out/session append "$work/demo.sqlite" 2 "$work/finish.json"
out/session read "$work/demo.sqlite" 57 2
```

The open timeline gains two entries and its badge changes to **Completed**.
Switch sessions using the links or browser history. Only the selected
session follows appends. Other badges reflect the last page load; reload
for a fresh snapshot. Without JavaScript, all links and full snapshots still
work. Refresh to see changes. A dropped stream reconnects to the **same**
session at the displayed count. A new process needs a new link.

`desk DB CONNECTIONS SESSION...` takes **one to eight distinct** existing
signed 64-bit session IDs, in sidebar order. There is no database browser.
`CONNECTIONS` must be 1–256 and counts all accepted connections, including
reconnects. As for `serve`, the listener stops after at most five minutes
or on Ctrl-C. Neither mode can append, issue commands or run tools. The
[transport notes](TRANSPORT.md#scoped-navigation-rounds-8690) describe the
separate routes and what happens when a session cannot be read.

**SQLite note:** keep the dedicated file and its side files together.
A third-party read/write connection can remove `-wal` and `-shm` on close;
some system SQLite builds cannot then reopen the journal read-only. Use
read-only inspection tools. The viewer fails closed rather than opening a
writer or skipping SQLite locking. For these fixtures an identical `append`
at the original base is a safe CLI retry; it reopens the writer without
duplicating an event. Do not edit or replace live journals externally.

The `sessions` suite includes [native tests](../../Tests/SessionDesk.py).
For an optional real-browser check, use Node 22+, `sqlite3` and Firefox:

```sh
node Tests/SessionBrowser.mjs out/session
```

This launches a temporary headless profile and a fresh synthetic database;
no npm install is needed. Set `FIREFOX` to the executable path if necessary.
