# From a journal to a browser

## Interaction review (round 36)

The original Freehand browser (`web/app.js`, `web/timeline.js`) and local
service (`server.py`, `control.py`), reviewed at `c735295`, suggest a small
first vertical slice. This is a behavior comparison, **not** a compatible
protocol, a port of the UI assets or access to any existing sessions.

| Original interaction | Constraint for Xylem | First viewer |
|---|---|---|
| Open a conversation with recent history and state, then subscribe using `after=seq`. | Snapshot and cursor must describe the very same prefix. A commit during page load must not be lost. | One complete, small journal from a single read transaction. Cursor = its row count. |
| Reconnect via `Last-Event-ID`, replacing an expired prefix if necessary. | A retry can follow a dropped response mid-event. IDs must not name future events. | Append-only session; resume strictly after the last complete ID. No compaction or ID reuse; refuse inconsistent cursors rather than silently clamping. |
| Turn text, tool activity, pending prompts and stops have their own UI states. | Waiting does not mean a worker is live. A tool result must not replace its request. | Show each accepted input separately, including cancellation and results. No execution controls. |
| Navigation closes the old stream and ignores out-of-date callbacks; scroll, pacing and focus are local. | Don't let presentation mutate server history, steal focus or replay effects. | One session per launch. Leave the browser in charge of reading position. |
| Authenticated actions can race the event stream and other tabs. Files and terminals use different access paths. | An acknowledgement isn't a new event. Authorization and lifetimes must be capability-specific. | No write, upload, file lookup, working directory, provider, shell, tool, session list or shutdown route. |

History pagination, draft management, Markdown, workspace panels, attachments,
interactive questions, real agents and restart discovery need separate work.
An old browser URL must **not** authorize a new process after a restart.

## Boundaries chosen before adding a listener (round 37)

This is an example for **local synthetic data**, not a reusable HTTP server.
The operator chooses a trusted, dedicated SQLite path and one session on the
command line. A local process with access to the file, terminal output or
browser history is outside this demo's trust boundary. Do not use a proxy,
port forwarding, shared browser profile or real conversations.

- Only the explicit `serve` mode binds a socket. Bind **IPv4 127.0.0.1, port
  zero**. Print one URL on stdout. Its random path, from 24 OS-random bytes,
  grants read access until exit; never print it in errors or request logs.
  No cookies, CORS, redirects, external assets, analytics or cache. A URL
  capability can be copied or retained in history; it isn't user identity.
- Only `GET` origin-form HTTP/1.1 to exact, non-decoded paths under that
  capability. Require a single exact `Host` including the port. If present,
  `Origin` must equal the listening origin; `Sec-Fetch-Site` must be
  `same-origin` or `none`. Reject repeated security-sensitive fields,
  continuations, ambiguous framing, controls and non-ASCII headers. No body,
  transfer coding, upgrade or connection reuse. Do not reflect input.
- Maximum 8 KiB request including the final CRLF pair, 48 fields. One active
  peer, a small OS backlog, a finite accept budget and absolute monotonic
  deadlines (not renewed by receiving a byte). Close on partial send,
  timeout, read failure or disconnect. No unbounded per-reader queue or
  transaction held during a network write. A local peer can still deny
  service; no throughput or fairness guarantee.
- The server is **never** a writer. Open the selected session read-only
  after request validation. Do not convert a failed read into a successful
  empty snapshot. The same store bounds and revalidation apply as for the
  CLI. Keep paths, SQL errors and other sessions out of responses. The
  journal itself is sensitive, including every tool name and result.
- A short SSE stream can go away at any byte. Finish each event with a
  blank line. Each ID must refer to exactly one accepted position, never
  advance to the snapshot head in a greeting, and never depend on provider
  frame numbers. Resume from the last *applied* event on reconnect. An
  event committed after a final read will appear on the next connection.

## Implementation and checks (rounds 38–40)

- [Request](src/Format/Request.xy) parses complete headers, not arbitrary
  URIs. [Delivery](src/Core/Delivery.xy) checks the peer's claimed host,
  origin and site against independently established values, and computes
  a validated `[first, stop)` interval. [Twelve laws](src/Core/Delivery.hol)
  cover those decisions, not browser enforcement, parsing, SQL or sockets.
- [Preview](src/Shell/Preview.xy) owns linear listener and client handles.
  [The C adapter](c/loopback.c) handles only nonblocking POSIX socket calls,
  polling against absolute deadlines and closing descriptors. Header read:
  1.5 s. Network waits for one peer: 3.5 s from acceptance including read.
  Listener: 300 s and 1–256 accepted peers. These are network limits, not
  preemption of CPU or disk calls. A stalled local disk can still block.
- [Response](src/Format/Response.xy) uses closed status and media types,
  byte lengths for fixed replies and connection close for SSE. A successful
  stream sends a retry hint, then up to 64 individually numbered rows. If
  initially caught up it checks five more snapshots 150 ms apart, stopping
  on new data. On failure after headers, close without a sync marker. Never
  hold a SQLite transaction across a poll, sleep or write.
- [Native tests](../../Tests/SessionPreview.py) use a fresh temporary database
  and only their own short-lived loopback processes. They exercise the
  snapshot/subscription race, post-header commits, disconnect inside a page,
  restart, pagination, isolation, a storage outage after headers, corrupt
  storage, header boundaries, stalled reads and writes, and clean exit. The
  regular `sessions` suite also checks deliberately incorrect versions of
  five delivery rules.

## Incremental view and package decision (rounds 41–42)

`GET ./` returns the **whole** snapshot. Only this response includes the
[fixed browser adapter](src/Format/Follow.xy). Its content security policy
allows that exact script by hash and same-origin connections. The offline
export has no script or network dependency. A stored session is nonempty;
in this view one direct child of the ordered list represents one accepted
event. The initial child count therefore names the exact prefix on screen.

`changes?after=N` uses the same selection, ID and sync rules as `events`,
but each data value describes `[entry, phaseBadge, countLabel]`. This is
private presentation data, **not** a recovery format. A text leaf becomes
a text node. An element is `[tag, attributes, children]` with inert names
checked again by the browser. The adapter never parses HTML strings. It
normalizes CR/LF and NUL for parity with a freshly parsed page. Xylem sends
large integer labels as text; only the bounded cursor needs JS arithmetic.

On each message require the next consecutive ID and construct the new
nodes before touching the page. Append to the existing list, replace the
badge and count, and only then advance. Stop on a malformed update or sync
mismatch. On stream failure close that source and retry from the applied ID
at most three times without a successful sync. Ignore callbacks from old
sources. A completed page gets a fresh URL from the new position, even if
it contained no rows. Neither reading nor reconnecting issues a command.

**Keep HTML local for now.** [The same entry and badge functions](src/Format/View.xy)
accept two operations, text and element construction. This works for both
opaque escaped HTML and a restricted JSON description without a virtual DOM,
a duplicate browser model or special compiler support. But this is still one
application: vocabulary, styling, document policy, script and replacement
rules all reflect the journal. Before extracting a package, try a second
independent page, separate safe fragment construction from document policy,
and test both backends' escaping and nesting requirements. Do not generalize
the follow protocol into arbitrary DOM instructions.
