# Xylem roadmap

[THESIS.md](THESIS.md) explains the design. [SPEC.md §8](SPEC.md#8-staged-lean-4-compiler-milestones)
tracks implementation milestones. This document sets priorities for upcoming work, not new
language rules or a list of features available today.

## How to choose the next work

Keep four tracks in view. At each five-round checkpoint ask which result
would most improve the next real program. Every fifteen rounds reconsider
the mix, including work the applications haven't prompted yet.

| Track | Question | Useful evidence |
|---|---|---|
| Applications | Can we express the system we want? | Recover a session or replay a game without repeating a command. |
| Language and tooling | Is it pleasant to change? | Time a small edit, diagnose a mistake and repair it. |
| Formal foundations | What justifies the guarantee? | Connect actual checks to executable semantics, with explicit hypotheses. |
| Empirical validation | What did we miss? | Compare clean and incremental checks, interpreter and native execution; reject incorrect variants. |

Proof counts and trap coverage are useful regression indicators, not goals
in isolation. Keep the policy that every declared proof must check, even in a
sketch. Don't add surface language or runtime features just to fill a backlog.

### Campaign 76–90 (completed)

| Rounds | Focus |
|---|---|
| 76–80 | Check how verified interfaces preserve names, binder scope and privacy across module boundaries. Prove and test the rules actually used. |
| 81–85 | Reduce redundant checks after editing public definitions. Require agreement with the full proof environment, including failures. |
| 86–90 | Navigate multiple explicitly selected, read-only sessions. Test switching, stale streams and reconnection against durable history. |

### Campaign 61–75 (completed)

| Rounds | Focus |
|---|---|
| 61–65 | Relate integer comparisons, short circuiting, ordered guards and the paths on generated obligations to checked evaluation. Test skipped and reached traps. |
| 66–70 | Identify which imported interfaces a check observes. Narrow invalidation only where clean and incremental verification agree, including diagnostics and rejected proofs. |
| 71–75 | Inspect Snake recordings by input and tick, seek from derived checkpoints and render historical states without replaying effects. Compare against ordinary replay. |

### Campaign 46–60 (completed)

| Rounds | Focus |
|---|---|
| 46–50 | Measure whole-project checking, avoid repeated verification in an in-memory session, test invalidation and improve diagnostics. |
| 51–55 | Map proof boundaries, justify runtime record facts in Lean, test boxed types and bytes and start a compositional export proof. |
| 56–60 | Test durable command identity and uncertain outcomes with a synthetic worker, including interruption, cancellation and retries. No new browser authority. |

### Checking while editing (rounds 46–50)

- **46–47.** `check --timings` separates loading, frontend, proof selection,
  module checks and lowering. Resolve proof headers once per project and skip
  constructing a transitive call graph when the taint set is empty. Lean checks
  [proof file selection](Xylem/Proofs/Core/Compile.lean) and [equivalence to the
  original taint filter](Xylem/Proofs/Core/Isar.lean). The big costs are actual
  proof checks, not file I/O. Ordinary, strict and unknown-callback proof
  contexts are different; don't reuse one for another.
- **48–49.** [In-memory checking](README.md#rechecking-while-editing) compares
  complete typed modules, resolved proof text and path, per-module policy and
  ordered verified interfaces, with bitwise comparison of float literals. A
  private function still has to pass, but no longer changes the public trap
  report just by existing. A [Lean theorem](Xylem/Proofs/Core/Compile.lean)
  checks that projecting the report preserves all exported verdicts. The
  [session tests](Tests/CheckSession.py) compare errors and successes against
  fresh processes. This is regression evidence, not a proof of the session
  driver. No persistent trust, daemon, editor or native build cache.
- **50.** A missing core obligation points at the operation in `.xy`, shows
  the required condition, path assumptions and record projections, and keeps
  the obligation name. Failure to prove is not evidence that the operation traps.

Median milliseconds from three independent sessions per application on the
local Apple silicon development machine, measured at this checkpoint with
[`scripts/bench_check.py`](scripts/bench_check.py). Wall time includes reloading
and lowering; cold includes startup. Each successive edit changes only one
file in a disposable copy. The proof-file edit forces replay without changing
any theorem, and the private core edit adds a function. No LLVM build or link.

| Project | Cold | Unchanged | View | Private core | Proof file |
|---|---:|---:|---:|---:|---:|
| Expression VM | 750 | 9 | 53 | 55 | 10 |
| Session engine | 2695 | 24 | 70 | 230 | 186 |
| Snake | 3789 | 26 | 78 | 186 | 132 |

Changes to an early public interface can still cost almost a full cold check.
The remaining high-value step is understanding which dependencies each proof
actually needs, not trusting a serialized success bit. Rounds 51–55 therefore prioritized
correctness of the exported assumptions over more cache machinery.

### What the verification pipeline proves (round 51)

The links are to Lean results, not just the compiler functions. Each row is a
separate boundary. Passing the gates does **not** by itself prove refinement to
a native machine execution.

| Boundary | Checked now | Important missing implication |
|---|---|---|
| [Compile](Xylem/Proofs/Core/Compile.lean) | Propagate frontend failures, visit the typed DAG in order, preserve proof selection and public trap verdicts. | Consistency of all loader inputs and equivalence of the live session to clean checking. |
| [Isar](Xylem/Proofs/Core/Isar.lean) | Reject outstanding core VCs, strip tainted definitions, withhold private implementation details, require closed theorem reports. | Exported facts and contracts mean the same thing after import, renaming and polymorphic instantiation. |
| [HolKernel](Xylem/Proofs/Core/HolKernel.lean) | Refutation under explicit arithmetic model hypotheses, primitive trap lemmas and individual array laws against the interpreter. | A model of the entire logic and every rule, including all builtin observations. |
| [HolExport](Xylem/Proofs/Core/HolExport.lean) | Closed exported bodies/goals, specific fail-closed cases, trap classification of primitive operations. | Full semantic correspondence for generated assumptions, conditions and definitions, especially callbacks, recursion and identities. |
| [Eval](Xylem/Proofs/Core/Eval.lean) and [Lower](Xylem/Proofs/Core/Lower.lean) | Value typing and step results for supported IR, many individual lowering equations. | Whole typed programs lower with matching field layouts, scopes and behavior. A well-typed step can still trap. |
| [Ownership](Xylem/Proofs/Core/Ownership.lean) | Local move/discharge checks, merging and region reachability. | Constructed regions cover every runtime flow across calls, captured values and channels. |

### Runtime values and exported obligations (rounds 52–55)

- **52–53 · Record parameters.** `s.item.x < Int.maxValue` is enough to
  increment an `Int` field of a nested record. The exporter uses occurrences
  in an obligation as hints, then **reconstructs** paths from the declared
  parameters and visible, instantiated record layouts. It does not enumerate
  recursive types. [Lean](Xylem/Proofs/Core/HolEntry.lean) proves every fact
  so generated for `Int`, `Byte`, `Float` and `Float32`, assuming typed
  interpreter inputs and agreement on layouts. No blanket bounds on HOL
  variables, collection lengths or computed values. Vector component paths
  through records are still separate work.
- **54 · Boxes and bytes.** Explicit `Box` annotations and operations in
  `.hol` erase the same indirection as the executable exporter. `Byte`
  reuses the existing fixed-width rules (including both conversion directions),
  without changing structural byte equality for strings. [Checked arithmetic
  lemmas](Xylem/Proofs/Core/HolKernel.lean) cover the actual opcodes. This does
  not model general wrapping arithmetic.
- **55 · First compositional bridge.** [The Lean proof](Xylem/Proofs/Core/HolChecked.lean)
  checks the outputs of `texprToHol` and `collectExprVCsAux` for trees of
  `Int` literals, parameters, local aliases of input projections, `+`, `-`
  and `*` within the translation depth limit. Given input and alias agreement,
  a true path and the validity of **every** generated raw obligation with its
  new assumptions, interpretation of the HOL term agrees with evaluation by
  `evalBinary`, without traps. Not yet a proof about generating the aliases,
  guards, calls, lowering the tree, or deriving semantic truth from kernel
  acceptance. [Correspondence tests](Tests/HolEntry.lean) separately exercise
  strict verification, false claims, generated arithmetic trees, intermediate
  overflow and all 256 byte values against interpreter and native builds.
  The [extended grid](scripts/check_arithmetic.py) runs 1,512 programs with
  guarded nested fields, both tree shapes and all pairs of those three
  operators. `python3 scripts/check_arithmetic.py` compares warm and cold
  verdicts and diagnostics, plus interpreter results against Python integers.
  Here 954 verified and 558 overflowed, including 43 whose **final** exact
  answer would fit. This is a separate local experiment, not part of CI.
- **Search regression.** A hosted strict replay of the erased `Std.StrSlice`
  proofs timed out during discovery of `splitLoop_nonempty`. Hammer now tries
  the push law of a scan's accumulator helper and integer equations for its
  direct callees before instantiating other laws of the scan. In two local
  runs of the [same suite](Tests/StringProofs.lean), `splitLoop_hit`,
  `splitLoop_join` and `splitLoop_nonempty` went from 891/783/574 ms to
  20/90/23 ms. No proof, deadline or kernel requirement was relaxed.

### Guarded checked arithmetic (rounds 61–65)

- **61–62 · Conditions.** [The partial interpretation](Xylem/Proofs/Core/HolEntry.lean)
  distinguishes an unsupported formula from a false one. [Lean checks](Xylem/Proofs/Core/HolConditions.lean)
  all six `Int` comparisons on checked arithmetic trees, Boolean literals,
  `not`, `&&` and `||`. The right operand needs a safety proof only on the
  path that evaluates it. The left operand cannot assume its own result.
- **63 · First match.** [Ordered guards](Xylem/Proofs/Core/HolGuards.lean)
  with nested bodies returning `Int` connect the **reverse** production
  `ite` fold and the **forward** production VC walk. Each later condition
  inherits all earlier failures, including the path into `otherwise`. No
  limit on siblings in this proof; expression depth is bounded as before.
- **64 · IR.** [Guard lowering](Xylem/Proofs/Core/GuardLower.lean) connects
  those results to the actual `lowerExpr` and `evalExpr`. It handles both
  atomic tests and computed conditions that need a fresh temporary. This is
  compositional: besides typed inputs, alias agreement and semantic validity
  of the generated VCs, it requires that lowering the individual tests and
  leaves preserves successful results under the extra temporary bindings.
  It does **not** assume preservation for the guard block itself.
- **65 · Worked instance.** [A saturating increment](Xylem/Proofs/Core/GuardIncrement.lean)
  discharges those premises for `case | x >= 9223372036854775807 -> x |
  otherwise -> x + 1` on **every** signed 64-bit input. Lean proves translation
  and lowering succeed, the actual obligation is valid, and the HOL result and
  IR evaluation both give the saturated value. Starts at a typed body, not
  source text. No claim about the full kernel, structural patterns, calls,
  drop/reuse transformations or LLVM.

[CI regressions](Tests/HolEntry.lean) include 14 more differential cases
(optimized native and sanitizer builds against the interpreter) and a wrong
but trap-free behavior mutation. Separately, run
`python3 scripts/check_arithmetic.py --guards` to compare strict clean and
session checks and interpreter execution to checked Python operations. Of
672 generated programs, 492 returned the predicted value; 180 overflowed
(48 in a right operand, 36 in a guarded body, 24 in a later condition, 72
in the fallback). No discrepancies.

### Verified inputs while editing (rounds 66–70)

- **66 · Distinguish types.** A singleton `Left.Flag = A` supplied a proof
  of `forall (x : Flag). x = A`. In a separate module with its own
  `Right.Flag = A | B`, `B = A by exact Left.unique` incorrectly passed.
  HOL now preserves the defining module in types, constructors, matches,
  projections, annotations and contracts. [Lean](Xylem/Proofs/Core/HolExport.lean)
  checks the name decoder and shows successful nominal matching requires both
  module and member identity (ordinary identifier restrictions). This is not
  a proof of the full instantiation or interface machinery.
- **67 · Preserve legitimate exports.** A private lifted loop has a dotted
  local name. Supplying it to the kernel's qualification rule used to hide
  every theorem of its module. Check privacy first, then qualify only exported
  values. [Client tests](Tests/ProofGate.lean) cover positive and negative
  imports; [Hammer](Tests/HammerPlan.lean) replays qualified induction binders.
- **68 · Separate named and automatic use.** [The normal verifier](Xylem/Core/Compile.lean)
  retains all qualified identifiers from the real proof lexer, including
  unsuccessful lookups. A lexical error retains the full context. Strict
  checks and library safety analysis, including the unknown-callback path,
  additionally keep all possible [automatic rules](Xylem/Core/HolSteps.lean).
  No restrictions to direct executable imports. Hammer discovery still sees
  every available fact; ordinary replay still has to check the result.
- **69 · Compare both snapshots.** The [session](Xylem/Shell/CheckSession.lean)
  compares changed upstream interfaces after the **same** selection on both
  sides. Everything except theorem lists remains an exact, ordered input.
  [Lean](Xylem/Proofs/Core/Compile.lean) checks first-match lookup for every
  selected name, equality of `proveRange` for every goal in automatic mode,
  and congruence of the actual verifier given complete aligned differences.
  It doesn't prove lexer/parser correspondence, structural `BEq`, or the IO
  driver's bookkeeping. [57 snapshots](Tests/CheckSession.py) matched clean
  processes including diagnostics. [Full-context differential checks](Tests/CheckSession.lean)
  matched all intermediate reports and interfaces across the eight examples:
  130 module checks and 13,676 omitted upstream theorem entries, counted
  per consumer, not distinct theorems.
- **70 · Remeasure.** Median wall time in ms for three independent sessions
  with [`scripts/bench_check.py`](scripts/bench_check.py), same projects and
  machine at rounds 65 and 70. The last two columns add the same unused
  public arithmetic lemma. The defining module is always rechecked.

| Project | Cold | Unchanged | View | Private core | Proof file | Public fact before | Public fact after |
|---|---:|---:|---:|---:|---:|---:|---:|
| Expression VM | 796 | 10 | 57 | 59 | 11 | 733 | 12 |
| Session engine | 2885 | 31 | 87 | 251 | 195 | 1108 | 195 |
| Snake | 4161 | 27 | 82 | 196 | 139 | 394 | 139 |

Changing a definition, contract or automatic summary can still be expensive.
See [the follow-up measurement](#review-and-next-choices-at-round-75) for a
**used** public definition edit.

### What crosses a proof boundary (rounds 76–80)

- **76 · Reproduce a contradiction.** In a sketch, `bad n decreases n = bad 0 + 1`
  exported an equation even though the measure doesn't fall at zero. A
  [separate client](Tests/ProofGate.lean) could prove `0 = 1` without executing
  the function. Missing checks are **not** successful checks. Keep unproved
  equations opaque without making an unrelated theorem or sketch fail.
- **77 · Separate mathematical inputs from runtime inputs.** [Logical
  descent](Xylem/Core/HolExport.lean) retains the equation's guard and path,
  not implicit machine bounds on inputs, fields or pattern variables. An
  unreachable branch above `Int.maxValue` can still be reached in HOL.
  Check even the optional certificates for exact conclusion, no free
  variables and no hypotheses. Retry unresolved steps with the file's first
  `discharge_all` or a guarded `traps_unless` domain. This matters for the
  [tick interval](examples/snake/src/Core/Play.hol) and the positive width
  needed to advance through [BMP rows](std/Std/Image.hol).
- **78 · Protect callers.** [Isar](Xylem/Core/Isar.lean) withholds unresolved
  equations and their local callers, including mutual cycles. Publish
  signatures separately. Don't silently drop or reveal a private contract
  on a public value. [Lean](Xylem/Proofs/Core/Isar.lean) checks provenance for
  transparent bodies, guards, public preconditions and closed theorems.
- **79 · One signature traversal.** [Qualification and type instantiation](Xylem/Core/HolKernel.lean)
  must agree about binders, constructors and variables. Reject a collision
  with an already-qualified target. Keep child modules distinct. Check
  simultaneous substitution (including swaps) and polymorphic clients.
- **80 · Transport the statement.** [The Lean result](Xylem/Proofs/Core/HolInterface.lean)
  relates the actual published, specialized conclusion to its source under
  any compositional interpretation with the corresponding qualified symbol
  lookup and type assignment. It covers all term constructors, matches and
  scopes. `typeInst_transport` includes the ordered hypotheses. The same
  file proves exclusion of transitive callers of pending definitions and
  the closed-certificate check. These are not a model of all HOL primitives,
  a proof of termination-VC generation, or a proof of all of `HolExport`.

### Editing public definitions (rounds 81–85)

- **81 · Distinguish calling from unfolding.** A typed call, a call-site
  contract and a tactic that unfolds the callee need different information.
  Keep the frontend and final lowering checks. A change to a public body
  alone need not reverify every later module.
- **82 · Preserve lookups.** [Proof selection](Xylem/Core/Compile.lean)
  keeps equations and parser-only signatures for every dotted proof
  identifier and possible projection base. `A.r.x` may require `A.r`, not
  `A.rx`. Keep implicit vector lookups for automatic checking. Lexer errors
  retain everything; named facts and potential automatic rules work as
  before. Always retain exported identities, preconditions, makers and both
  trap verdicts. No renaming or normalization of retained definitions.
- **83 · Check both sides.** [Lean](Xylem/Proofs/Core/Compile.lean) proves
  first-match lookup preservation, including misses and local shadowing,
  in the parser and kernel theories separately, and covers the explicit and
  vector lookup criteria. The aligned-prefix reuse theorem now uses these
  inputs. It does not establish completeness of the lexer-based dependency
  analysis or the implementation of structural equality.
- **84 · Compare to the full environment.** [75 snapshots](Tests/CheckSession.py)
  matched fresh checks, including diagnostics for changed definitions and
  broken proofs. They also matched clean checks with the round-80 binary.
  [Direct comparison](Tests/CheckSession.lean) with *no* selection matched
  18 client cases (including errors in both policies) and 132 module checks
  over eight examples. Across those consumers, selection omitted 14,573
  theorem, 8,767 equation and 5,271 opaque signature entries. Counts are
  per use, not distinct declarations.
- **85 · Change the program.** [Benchmark](scripts/bench_check.py) on the
  same projects at rounds 80 and 85. Medians of three independent sessions
  in ms with `--timings`; columns count verified modules, not typed modules.
  The final edit changes the scaling divisor, the pending-tool check or the
  game tick ramp, respectively, without editing any proof.

| Project | Public rename (ms) | Modules | Public body (ms) | Modules |
|---|---:|---:|---:|---:|
| Expression VM | 812 → 62 | 13 → 1 | 808 → 60 | 13 → 1 |
| Session engine | 1188 → 274 | 20 → 2 | 133 → 109 | 14 → 1 |
| Snake | 563 → 311 | 12 → 2 | 657 → 96 | 16 → 1 |

`Core.Dispatch` and `Core.History` still recheck after the renames: their
proofs name `Core.Session.cursor` and `Core.Game.restore`. That's intended.
The optimization targets edit latency, not cold verification: cold times
were 811, 2933 and 4356 ms versus 808, 2923 and 4330 ms before selection.

### Read-only session desk (rounds 86–90)

[Run the demo](examples/session_engine#session-desk) with four synthetic
conversations. No Freehand files, provider keys or browser commands.

- **86 · Choose the scope.** The operator names one to eight distinct
  durable session IDs. A fresh loopback URL grants read access to exactly
  this set. No database enumeration. Keep the old single-session `serve`
  command and its wire format separate. [Delivery](examples/session_engine/src/Core/Delivery.xy)
  resolves the slot and checks the session of a reconnect.
- **87 · One consistent read.** [Restore](examples/session_engine/src/Shell/Store.xy)
  the selected logs in order in a single read-only transaction. No locks
  span rendering, sending or sleeping. Missing and invalid logs fail the
  page. An interrupted follow doesn't send a false sync. External SQLite
  writers can remove WAL side files on close; don't open a writable
  fallback or ignore locking to make a read succeed.
- **88 · Render a conversation.** [Desk](examples/session_engine/src/Format/Desk.xy)
  shows first-line titles, statuses, accepted events and tool frames on
  desktop and mobile. Ordinary links give each selection its own document.
  A page works without JavaScript. The active timeline and its status
  follow new commits; inactive titles and badges are a snapshot.
- **89 · Test switching.** Scope `id` and `sync` to `SESSION:POSITION`.
  Never round a session ID through JS numbers. [Native tests](Tests/SessionDesk.py)
  cover equal cursors, simultaneous commits, 64-event pages, interruptions,
  all eight slots in a changing database, corruption and process restart.
  [Firefox](Tests/SessionBrowser.mjs) compared 344 entries over 24 views
  to both SQLite and CLI output, including history navigation, an outage,
  130 new frames, 64-bit endpoints, stale callbacks and disabled script.
- **90 · Check and review.** Native Hammer rediscovers the six new
  [selection laws](examples/session_engine/src/Core/Delivery.hol), including
  the exact result for any supplied resume pair. The [session suite](Tests/SessionEngine.lean)
  now covers 81 behavioral statements across four application modules and
  rejects 34 strict-safe mutations. The project passes 34 strict obligations
  including `Net.Sse`. These statements cover pure decisions, not HTTP,
  rendering, database behavior or event delivery. [Keep HTML local](examples/session_engine/TRANSPORT.md#scoped-navigation-rounds-8690):
  two layouts share a timeline, but both still serve the same application.

### Engineering decisions and backlog

- Keep explicit closure capture ownership, even for lambdas immediately passed
  to a function. Do not infer a different lifetime from non-escape analysis.
- Continue region-flow soundness (including graph construction, not just
  reachability), verified interface semantics, type inference and lowering.
- Extend wrapping and bitwise reasoning from demonstrated gaps; existing
  [bit comparisons](#bytes-benchmark) already support some operations. Keep
  a reproducible slow comparison goal before optimizing proof search for it.
- Benchmark `Array.reserve` on real buffer construction before adding a
  primitive. Consider a checked invalid-ID path for `GcArena`; do not assume
  arbitrary IDs valid. Sorting and library progress are tracked below and in
  the [per-function baseline](Tests/stdlib-coverage.txt).
- Try the HTML helpers in a different application before extracting a
  package. Define authorization and recovery before browser-issued actions.
  Keep editor support and code-to-proof navigation in view as the checking API evolves.

## Elm-inspired application architecture

**One way to organize state and effects, not one way to draw a screen.** Make the
Elm Architecture an idiomatic option in Xylem through ordinary libraries and examples.
The first two applications are a [session engine](examples/session_engine), a
step toward a server-first Freehand port, and [Snake](examples/snake). Keep the language
small. Don't add keywords, a fifth layer, an effect system or a compulsory runtime.

| Layer | Responsibility | Session example | Game example |
|---|---|---|---|
| `core` | Own the model; turn typed messages into a new model and descriptions of work. | Submission, streaming, cancellation, request IDs | Seed, input, simulation ticks, collision rules |
| `format` | Decode boundary events and build a view from a borrow of the model. | Wire records, escaped HTML | Input mapping, geometry, immediate-mode widgets |
| `shell` | Own linear resources, order events, manage subscriptions and run commands. | Persistence, loopback viewer | Clock, window, GPU submission, audio |
| `ffi` | Keep OS and device bindings small and reusable. | Transport and database bindings | Graphics and audio bindings |

Both examples use this shape (substitute the application's own type names):

```elm
update : &Msg -> Model -> (Model, Command)

restore : Model -> &Msg -> Model
restore model msg =
  let (next, _) = update msg model
  in next

replay : Model -> &Array Msg -> Model
replay model messages = Array.fold messages model restore
```

Borrowing a message lets a caller retain its log. Consume the model so owned buffers
can be reused. Commands are data, not closures over handles. Both examples use a sum
with an explicit no-op; return an `Array Command` when one input can request several
operations. Views borrow the model and may take additional presentation inputs.
Neither a command array per entity nor a virtual DOM per frame is required.

Record **inputs**, including external results, seeds and ticks, in order. Replay must
reconstruct the model without running an old tool, starting a second request or playing
sound. Exercise cancellation, stale messages and duplicate delivery. Write the useful
`.hol` laws beside the pure code and test the real shell separately. Extract a shared
library only where both applications demonstrate the need for it.

For Freehand, the server should own durable session state; browser-only details such as
scroll position and focus can stay local. Aim for Xylem application code over reusable
platform adapters. Keep semantic HTML and native game rendering separate. Test against
synthetic events first. A production HTTP listener, full browser transport and compatibility
with the original WebUI need their own design and tests, starting local-only. Do not
assume a new compiler backend, a public agent endpoint or a full UI framework.

### Application campaign: rounds 16–30

| Completed work | Evidence and limits |
|---|---|
| 16–20 · Numerical foundations | [Operation-based contracts](#checked-angle-and-rectangle-contracts-round-16), stable interpolation and normalization, [mixer and synthesis](#mixer-overlap-and-synthesis-bounds-round-20). 344/360 strict-compatible standard-library exports. |
| 21–25 · Streaming and sessions | [Incremental SSE](#incremental-event-streams-rounds-2122) and an [offline session](#offline-sessions-cancellation-and-recovery-rounds-2325) with cancellation and a validated journal. No real provider or tool invocation. |
| 26–30 · Games and presentation | [Replayable game](#a-replayable-game-not-a-shared-renderer-rounds-2628), [typed HTML view](#a-read-only-journal-view-round-29) and [architecture review](#what-the-applications-share-round-30). Separate presentation and scheduling. |

The campaign added 121 named behavioral theorems: 37 numerical, 7 array, 21
streaming, 22 session and 34 game laws. Native Hammer rediscovered all of them
offline. These are separate from the strict trap-safety obligations and from
the application integration tests.

### Application campaign: rounds 31–45

| Checkpoint | Scope |
|---|---|
| 31–35 | [Durable v1 sessions](#durable-cursors-and-transactional-acceptance-rounds-3135): resume, SQLite admission, retries, competing writers and recovery. |
| 36–40 | [Read-only loopback](#read-only-loopback-rounds-3640): browser interaction review, access and resource limits, HTTP, SSE and reconnect. |
| 41–45 | [Incremental rendering](#incremental-presentation-rounds-4142), [game input capture and timing](#game-inputs-and-frame-timing-rounds-4344), [integration review](#what-should-survive-a-restart-round-45). |

These rounds add **52** behavioral theorems: 15 array, 10 session, 12 delivery
and 15 game laws. At round 45, strict checking covered 24/24 obligations for the
session and 39/39 for the game. These counts do not include the application
shells, SQLite, socket code or browser.

### A command and its outcome (rounds 56–60)

**The same journal ending in `Tool` can mean several things.** It can be
an inert recording, a live request not yet claimed, an interrupted attempt,
or work whose result hasn't reached the session. Don't infer which one from
`Waiting` or from a reconnect. The [synthetic clock example](examples/session_engine#synthetic-clock-worker)
keeps three kinds of evidence:

| Record | Identifies | What it means |
|---|---|---|
| Journal | Session + cursor | What the session has accepted. Replay and the viewer read only this. |
| Task | Session + generation + tool frame | A live decision to schedule, the current attempt and its stage. |
| Clock receipt | Same command key, with producing attempt | The **entire** simulated effect. Can outlive cancellation. |

- **56 · Identity.** [Attempt](examples/session_engine/src/Core/Attempt.xy)
  checks the exact ticket on every transition, including retry and publication.
  Retry increments the attempt without wrapping. The nested `job.ticket.attempt`
  bound uses the new record facts; no helper needed to pass a separate `Int`.
- **57 · Scheduling.** [Dispatch](examples/session_engine/src/Core/Dispatch.xy)
  requires an actual `RunTool` from the live transition at the head. Commit
  the request and first ticket together, or neither. A duplicate can confirm
  an existing ticket but never turn an inert log into an executable request.
- **58 · Interruption.** [Store](examples/session_engine/src/Shell/Store.xy)
  separates claim, effect and publication. Only an explicit `work` can tick.
  An uncertain attempt can be replaced **in this example** because the
  ticket check and the whole effect share a writer lock and transaction.
  `recover` can only publish an existing receipt or confirm completion.
- **59 · Cancellation.** A cancellation at the pending cursor stops work
  atomically with the event. Keep the receipt if a tick committed. If
  publication wins, the stale cancellation conflicts. A duplicate publication
  does not append a second result. An old worker cannot target a newer turn.
- **60 · Evidence.** Native Hammer rediscovers [16 attempt laws](examples/session_engine/src/Core/Attempt.hol)
  and [15 dispatch laws](examples/session_engine/src/Core/Dispatch.hol), including
  the connection to the session's request and return transitions. The
  [suite](Tests/SessionEngine.lean) rejects 11 strict-safe mutations with
  interpreter counterexamples. The project checks 33/33 strict obligations.
  [Process tests](Tests/SessionAttempts.py) kill writers during each of four
  transactions, force commit failures and race competing clients. The
  [loopback tests](Tests/SessionPreview.py) confirm a request stays queued
  until CLI work starts and only the published result advances the browser
  cursor. This is **test evidence**, not proof of the database or transport.

### Review and next choices at round 60

A separate local experiment interleaved 120 turns across four session IDs
(including both integer extremes). A Python model tracked the expected event
sequence, ticket, stage, request position and clock receipt. It matched the CLI
and SQLite across 720 events and 180 jobs, including 118 replaced attempts.
Of 114 receipts, 82 were published and 32 retained after cancellation. This
longer run is not in CI; the suite above covers the individual boundaries.

The [checking benchmark](scripts/bench_check.py) was rerun at round 60 with
both new worker modules. The last column adds a **public** arithmetic lemma
without editing executable code or referencing the lemma anywhere. The
preceding column edits the same proof file without changing any theorem.
Medians in milliseconds, three independent sessions per example:

| Project | Cold | Unchanged | View | Private core | Proof file | Public fact |
|---|---:|---:|---:|---:|---:|---:|
| Expression VM | 787 | 10 | 56 | 60 | 11 | 731 |
| Session engine | 2853 | 30 | 86 | 253 | 193 | 1097 |
| Snake | 4128 | 27 | 82 | 193 | 136 | 391 |

The unchanged, view, private core and proof-only checks met their initial
targets of 50, 150, 300 and 500 ms. Cold checking remains expensive.
Adding the public fact to `Core.Session` rechecked `Std.StrSlice`, `Std.Sha256`
and `Std.String` among others. They occur **after** `Core.Session` in the
verification order, not because they use it. This is a reason to investigate
proof visibility and dependencies, not to assume direct imports suffice.
See [rounds 66–70](#verified-inputs-while-editing-rounds-6670) for the follow-up.

- **Formal foundations:** extend the arithmetic bridge to the guards in
  `Attempt.step`. Prove the path matches the selected branch and that an
  unsafe unselected branch creates no executed operation. Continue from
  there to verified interfaces and ownership flows, not a claim about all IR.
- **Tooling and validation:** identify the exact interface dependencies of
  a verification. Keep cold comparisons and test changed proof contexts
  before allowing finer reuse. Preserve the normal mandatory-proof policy.
- **Applications:** the session journal and task store solve different
  problems. Don't build a general scheduler or an interactive browser yet.
  A real external tool needs explicit permission and a way to reconcile
  uncertain effects; absence of a local receipt isn't enough. A useful
  independent test of the architecture is a game replay inspector that can
  seek without playing sounds. Multi-session presentation can stay read-only.

### Inspecting a game without replaying effects (rounds 71–75)

- **71 · Define the cursor.** [Snake inspection](examples/snake#inspect-a-recording)
  distinguishes an input cursor, a count of recorded `Tick` messages and
  the game's own move counter. In the scripted example the third `Tick`
  arrives at input 5 while paused. The move counter is still 2. `--input 0`
  and `--tick 0` both select the initial state.
- **72 · Rebuild, don't trust.** [History](examples/snake/src/Core/History.xy)
  keeps the initial state, one snapshot per 64 inputs and a table mapping
  tick numbers to cursors. The index is opaque and derived from the seed
  and messages, not decoded from disk. [Loading](examples/snake/src/Format/Recording.xy)
  checks the entire ending using the same final lookup that clients use.
  The recording format and `--replay` output are unchanged.
- **73 · Prove the result.** [The 22 history laws](examples/snake/src/Core/History.hol)
  relate each walk and each checkpoint to the sequential fold. For *any*
  seed, tape and in-range cursor `i`, `atInput (build seed xs) i` returns
  exactly the replay of `take xs i` from the initial game. The equality is
  of the **whole state**, including both directions and the generator. The
  tick table starts empty; appending a tick records the new end and other
  messages leave it alone. Old lookups stay stable under either append.
  A [client proof](Tests/GameProofs.lean) uses `seek` without the private
  loops. All 67 strict obligations pass, including 28 in `Core.History`.
- **74 · Use the ordinary view.** [The inspector](examples/snake/src/Format/Inspect.xy)
  answers up to 256 ordered queries sharing one validation. The [shell](examples/snake/src/Main.xy)
  can draw one selection as a BMP through the regular frame builder, without
  a window, audio stream or live command queue. The CLI, JSON parser, file
  handling and pixels are **tested**, not part of the core proof.
- **75 · Generalize.** Two prefix laws moved to [Std.Array](std/Std/Array.hol);
  [Game](examples/snake/src/Core/Game.hol) exports the one-step replay law.
  [Hammer](Xylem/Pure/HammerPlan.lean) can connect a push to its consumer,
  use a prior prefix equation under induction, and introduce an intermediate
  read with an equivalent starting value. [Grind](Xylem/Core/HolSteps.lean)
  can use a field equation on a computed record before splitting it. No game
  names, new kernel rules or longer deadlines. Native search rediscovers
  22/22 history proofs, including four inductions, and 78/78 array proofs.
  Ten wrong but strict-safe history implementations fail the intended law
  and produce interpreter counterexamples.

[Native tests](Tests/GameRecording.py) validate the maximum 65,536-input
recording, malformed suffixes even on initial-state requests, backward and
repeated seeks and sampled pixels in the BMP. The local `--extended` run
compared all 12,752 shuffled queries with a separate Python simulation,
including exact signed 64-bit generator state. No disagreements.

A separate local experiment compared two native builds. Both parsed and
validated the same file and built the index. In the control, only the
sample lookup changed: start `walk` at zero instead of at the nearest
checkpoint. The tape was 8,192 repetitions of a restart with seed 339 and
seven ticks. For a batch, choose one input uniformly in each 256-input
interval, then shuffle (`random.Random(75)` in Python). Both builds had to
match the independent model. Medians of five alternating trials after one
warmup each, including launch, read, validation and JSON output, no BMP:

| Requested input cursors | Walk from zero | Indexed | Simulation steps after validation, before → after |
|---|---:|---:|---:|
| Final input only | 15.6 ms | 13.7 ms | 65,536 → 0 |
| 256 shuffled inputs | 302.2 ms | 14.2 ms | 8,388,282 → 8,122 |

This measures **batch** throughput, not a claim that opening a file or
replaying once is 21× faster. Each independent invocation still validates
all messages; once indexed, every lookup needs at most 63 more steps.

### Review and next choices at round 75

The final [full-environment comparison](Tests/CheckSession.lean) agreed on
132 checks with 14,454 upstream theorem entries omitted across consumers.
The [editing benchmark](scripts/bench_check.py) now ends with a parameter
rename in a public function called by another core module: `Ast.checkedScale`,
`Session.cursor` or `Game.restore`. No change to its behavior is needed.
Median wall time in ms, three independent sessions with `--timings` on
the final examples (including the new game index):

| Project | Cold | Unchanged | View | Private core | Proof file | Unused fact | Public rename |
|---|---:|---:|---:|---:|---:|---:|---:|
| Expression VM | 790 | 10 | 57 | 58 | 11 | 12 | 783 |
| Session engine | 2855 | 30 | 86 | 254 | 192 | 195 | 1175 |
| Snake | 4310 | 31 | 89 | 200 | 139 | 141 | 567 |

The renames rechecked 13, 20 and 12 modules respectively. In the session
engine, `Std.String`, `Std.Sha256` and `Std.StrSlice` alone took about
875 ms. Unlike theorem lists, an earlier module's exported definitions are
still compared in full. Don't simply ignore parameter names: proof parsing,
substitution and diagnostic output must still agree.

- **Foundations.** Continue from the cross-module type bug to proof export
  and use: which constants and constructors can be renamed, substituted and
  unfolded while preserving their meaning and respecting privacy?
- **Tooling.** Establish when a check really observes an upstream definition.
  Start with independent libraries after a project edit. Keep differential
  checks against the full environment, including errors and proof-only uses.
  Do this before trusting a persistent cache.
- **Applications.** Try switching between several read-only session histories
  in the browser. Test stale streams, cursors and reconnects against the CLI
  and database. Keep the existing authority boundary: no real tools or
  browser-issued commands. No shared UI runtime is needed for replay.

## Proof automation and standard-library proofs

**The author chooses the property. The hammer should find a readable proof that still checks
with every external solver removed.** Keep the executable language small. Use real library
properties to decide which automation to build, rather than waiting for a complete prover suite.

Borrow premise selection, parallel search and proof minimization from
[Isabelle/Sledgehammer](https://isabelle.in.tum.de/website-Isabelle2026/dist/Isabelle2026/doc/sledgehammer.pdf)
and combine them with the mix of native tactics and external provers in
[LeanHammer](https://github.com/JOSHCLUNE/LeanHammer#components). Generate ordinary Xylem
`.hol` proofs, not Lean or Isabelle proofs. Solvers help discover proofs; only Xylem's HOL
kernel can certify them.

### Development sequence

1. **Reliable interactive search — implemented.** [`xylem hammer`](README.md#finding-a-proof-with-xylem-hammer)
   tries native tactics and selected facts before starting optional solvers. Inspect local
   adapters with `--list-solvers`. The driver bounds concurrent jobs and elapsed search time
   per goal, handles replies as they arrive and cancels unnecessary workers. It distinguishes
   checked witnesses from candidate values, timeouts, inconclusive searches and solver proofs
   it cannot reconstruct. Suggestions replay offline in the complete proof file. The
   [regression suite](Tests/Hammer.lean) includes simulated slow and dishonest workers as
   well as an equational smoke test for each installed adapter.
2. **Behavioral benchmark — implemented.** [Std.Int](std/Std/Int.hol) has checked laws
   for all six functions. The [benchmark](#behavioral-benchmark) tests discovery, replay,
   rejection of incorrect implementations and reuse by an importing module.
3. **Native proof planning — implemented.** [Bounded search](Xylem/Pure/HammerPlan.lean)
   builds ordinary Isar proofs from introductions, assumptions, conjunctions, Boolean and
   disjunction splits, lemma application, unfolding, structural induction and strong integer
   induction. The existing tactics solve the leaves. Both [structural benchmarks](#structural-benchmark) now pass
   natively from the statements alone, without additional trusted rules.
4. **Broader library proofs — in progress.** [Maybe and Result](#maybe-and-result-benchmark)
   have behavioral laws for all 20 functions. [Array](#array-benchmark) now covers six
   transformations, including exact filtering and heapsort correctness. [String](#string-benchmark)
   covers exact byte search, containment, signed decimal parsing, UTF-8 ranges,
   stripping, replacement and splitting/rejoining. [Path](#path-benchmark) reuses
   these laws for lexical decomposition, joining, extensions and normalization.
   [Bytes](#bytes-benchmark) covers raw byte search, hex and fixed-width binary fields.
   [Base64](#base64-benchmark) and [UUID](#uuid-benchmark) cover canonical text
   encodings. [HashMap](#hashmap-benchmark) checks probing and updates, followed
   by [Args](#args-benchmark) for tokenization and queries. [Date](#date-benchmark)
   checks signed Unix timestamps and proleptic Gregorian conversion.
   [Image](#image-benchmark-pixels-and-clipping-round-6) covers clipped updates
   and [BMP/QOI](#image-benchmark-codecs-round-7). [Rand](#rand-benchmark-round-8)
   checks seeded draws and ranges. [SHA-256](#sha-256-benchmark-round-9)
   checks implementation equations and byte layout. [Math](#math-benchmark-finite-order-round-10)
   starts with finite scaling and order. [Audio](#audio-benchmark-wav-decoding-round-11)
   covers WAV decoding, encoding and mixer placement. [Bounded arithmetic](#bounded-floating-point-arithmetic-round-12)
   supports PCM, RGBA and [rotations](#rotations-and-numerical-counterexamples-round-14).
   See the [latest checkpoint](#numerical-contracts-and-mixer-boundaries-round-15)
   for the remaining trap examples and candidate contracts.
5. **Revisit learned premise selection later.** First show that finding the right facts, rather
   than applying them, is a bottleneck on a larger theorem library. Keep a local, deterministic
   fallback and require no network service.

### Behavioral benchmark

Run the same [integer suite](Tests/IntProofs.lean) as CI from the repository root:

```sh
lake build xylem xylem_test
.lake/build/bin/xylem_test intproofs

# Optional: repeat with each selected solver individually, bypassing native discovery.
XYLEM_BENCH_SOLVERS=z3,cvc5,alt-ergo .lake/build/bin/xylem_test intproofs
XYLEM_BENCH_SOLVERS=all .lake/build/bin/xylem_test intproofs
```

The integer baseline is **14/14 automatic**. The suite parses the checked-in `.hol` file,
replaces all 14 proof tactics in memory, and checks that each goal has the same conclusion
and no previous answers in scope. Each theorem currently has one separate `by` line and
gets no structural hints. Missing a native proof fails CI. External scores and elapsed
times are observations, not pass thresholds.

| Laws | What they specify |
|---|---|
| `min`, `max` | Bounds and selection of an actual input, together determining the answer. |
| `abs` | Nonnegativity and magnitude, excluding the minimum machine integer. |
| `clamp` | Bounds, in-range identity, idempotence and the exact result for ordered endpoints. |
| `saturatingAdd`, `saturatingSub` | Exact when representable; otherwise the appropriate endpoint of the signed 64-bit range. |

The suite also checks **17 wrong implementations**. Each must pass strict verification
with just the safety contract, then fail an ordinary check on its designated behavioral
law in isolation. The kernel must also check a concrete counterexample; failure to find a
proof is not enough. For example, clamping a low value to the *upper* endpoint still
satisfies bounds, in-range identity and idempotence. `clamp_spec` rejects it: `clamp 0 1 2`
would return `2` rather than `1`.

Search time includes discovery and reconstruction, with a three-second limit per goal.
Replay time measures one extra kernel check of each suggested tactic, not a full build.
The suite separately verifies the whole file in strict mode. On partial external runs,
unsolved goals retain the original proofs for that final check only; they earn no credit.
This benchmark favors arithmetic and doesn't measure general prover quality. Record
assisted proofs separately when adding goals with induction or other supplied structure.

### Maybe and Result benchmark

Run `.lake/build/bin/xylem_test adtproofs`. Like `intproofs`, it accepts the optional
`XYLEM_BENCH_SOLVERS` environment variable. The [shared harness](Tests/ProofBenchmark.lean)
removes whole proofs, including induction choices and all branch tactics. It checks the
original statements and empty proof contexts, replays each suggestion, then checks the
rebuilt file under strict verification. Neither suite needs a solver for native discovery.

| Module | Native baseline | Properties |
|---|---:|---|
| [`Std.Maybe`](std/Std/Maybe.hol) | 24/24 | Constructor tests, map identity/composition, chaining identities/associativity, extraction and recovery, conversion to `Result`, filter behavior and idempotence. |
| [`Std.Result`](std/Std/Result.hol) | 27/27 | Constructor tests, `map` and `mapErr` identity/composition and commutation, chaining identities/associativity, extraction and recovery, both `Maybe` projections. |

The [regression suite](Tests/AdtProofs.lean) also checks that all statements survive
printing and reparsing, that a [client](README.md#combining-maybe-and-result-laws) can
use both interfaces at concrete types, and that one wrong implementation per operation
fails the designated proof. A generic `map` returning its input would already violate its
type. To isolate the behavioral check, the suite specializes the real bodies and laws to
`Int` payloads. All 20 mutants must pass strict safety checks alone, fail their law and
have a closed kernel-checked counterexample, including concrete callbacks. Seven edits
are also tested at their original generic signatures. The generic library is unchanged.

In a local three-second-per-goal comparison, native discovery and the Z3, cvc5 and
Alt-Ergo paths each produced 51/51 replayable proofs. Of the 51 native proofs, 32 were
single tactics and 19 used induction. External runs bypass native *discovery*, but still
need kernel reconstruction. Multiple specializations of `map` now coexist in a single
SMT query; after a refutation, constructor splitting can recover a structured proof using
only the solver's selected facts. E and SPASS each produced 9/51 certified results;
Vampire, Zipperposition and veriT produced none. These are results for the current
**adapters**, not solver rankings. In particular, veriT rejected the datatype queries,
and the TPTP paths did not report theorem status for many goals. Improving or explicitly
identifying unsupported translations remains separate from library verification.

### Array benchmark

Run `.lake/build/bin/xylem_test arrayproofs` after the build above. The
[78 theorems](std/Std/Array.hol) include 30 proofs by strong integer induction.
The author supplies the statements, including the invariants. The
[benchmark](Tests/ArrayProofs.lean) removes **all** their proofs before search,
not just the final tactic in each block. Native Hammer solves **78/78 in file order**.
Unlike the independent integer and ADT benchmarks, a later goal can use the replayed
solutions of earlier goals. No stored solution, induction choice or external solver
is supplied. The rebuilt file passes all 129 strict checks with the whole module,
including its self-test, in scope. A second run rediscovers all 78 with the real CLI
and `--solvers none` in a temporary strict project, with safety facts also in scope.

| Operation | What the public laws establish |
|---|---|
| `map` | Same length and the mapped value at every valid index; identity and composition by array extensionality. |
| `fold` | Empty input, singleton, extension by one push and splitting at an arbitrary concatenation boundary. |
| `take`, `drop` | Lengths, reads, prefix extension by one push, taking all elements, and recombining a prefix with its suffix. |
| `mapIndexed` | Same length; the callback receives the original zero-based index and value. |
| `contains` | False exactly when no in-bounds element equals the needle. |
| `reverse` | Same length, the reflected index `length - 1 - i`, and reversing twice is the identity. |
| `filter` | Exactly the matching subsequence, with order and duplicate counts intact. Also a length bound, predicate satisfaction and complementary counts. |
| `sortBy`, `sort` | Same length and a permutation for any comparator. Every earlier position is at most every later one under the two order laws below. |

**Exact filtering.** `filter_empty` and `filter_push` determine the result by
induction on the last input. Popping a pushed element restores the original array;
the accumulator lemma accounts for the reversal at the end. In particular, swapping
the first and last inputs still passes all three older laws, but fails `filter_push`.

**Sorting.** `sortBy_perm` and `sort_perm` say that every observation unchanged
by in-bounds swaps is preserved. One such observation counts the occurrences of a
given value. [Lean](Xylem/Proofs/Core/HolKernel.lean) proves this specification
equivalent to `List.Perm` (`arrSwapInvariant_iff_perm`) and proves that the two
filter equations characterize `List.filter` (`arrFilter_eq_filter`). The Xylem
kernel separately checks the equations and permutation laws on the library code.

For `sortBy_sorted` and `sort_sorted`, define `x ≤ y` to mean `cmp x y` is not
`GT`. Require **totality** and **transitivity** of this relation, including for
`Ord.compare`. Sifting restores the parent/child ordering without touching the
sorted suffix. The heap root then dominates every element: follow the parent at
`(j - 1) / 2` by strong induction. Each drain step extends the sorted suffix by one.
This does not prove stability among equivalent elements.

**Regression checks.** All 22 wrong implementations must pass strict checks with
only the safety contracts, fail their designated behavioral theorem and give a
wrong result on a concrete program in the Core interpreter. Replacing a swap with
an overwrite tests permutation; returning the input unchanged passes permutation
but fails sortedness. The suite also removes each comparator law in turn from
both sortedness statements and checks that replay fails. A separate
[client](README.md#using-array-laws-without-unfolding-a-loop) specializes public
laws to `Int` without seeing private loops.

### String benchmark

Run `.lake/build/bin/xylem_test stringproofs` after the build above. The
[suite](Tests/StringProofs.lean) erases all proofs in each module before
rediscovering them in order. Native Hammer can use verified imports and earlier
replayed results, not stored local answers. It repeats discovery with strict
checks enabled and tests client proofs without access to the private loops.
No external solver is needed.

| Module | Native rediscovery (both modes) | Strong inductions | Strict checks | Safe mutations rejected |
|---|---:|---:|---:|---:|
| [Std.Char](std/Std/Char.hol) | 2/2 | 0 | 6/6 | 1/1 |
| [Std.StrSlice](std/Std/StrSlice.hol) | 9/9 | 2 | 30/30 | 5/5 |
| [Std.String](std/Std/String.hol) | 58/58 | 10 | 93/93 | 31/31 |

| Operation | What the equations establish |
|---|---|
| `bytesMatchAt` | Equality of the two byte ranges at **every** position, in both directions, for in-bounds windows. |
| `startsWith`, `endsWith` | The needle fits and all its bytes agree at the corresponding end. |
| `indexOf`, `find`, `lastIndexOf` | `Just k` iff `k` is the first (respectively last) fitting match. `Nothing` iff no offset matches. Overlapping hits count. |
| `contains` | Exactly the same decision as asking whether `indexOf` returned a value, despite using a separate loop. |
| `parseInt` | One optional ASCII sign, at least one ASCII digit, and a value in the signed 64-bit range. Otherwise `Nothing`. |
| `stripPrefix`, `stripSuffix` | `Nothing` on mismatch, otherwise exactly the remaining slice. Appending the two pieces in order recovers the input. Also proved for the slice API. |
| `replace` | Replace every leftmost non-overlapping occurrence. An empty or absent needle leaves the input alone. |
| `split`, `splitOwned` | Split on every occurrence of a character, always producing at least one segment. Converting to owned strings preserves every segment. |
| `join`, `joinSlices` | One separator between each pair of elements, including empty ones. Rejoining a split with the same delimiter returns the input. |

**Offsets and slices.** The search and parsing results cover the borrowed versions
as well. The public search laws use bounded quantifiers over byte indices, not
private predicates. `grind` can use an observed mismatch to rule out a universal
match and a known hit to exclude a range of earlier or later offsets. It derives
these steps with kernel rules, including congruence and constructor injectivity.
[Lean](Xylem/Proofs/Core/StringSearch.lean) shows that the match condition is
exactly equality of byte extracts with a fit check. It also shows that the Core
interpreter's `StrSlice.trySub` returns the needle at such a match if the needle
is nonempty or the match is first or last. The qualification matters: a zero-byte
comparison can succeed inside a multibyte character.

**UTF-8 range rules.** The [HOL kernel](Xylem/Core/HolKernel.lean) checks the
premises for adjacent range concatenation, whole-string matches, successful
character reads, character width and checked slicing. The [conversions](Xylem/Core/HolStrings.lean)
used by `grind` derive boundary witnesses before rewriting a slice. Numeric bounds
alone are insufficient, even when the two offsets coincide. [Lean fidelity
lemmas](Xylem/Proofs/Core/StringRanges.lean) relate these rules to the Core
interpreter, including its actual endpoint checks and UTF-8 suffix decoder.

**Replacement.** The loop equations distinguish a short tail, an unsuccessful
search and a first hit. On a hit at `k` the loop appends the unmatched gap and
replacement, then resumes at `k + String.length needle` in the *original* input.
The progress theorem keeps that cursor in bounds and on a UTF-8 boundary.
[Lean](Xylem/Proofs/Core/StringReplace.lean) proves that these equations and the
search laws determine exactly the output of a separate byte scan. It copies
one byte on a miss and consumes the entire needle on a hit; it never calls
`indexOf`. The public `replace_absent` and `replace_empty` laws do not mention
any private helper.

**Splitting.** `Std.StrSlice` cannot import `Std.String` without a cycle. Its
`split_join` theorem instead quantifies over any function that obeys the join
law for `Array.push`. `Std.String` supplies `join_push` and proves that the
borrowed and owned [round trips](README.md#splitting-and-putting-a-string-back-together)
agree. This alone would permit a useless splitter returning `[input]`. Separate
entry, hit, skip and final-segment equations pin down the result.
[Lean](Xylem/Proofs/Core/StringSplit.lean) proves that they yield exactly
`(s.toList.splitOn delim).map String.ofList`. The byte loop skips continuation
bytes one by one, but none can be a delimiter. The converse round trip for
arbitrary input arrays is **not** claimed.

**Decimal parsing.** Four HOL equations describe sign handling, the digit step,
the terminal result and the owned wrapper. The step uses `10 * magnitude + digit`
in mathematical integers, not the implementation's negative accumulator and
quotient/remainder guards. [Lean](Xylem/Proofs/Core/StringDecimal.lean) proves
that any parser satisfying these equations agrees with unbounded decimal
evaluation followed by **one** signed range check. It proves this by induction on
the remaining bytes: no suffix can bring an oversized magnitude back into range.

**Scope and regression tests.** The HOL kernel checks the actual library
implementations. The Lean proofs independently interpret the primitive rules
and characterize the equations; the two checks are not an end-to-end proof of
LLVM or the native runtime. All 59 public functions across these three modules
are unconditionally strict-compatible. This does not specify every function's
behavior. In particular, the `Char.toInt` bounds also discharge the safety checks
for ASCII case conversion, without proving the conversion's result.

Each of the 37 mutated implementations must pass safety alone, fail its named
behavioral theorem and give a wrong answer in the interpreter. Cases include
returning the wrong overlapping search hit, rejecting `Int.minValue`, dropping
a replacement's unmatched gap, losing the last empty field and starting the
splitter with no scanning budget. The suite also rejects missing range guards
and ill-typed primitive rules. Previous safety findings include the padding
overflow at `Int.minValue` and the need to compare termination counters only
within recursion cycles, without skipping argument checks or preconditions.

### Path benchmark

Run `.lake/build/bin/xylem_test pathproofs`. The [suite](Tests/PathProofs.lean)
erases all 48 [proofs](std/Std/Path.hol) and rediscovers them in order, both
normally and in strict mode, with external solvers disabled. It checks five
[client proofs](README.md#reconstructing-a-file-name) with private helpers
hidden. All 11 public operations are unconditionally strict-compatible (47
local safety obligations). The only explicit contracts are on private loops.

| Operation | Checked behavior |
|---|---|
| Trailing slash scan | Returns a UTF-8 boundary, never erases a nonempty input, removes only `/`, and leaves no trailing slash except the root. Repeating the trim is a no-op. |
| `parent`, `fileName`, `dirname`, `basename` | Split at the last slash after trimming. A single component is its own name with empty parent. The root is its own parent with empty name. The name plus the **original** prefix reconstructs the trimmed string. |
| `isAbsolute`, `join`, `joinAll` | A leading slash means absolute. An empty child leaves the base untouched; an absolute child replaces it. The empty and push equations specify the entire left-to-right fold. |
| `stem`, `extension`, `withExtension` | Use the last dot only if it is neither first nor last. Stem plus extension equals the file name. Changing the extension handles a missing leading dot, removal and an empty file name. |
| `normalize` | Split at `/`, start with an empty stack, skip empty and `.` segments, push ordinary names, cancel `..` against a name, retain unmatched `..` only on relative paths, and render an empty stack as `/` or `.`. |

**Reuse and safety.** The verifier uses `Std.String.lastIndexOfSlice_last` and
three checked local range lemmas to justify slices. [Lean](Xylem/Proofs/Core/StringRanges.lean)
checks the UTF-8 facts behind ASCII boundaries and slice lengths and reads.
For a one-byte needle the pointwise match test reduces to a single comparison
only after proving the quantified interval contains exactly that index.

**Normalization.** HOL checks the initial state, each stack transition and the
rendering equations against [the source](std/Std/Path.xy). Separately, the
[Lean characterization](Xylem/Proofs/Core/Path.lean) interprets arrays as lists
using the exact split result and the two join laws. It proves that any operations
satisfying the equations agree with a reference fold whose stack is reversed.
Surviving names are nonempty, slash-free and survive a second scan. Consequently
normalization is idempotent and preserves absolute versus relative status. These
are Lean consequences of the equations, not additional exported HOL theorems or
an end-to-end backend proof. No symlink or filesystem semantics are assumed.

All 27 mutation tests reprove the range lemmas on each changed implementation,
require strict safety to pass, then require a designated theorem to fail and an
interpreter counterexample. Even an identity normalizer is idempotent and
preserves absoluteness; the transition and rendering laws specify more.

### Bytes benchmark

Run `.lake/build/bin/xylem_test bytesproofs`. The [suite](Tests/BytesProofs.lean)
erases all 71 [proofs](std/Std/Bytes.hol) before native discovery. Hammer
reconstructs them in order, including four strong inductions, in both ordinary
and strict mode without external solvers. Six [client proofs](README.md#reading-back-an-appended-word)
exercise the published interface. All 33 public functions are unconditionally
strict-compatible (145 safety obligations); only private helpers need contracts.

- **Search.** A slice denotes the visible bytes, including NUL and invalid UTF-8.
  `sliceEq` requires equal lengths and agreement at every offset. `startsWith`
  requires sufficient length and agreement on the prefix. `indexOf` returns the
  first fitting match (zero for the empty needle), or `Nothing` exactly when no
  position matches. All three use one comparison loop.
- **Binary fields.** Layout equations specify little- and big-endian writes
  independently of reads. Read-after-write works after any prefix. U16 keeps the
  low 16 bits; U32/U64 and signed I32/I64 preserve the entire word. The bounds
  laws reject negative offsets and short buffers. F32/F64 go through the exact
  `fromBits (toBits v)` operation, not an axiom that every bit pattern denotes a
  valid float. Writing canonicalizes negative zero; reading raw NaN or infinity
  returns `Nothing`.
- **Hex.** HOL checks the digit functions, both loop transitions, termination
  cases, encoder length, UTF-8 rendering on success and odd/even input dispatch.
  [Lean](Xylem/Proofs/Core/BytesHex.lean) shows these equations imply successful
  UTF-8 conversion through the interpreter, two lowercase ASCII digits per
  byte and `fromHex (toHex xs) = Just xs`. Acceptance is exactly even byte
  length and only `0–9`, `a–f`, `A–F`. Re-encoding accepted text changes only
  `A–F` to lowercase. These are consequences of the equations under the list
  interpretation of arrays, not additional imported HOL theorems.

**Automation.** [Bit comparison](Xylem/Core/BitWires.lean) traces each output
bit through logical shifts, truncation, zero extension, reinterpretation and
AND/OR. [Lean proofs](Xylem/Proofs/Core/BitWires.lean) establish soundness of
successful comparisons for arbitrary input assignments and check the primitive
operations against the interpreter. The typed HOL translation is part of the
kernel; this is not an end-to-end proof of the compiler. `grind` reduces nested
push lengths inside array bounds checks. Hammer tries a composition law for two
wrapped calls before expanding either underlying implementation.

**Negative checks.** All 35 changed implementations must pass safety, fail the
specified theorem and give an incorrect result in the interpreter. One reverses
both the writer and reader: it still proves the *same* U16 round trip, but fails
the byte layout. Four weaker shift and index contracts must fail safety itself.
The interpreter and optimized and sanitized native builds exercise all 256 byte
values, nonzero slice offsets, high bits, signed extrema and special float patterns.

### Base64 benchmark

Run `.lake/build/bin/xylem_test base64proofs`. [24 HOL laws](std/Std/Base64.hol)
check the alphabets, byte groups, exact tail decisions, error priority and byte
offsets, and entry points. In particular `Zh==` is not another spelling of
`Zg==`. A private one-byte remainder check protects the second read even on
inputs already excluded by the public length filter. All four exports pass
strict mode without conditions (293/360 library functions after this round).

[Lean](Xylem/Proofs/Core/Base64.lean) interprets the scan equations over byte
lists with all failures projected to `none`. The consequences include both
round trips, lengths `4 * ceil(n/3)` and `ceil(4*n/3)`, and exact acceptance:
standard input must equal the padded encoding, URL input may equal either
the padded or unpadded URL encoding. URL output is unpadded. These are Lean
consequences of the laws, not additional imported HOL theorems. ASCII output
uses the [same UTF-8 proof as hex](Xylem/Proofs/Core/Ascii.lean).

The arithmetic checker now uses the typed range of `Byte.toInt`, including
results of reads. The [suite](Tests/Base64Proofs.lean) checks offline Hammer
replay, 15 strict-safe mutants and both backends on all byte values and an
independent alphabet vector.

### UUID benchmark

Run `.lake/build/bin/xylem_test uuidproofs`. [18 HOL laws](std/Std/Uuid.hol)
check exact lengths and errors, digit and separator handling, version and
variant masks and the correspondence of validation with parsing. The parser
checks spelling, **not** version or variant. A private short-pair check keeps
even malformed scan states safe. All four exports are unconditional (297/360).

[Lean](Xylem/Proofs/Core/Uuid.lean) relates the two indexing schedules and
proves that 16 bytes round trip through 36 bytes of ASCII. Parsing succeeds
with a given byte sequence iff it has 16 bytes and formatting it gives the
input with just `A`–`F` folded to lowercase. Generation instead round trips to
the v4-masked input: six fixed bits and 122 payload bits. As for Base64, these
are consequences of the interpreted scan laws, not imported HOL facts.

The [suite](Tests/UuidProofs.lean) checks both backends, 12 strict-safe
mutants and offline replay. Hammer tries the head definition of a guarded
computation law before expanding helpers and instantiating safety lemmas.

### HashMap benchmark

Run `.lake/build/bin/xylem_test hashmapproofs`. The [22 laws](std/Std/HashMap.hol)
check both probe paths, first-tombstone reuse, the old value on removal,
counts, fallback lookup and all four update cases. A modification preserves
the stored representative key even if custom equality accepts a different
query key. The [tests](Tests/HashMapProofs.lean) include 15 strict-safe
mutants, a native/interpreter collision chain with owned values, and two
offline discovery runs. All 20 exports are unconditional (299/360).

A replacement now exports as a pair of `set` and `get` on the same input,
with a [Lean check against the interpreter](Xylem/Proofs/Core/HolKernel.lean).
The last-write-wins lemma follows by array extensionality. Hammer looks for
such laws inside returned records and tries both named entry points in a
wrapper equality without expanding recursive searches in its premises.

[Lean](Xylem/Proofs/Core/HashMap.lean) interprets the probe equations over
indexed reads. A full walk from a valid start visits every index once.
Read-after-insert assumes a spare empty slot and reflexive matching of the
inserted key. Deleting the unique match removes it, without hiding other
keys in its collision chain. These results do not establish that resizing
maintains those invariants, or that arbitrary custom hashes respect equality.

### Args benchmark

Run `.lake/build/bin/xylem_test argsproofs`. The [21 laws](std/Std/Args.hol)
cover argv[0], every transition, the public queries and splitting at the first
`=`. Both slices are on UTF-8 boundaries and rejoining loses no bytes. A value
option takes its next token literally, even `--`. A missing value becomes a
flag. An unconsumed `--` switches to literal mode for the entire suffix.
All seven exports are unconditional (301/360); the [suite](Tests/ArgsProofs.lean)
checks both backends, 19 strict-safe mutants, a nonadjacent slice rejection
and two offline replay modes, including three [client proofs](README.md#checking-a-command-line-default).

[Lean](Xylem/Proofs/Core/Args.lean) relates the cursor equations to a token trace
and proves no duplicate flags, positional order and last assignment wins under
ordinary lookup/insert semantics. This does not prove the map representation
invariant. `grind` now matches a negated observation at its underlying call
(also used in the two new `Std.Array.contains` laws) and joins neighboring
slices using proved offset equalities. The HOL reader infers result-only type
parameters of calls like `Std.HashMap.new ()` from concrete fields and parameters.

### Date benchmark

Run `.lake/build/bin/xylem_test dateproofs`. [14 HOL laws](std/Std/Date.hol)
check both calendar equations, exact sub-day decomposition and recomposition,
zero padding and format assembly. Strict verification discharges 75 checks.
`fromUnixMs` and all three formatters accept every `Int`. Only `toUnixMs` has
an exported condition: ordinary field bounds and a representable mathematical
millisecond count. This is **not** a calendar validator: April 31 passes the
field bounds. The [suite](Tests/DateProofs.lean) checks the two extreme instants
in a strict client and rejects both one-millisecond excursions, a weakened
contract, a mathematically equivalent overflowing product and 16 strict-safe
behavioral mutants. Both backends exercise negative years and century boundaries.

The [Lean model](Xylem/Proofs/Core/Date.lean) checks the equations against
independent January–December month lengths and the Gregorian leap rule. It
proves monotonicity of the year index inside a 400-year era, checks the first
and last ordinal of each year and extends by periodicity. Every signed millisecond
yields a valid UTC value meeting the contract and converts back exactly. Every
valid UTC value with a representable timestamp survives the other direction.
These are consequences of a Lean transcription, not automatically exported
round-trip lemmas for `.hol` callers. In particular, a strict project cannot yet
infer the precondition of `Date.toUnixMs &(Date.fromUnixMs ms)` for arbitrary `ms`.

Two fixes matter here. `/` already rounds down for positive divisors, so an
extra correction for truncation merged February 28 and 29 of year zero. Also,
the start of the earliest representable second is 192 ms below `Int.minValue`.
Rebasing the product by one second avoids intermediate overflow. The general
arithmetic checker propagates affine bounds and relates a remainder to its
quotient when the divisor is proved to be a fixed positive integer.

**Five-round checkpoint:** 289 → 306 of 360 strict-compatible exports (85%):
304 unconditional, `Int.abs` and `Date.toUnixMs` conditional. This counts trap
safety, not full functional correctness. At this checkpoint 36 first blockers
concerned finite floats, 14 integer overflow and four bounds.

### Image benchmark: pixels and clipping (round 6)

`Std.Image` is an open record. `getPixel` and `setPixel` must work even
when `height` and `width` are huge and just the first few pixels exist.
Check addressability before multiplication, keeping a fast path for normal
sizes. Clip rectangles to dimensions and the buffer's complete pixels
(including a partial final row) **before** iteration; a rectangle reaching
past `Int.maxValue` no longer overflows or walks the invisible part.
`toRgbaU32` checks the product against capacity without forming it first.

- 28 offline-rediscovered laws in `std/Std/Image.hol`: construction and
  length, exact channels and missing pixels, read-after-write, noninterference
  at every other byte, clipped loop equations and per-index packing.
  `Xylem/Proofs/Core/Image.lean` shows why disjoint coordinates cannot
  alias and lifts the single-point update law to the exact mathematical
  rectangle at an arbitrary readable pixel.
- General automation: `x ≤ limit / d`, `d > 0` bounds `x*d` (soundness in
  `Xylem/Proofs/Core/HolKernel.lean`); reduce length through chains of
  updates. Reduce array observations exposed only in an instantiated
  lemma's guard, too. The [client regression](Tests/ImageProofs.lean)
  reuses `Std.Image.read_written` through opaque imports on a four-byte
  literal and rejects the same proof on three bytes. Recognize record-valued
  recursive steps. For a bounded counter and a read from a recursive
  array builder, try induction on the counter with just that builder
  before unfolding helpers at each index. For a read after an update,
  try both calls with their shared nonrecursive helper unless the goal
  already names it. All plans still replay in the kernel.
- Five of nine `Image` exports now unconditional, up from one (310/360).
  The next round checks the whole file, including the codecs.

### Image benchmark: codecs (round 7)

Run `.lake/build/bin/xylem_test imageproofs`. With the 38 additional
[codec laws](std/Std/Image.hol), all nine exports are unconditional
(314/360). Native Hammer can replay all 66 statements offline. There are
341 strict obligations for the whole file. A shrinking, prevalidated BMP
byte window avoids repeated coordinate products; the 24-bit row path
skips padding and supplies opaque alpha. The 32-bit path preserves alpha.
The [Lean consequences](Xylem/Proofs/Core/Image.lean) cover signed and
unsigned header arithmetic, padding, bounds on both row orders, inversion
of bottom-up BGRA groups and QOI delta/field round trips, including wrap.

QOI regression: opaque black has hash 53. A first RUN (`0xc0`) followed by
INDEX 53 used to decode to one black pixel and one **transparent** pixel.
The decoder now updates the initially transparent table on RUN too. Checked
step laws cover all six opcode families, shortened payloads, the pending
run and its 62-pixel limit, the encoder's delta choice and end marker.
`grind` can use named intermediate results at multiple sites in a recursive
continuation. Hammer tries the head equation of a guarded array constructor
before comparing all elements extensionally.

These are not whole-file codec inverse or canonical-acceptance theorems.
The decoder still reserves eight bytes without validating the marker, and
stops at the declared pixel count. The [tests](Tests/ImageProofs.lean)
include hand-built streams independent of the corresponding encoder,
malformed and extreme records, 21 strict-safe behavioral mutations and
negative tests of the product rule.

### Rand benchmark (round 8)

`.lake/build/bin/xylem_test randproofs` exercises 12 [laws](std/Std/Rand.hol)
and 22 strict obligations. [Tests](Tests/RandProofs.lean) reject 12
strict-safe mutations. All eight public operations are unconditional.
`nextIntRange` preserves the seed and returns `lo` if `hi ≤ lo`; otherwise
it advances once and stays in the inclusive interval, even across the entire
signed range. **Not uniform in general**: reducing modulo a non-divisor
biases the result; very wide intervals can map several words to the sum of
the floor halves. Only the comment changed, not seeded output. The
[Lean consequences](Xylem/Proofs/Core/Rand.lean) characterize the logical
shifts as exact unsigned buckets before signed conversion: the 24/53-bit
numerators fit in the significands and give dyadics in `[0,1)`. These are
not statistical tests of independence or a verification of hardware rounding.

- Recover a relational lower bound on a divisor by cancellation with an
  existing inequality. Recognize signed `UInt64.wrappingToInt` bounds.
  Hammer follows a tuple-result bound to its nonrecursive producer.
- Finite scaling: multiplication by a finite literal of magnitude ≤ 1
  or division by one of magnitude ≥ 1 cannot overflow. Test at **target**
  precision; signed zeros compare equal. The [arithmetic soundness proof](Xylem/Proofs/Core/HolKernel.lean)
  models magnitudes in least-subnormal units. As with sqrt and integer
  conversion, it assumes primitive IEEE semantics, here comparison with
  one, literal equality and finite rounding within the representable range.
  No assumptions about the RNG, real-arithmetic rewriting or unchecked
  solver results. This also verifies `Math.degToRad` (318/360 overall).

### SHA-256 benchmark (round 9)

`.lake/build/bin/xylem_test sha256proofs` checks [25 laws](std/Std/Sha256.hol)
(offline replay, including two integer inductions), 65 safety obligations
and all five public operations unconditionally (323/360). Instead of adding
padding to a potentially maximal signed length, use offsets within the current
64-byte block. Only real reads need a global index. Exactly 56–63 bytes in
the final fragment require a separate length-only block. A full block is
followed by a fresh marker block. The string path borrows the UTF-8 view;
`Std.Bytes` writes the digest and renders lowercase hexadecimal.

- Checked length equations now help automatic safety verification. In
  particular the two schedule loops keep the workspace at 64 words. Both
  public digest functions always return 32 bytes. The implementation laws
  specify marker/zero/count placement, big-endian loading and writing,
  schedule, round, feed-forward, traversal and initialization separately.
- [Lean](Xylem/Proofs/Core/Sha256.lean) proves that the padding equations
  give the minimal multiple of 64 and the right byte at every position,
  including the big-endian bit count for the standard byte-aligned domain
  (`n < 2^61`). Trap safety does not extend the standard's message domain.
- [Tests](Tests/Sha256Proofs.lean) check all 64 round constants, the RFC
  known answers, independent reference digests at 55/56, 63/64/65,
  119/120 and 127/128/129 bytes, raw binary data, UTF-8 and five strict-safe
  serialization errors. This checks implementation conformance, not a
  machine-checked end-to-end digest equivalence theorem.

### Math benchmark: finite order (round 10)

Run `.lake/build/bin/xylem_test mathproofs`. [29 HOL laws](std/Std/Math.hol)
cover both precisions: selection, bounds, commutativity and associativity of
`min` and `max`; clamp selection, bounds, in-range identity, idempotence,
monotonicity and equivalence to nested selectors; the rounded scale in
`degToRad`. For clamp's interval laws the endpoints must be ordered. With
reversed endpoints the first matching guard still wins.

- `Float.min` and `Float.max` (also `Float32`) unfold to comparison and
  selection, using the first input on ties. Both evaluated arguments must
  be finite. [Lean](Xylem/Proofs/Core/Math.lean) checks the HOL bodies and
  interpreter equations. For comparisons the [arithmetic checker](Xylem/Core/HolKernel.lean)
  orders finite values using integer ranks, separately for each precision,
  with a single rank for both zeros. [Soundness](Xylem/Proofs/Core/HolKernel.lean)
  assumes the primitive finite order. Rank differences are **not** floating
  differences; there is no assumption of exact real arithmetic.
- All 29 proofs replay offline. `Math` has 17 of 43 public functions
  available unconditionally, not a whole-module strict pass. The [suite](Tests/MathProofs.lean)
  checks every theorem and requires a strict importing client using the
  seven covered functions. It rejects seven strict-safe mistakes, missing
  finiteness evidence and invalid interval laws. In both backends,
  `Math.radToDeg 1.0e38f32` traps even though the input is finite.

**Rounds 6–10 checkpoint:** 306 → 327 of 360 strict-compatible exports
(90.8%): 325 unconditional, `Int.abs` and `Date.toUnixMs` conditional.
24 of 27 `core` modules have no remaining public gaps (`Std.File` is
`shell`, outside coverage). These rounds add 132 offline-rediscovered laws
and 45 rejected behavioral mutations. All three newly complete modules
pass whole-file strict checks: Image 341, Rand 22, Sha256 65.

### Audio benchmark: WAV decoding (round 11)

Run `.lake/build/bin/xylem_test audioproofs`. `decodeWav` accepts arbitrary
byte arrays under strict checking (328/360). The scanner carries a bounded
payload span and finishes decoding inside the validated branch. It preserves
the existing 64-chunk limit, last `fmt ` and `data` wins in either order,
word padding, and tolerance of a missing final pad. This isn't canonical
RIFF validation: the declared container length, byte rate and block align
are not authoritative, and trailing bytes may be ignored.

- [29 HOL laws](std/Std/Audio.hol) cover both little-endian readers, signed
  conversion, the scan transitions, frame alignment, decoded sample count
  and order (divide by 32767, then saturate), and a public success invariant.
  [Lean](Xylem/Proofs/Core/Audio.lean) relates the signed bytes and checks
  alignment and unique sample offsets. No exact analog round-trip claim.
- `grind` can now step a producer in an **antecedent** `f xs = Ok w` and
  specialize a checked postcondition or a strong induction hypothesis at
  the observed constructor. This includes proving the domain for the new
  state. [Hammer](Xylem/Pure/HammerPlan.lean) looks for postconditions of
  immediate callees and relevant helper bounds. No new kernel inference.
- All 29 laws were rediscovered offline. [Tests](Tests/AudioProofs.lean)
  include 12 strict-safe mutations, malformed and independently constructed
  PCM16 inputs, and a [strict byte-rate client](README.md#using-a-decoded-wav-header-safely)
  that fails without `decodeWav_format` or with an overflowing multiplier.

### Bounded floating-point arithmetic (round 12)

The [kernel](Xylem/Core/HolKernel.lean) decodes rounded finite literals as
signed integers in units of the target's least subnormal. A finite term
with a lower and an upper endpoint has magnitude at most the larger of
their absolute values. A missing side defaults to the largest finite
magnitude. Negated comparisons need both operands finite. These bounds
are separate from the order solver and from arithmetic on program `Int`s.

- On `+`, `-`, `*` and division by nonzero literals the exact bound is
  checked **before** rounding. Since zero is representable, rounding to
  nearest errs by at most the magnitude of the exact result. The bound
  propagated to the next operation can therefore be loose (up to twice
  the exact bound, capped at the largest finite magnitude). This can miss
  safe computations; it never assumes exact floating-point algebra.
- [Lean proof](Xylem/Proofs/Core/HolKernel.lean): `FloatBounds.bound_sound`
  and `knownFloat_sound` feed `Thm.arithDecide_sound`. The model specifies
  primitive literal interpretation, rounding and order, not a verified FPU.
  Unknown computations, non-finite literals and exhausted fuel fail closed.
- [Four new Math laws](std/Std/Math.hol) include safe multiplication by
  *any* finite gain after unit clamping. [Tests](Tests/MathProofs.lean)
  check both precisions, malformed heads, subnormals, signed zero,
  overflow, missing side conditions, [strict clients](README.md#scaling-a-clamped-value)
  and rejection when both applicable library summaries are removed.
  `colorPackRgba8` now passes the strict check without implementation changes.

### PCM and RGBA encoding (round 13)

Both WAV operations pass strict verification (330/360). The open `Wave`
record need not have been decoded. Encoding rejects invalid rates, channel
counts other than 1 or 2, incomplete frames and more than 1,073,741,800
samples. A zero-length buffer is valid. The encoder still scales by 32767,
so -1 encodes as -32767; decoding also accepts -32768 and clamps it to -1.

- [15 encoder laws](std/Std/Audio.hol): saturating conversion relative to
  `round`/`toInt`, little-endian writes, the RIFF layout, header preservation,
  both bytes of **every** sample by induction, rejection and successful
  output length. The [integer interpretation](Xylem/Proofs/Core/Audio.lean)
  checks signed word round trips, frame alignment, offsets and sizes. The
  [strict importer](Tests/AudioProofs.lean) needs no local proof to read byte
  43. Reading byte 44 or omitting the public length theorem fails.
- [Six color laws](std/Std/Math.hol): channel conversion, range and packing.
  [Lean](Xylem/Proofs/Core/Math.lean) checks that extracting each byte of
  `0xAABBGGRR` recovers the bounded channel. [Tests](Tests/MathProofs.lean)
  include four distinct channels, halfway cases and out-of-range inputs.
- `grind` carries equal arguments through `/` and `%` by congruence and
  specializes checked `Ok` payload lengths. Hammer tries a helper's push
  equation during induction before expanding the sample computation. The
  proofs do not depend on replaying the test vectors. Conversely the
  vectors exercise the actual primitives; no real-valued quantization
  error bound or whole-file decoder/encoder inverse is claimed.

### Rotations and numerical counterexamples (round 14)

`mat4RotateX`, `mat4RotateY` and `mat4RotateZ` now pass strict verification
for every finite angle. This makes 21/43 public Math functions and 333/360
across `std`. No matrix code changed.

- For each precision the [primitive model](Xylem/Proofs/Core/HolKernel.lean)
  assumes that `sin` and `cos` take a finite input to a finite value in
  `[-1,1]`. This is a contract on the interpreter and target math library,
  not an accuracy proof or a rule for `tan`. The interval proof then covers
  multiplying either result by **any** finite gain.
- [14 HOL laws](std/Std/Math.hol) check the gain rule, all four columns,
  the fixed axis and homogeneous coordinate, and corresponding coefficients
  across axes. They do **not** assume exact orthogonality. Theorem matching
  now follows the subject of a projection while checking the selected field
  modulo binder renaming. For example a strict client can multiply
  `(Math.mat4RotateZ a).c0.y` by an arbitrary finite `g` via `rotateZ_gain`.
  [Tests](Tests/MathProofs.lean) remove that theorem and separately double
  the product. Both variants must fail.
- At round 14, `.lake/build/bin/xylem_test numericaltraps` included a finite-input
  counterexample per remaining Math export, checked in Core Eval and both
  optimized and sanitized native builds. For example, the original
  `Math.lerpF32 (-3.0e38f32) 3.0e38f32 0.5f32` overflowed in the subtraction
  **before** taking the midpoint. That case now succeeds ([round 17](#interpolation-across-extreme-endpoints-round-17)).

### Numerical contracts and mixer boundaries (round 15)

A conditional theorem about a function's result is **not** permission to
call a possibly trapping implementation. The [Math suite](Tests/MathProofs.lean)
compared two candidate `traps_unless` policies on the round 15 implementation
using the real `Std.Math` proof and a separate importer. See rounds 16–17 for
the published conditions and the new overflow branch.

| Strict call | Fixed input limits | Finiteness of each operation |
|---|---|---|
| `radToDeg x` with `Float32.abs x <= 1000.0f32` | Pass | Pass |
| `lerpF64` on unit-clamped inputs | Pass | Pass |
| `lerpF32 1.0f32 2.0f32 2.0f32` (returns 3) | Reject | Pass |
| `lerpF32 (-3.0e38f32) 3.0e38f32 0.5f32` | Reject | Reject |

The first policy uses deliberately sufficient, not maximal, input limits:
`abs rad <= 1e36`, `abs t <= 1`, and endpoints of magnitude at most `1e37`
(single) or `1e307` (double). The second requires `isFinite (rad * 57.29578f32)`
or, for `lerp`, all three facts `isFinite (b - a)`, `isFinite ((b - a) * t)`
and `isFinite (a + (b - a) * t)`. These are proof obligations, not expressions
executed to check for overflow. A provider with just the final-result condition
fails even for a safe client. Ordinary mode still needs no trap-only proof.

- `arith` now combines available magnitude bounds, including `abs x <= c`,
  and can discharge a wider bound from a narrower one. Finiteness is still
  required. [Five new laws](std/Std/Math.hol) check sufficient domains for the
  three functions and unit bounds for sine and cosine in both precisions.
- [Mixer fix](std/Std/Audio.xy): previously `offset + i` could overflow with
  a two-sample voice at `Int.maxValue`, even though neither sample belongs
  in the output. Start both indices inside the overlap instead. The [Lean
  placement proof](Xylem/Proofs/Core/Audio.lean) checks the correspondence
  with mathematical indices. The outstanding obligations at round 15 were
  multiplication and addition **before** clamping. [Round 20](#mixer-overlap-and-synthesis-bounds-round-20)
  supplies the checked overlap condition.
- [Five mixer laws](std/Std/Audio.hol) cover disjoint placement, length and
  every output sample on return. To discover the wrapper's proof, Hammer
  tries a proved `Array.get` or `Array.length` observation of the recursive
  helper before expanding the index arithmetic. [Tests](Tests/AudioProofs.lean)
  check extreme offsets, partial overlap, empty buffers and skipped gains.
- The same search works for nested, nonrecursive array builders. Three
  helper length laws let Hammer count a WAV header without expanding all
  44 bytes. `wavHeader_length` went from a multi-step proof near the
  three-second deadline to one `grind` with the three checked lengths.

**Rounds 11–15 checkpoint:** 327 → 333 of 360 strict-compatible exports
(92.5%): 331 unconditional, `Int.abs` and `Date.toUnixMs` conditional. All
81 new laws replay offline (52 Audio, 29 Math); 32 new mutations are rejected.
Each of the 27 remaining exports had a concrete trap at that checkpoint:

- **22 Math, 4 Audio:** `xylem_test numericaltraps` ran 30 finite-input
  examples in the interpreter and both native builds. Duration can overflow
  before a sample-count cap, and phase before a waveform is evaluated.
- **1 GcArena:** the existing [traversal tests](Tests/Arena.lean) cover both
  invalid roots and invalid edges returned by the callback. Checking only
  the roots would not suffice.

**Recommendation at round 15:** for new strict callers, prefer per-operation conditions
on `radToDeg` and both `lerp`s over arbitrary input cutoffs. Separately,
consider more stable algorithms where the mathematical answer fits but an
intermediate does not (interpolation across opposite extremes, normalization
of large vectors). Check rounding and compatibility before changing behavior.
For the mixer, any sample-domain guarantee need only cover the overlap.
Do not turn trap witnesses into unconditional guarantees by relaxing checks.

### Checked angle and rectangle contracts (round 16)

[`Std.Math`](std/Std/Math.hol) publishes a strict `radToDeg` condition on the
actual product. `rectContains` (half-open), `rectIntersects` (strict overlap)
and `rectInset` check the additions, multiplications and subtractions they
execute. For example `x = w = 3e38` has no representable right edge. A
point left of `x` still gives a safe miss: the first comparison fails and
no sum is required. The [kernel](Xylem/Core/HolKernel.lean) can now refute a
positive comparison as well as prove one via separated finite intervals;
[Lean proof](Xylem/Proofs/Core/HolKernel.lean). A [strict importer](Tests/MathProofs.lean)
checks both cases, including an overflowing hit-test path that must fail.
The symmetry law describes results, not identical evaluation paths or
identical trap domains when reversing the two rectangles.

### Interpolation across extreme endpoints (round 17)

`lerpF32` and `lerpF64` retain `a + (b - a) * t` when the rounded difference
fits. To test that **before subtracting** they compute the difference at
quarter scale and compare its magnitude with 2^126 or 2^1022. Power-of-two
scaling preserves the significands at the overflow boundary (an operand
small enough to underflow cannot affect that decision). Only the overflowing
case uses `a * (1 - t) + b * t`. This fixes the opposite-extremes midpoint
and leaves extrapolation available. It is not a guarantee of correctly
rounded real interpolation or a solution to overflow in every later operation.

- The strict contracts follow both branches, including intermediate checks.
  As before, a sufficient interval proof can be conservative: not every
  successful call, in particular a cancelling wide sum, is proved automatically.
- [Four laws](std/Std/Math.hol) check the two formulas against the scaled
  guard; [interpreter and native tests](Tests/MathProofs.lean) check both
  sides of the half-ULP tie above maxFinite, endpoint cancellation, the
  rounded quarter blend, the midpoint and real extrapolation traps. The
  switch's IEEE threshold is regression-tested, not a formal IEEE proof.

### Vectors and guarded division (round 18)

[`vec2Normalize` and `vec3Normalize`](std/Std/Math.xy) are now safe on all
finite inputs. Keep the original computation up to `1e18` per lane. For
larger vectors multiply by `2^-70` **before** squaring. This brings even
`maxFinite` below `3e17` and leaves at least one component above the existing
`1e-6` cutoff. Multiply the reciprocal by the scale and apply it to the
original vector: tiny lanes need not disappear in an intermediate scaled
buffer. The small-vector result remains zero. Raw `VecN.length` itself
can still trap; these guarantees belong to the normalization functions.

- [Lean](Xylem/Proofs/Core/HolKernel.lean) derives nonnegativity of each
  rounded square and partial sum from the existing rounding-error bound
  before applying the finite square-root rule. A positive literal lower
  bound on a **finite** divisor justifies both nonzero and magnitude checks,
  including after short-circuiting past `len <= epsilon`. No new primitive
  assumptions. A product of distinct values is not a square.
- [Eight HOL laws](std/Std/Math.hol) cover the cutoff, both formulas and
  component finiteness. [Tests](Tests/MathProofs.lean) compare ordinary
  results bit-for-bit, including a very small lane and signed zero, and
  exercise extreme magnitudes and subnormals. This isn't a formal proof
  of equality to the old algorithm for every previously successful input,
  nor of an exactly unit result. On the `3e38` axis the result is one
  single-precision step below `1.0`, rather than a trap.

### Quaternion and vector proof reuse (round 19)

`quatNormalize` uses the same adjustment for four lanes, returning identity
for negligible input. `quatFromAxisAngle` now benefits from the checked
`vec3Normalize_finite` law. Both are safe unconditionally. [Nine new laws](std/Std/Math.hol)
cover identity, scaling, the component equations, finiteness and the cosine
bound. These don't imply exact orthogonality or validate a nonzero axis.

[Hammer](Xylem/Pure/HammerPlan.lean) can choose a postcondition by the
producer of the fields rather than the first projected field. The same
checked conjunction justifies a strict client reading only `.z`. Constructed
record arguments are reduced before proving guards. Removing the component
law or multiplying by an unbounded factor loses the automatic proof.

The old `mat4FromQuat` counterexample now returns a matrix. Its arithmetic
is still **unproved**: knowing every output component is finite does not
by itself bound products. The remaining coverage gaps are therefore no
longer in one-to-one correspondence with confirmed traps. `mat4LookAt`
still overflows for opposite extreme positions, before normalization;
`quatMul` and `quatRotateVec3` retain real witnesses on non-unit inputs.

### Mixer overlap and synthesis bounds (round 20)

[`mixInto`](std/Std/Audio.hol) is conditionally available to strict callers.
For each **source** index `k` with a destination at `offset + k`, prove
`voice[k] * gain` finite and the sum with that destination finite. No condition
on samples outside the overlap; no runtime scan. The private invariant is over
the **unread suffix**: setting the current destination cannot change any later
one. The indexing in the formula uses mathematical integers, not a potentially
trapping executable `offset + k`.

- [Strict importer and negative controls](Tests/AudioProofs.lean): repeated
  samples of arbitrary nonnegative length at any offset, disjoint arbitrary
  arrays, and small literal buffers. Shifting an unsafe product into the overlap,
  overflowing only the second product, or overflowing only the sum fails. The
  corresponding ordinary builds remain legal and retain their runtime checks.
- [Step proofs](Xylem/Core/HolSteps.lean) specialize quantified conjuncts,
  check equal indices by arithmetic and congruence, and can split reads of small
  literal buffers (up to eight elements, subject to the existing case budget).
- A `traps_unless` for a recursive worker normally restricts unfolding to its
  proven domain. For a simple self loop [the exporter](Xylem/Core/HolExport.lean)
  can independently recheck **all** decreases with the kernel using just path
  hypotheses, no contract or entry bounds. Only then may a behavioral proof
  unfold the equation outside the trap condition. This preserves the original
  mixer laws. All ordinary safety, call and termination obligations remain.
  A loop counting down to `== 0` rather than `<= 0` fails this independent check;
  `requires` never takes this path. [Regressions](Tests/Main.lean).

The three synthesizers now share one count calculation. Twelve additional
[HOL laws](std/Std/Audio.hol) check invalid-input behavior, the successful and
failed count conversions, each worker's exact growth and a maximum of 4,410,000
samples on return. All count/index checks in the synthesizers close. The cap is
**after** multiplying rate by duration; the phase can also overflow. Only
finiteness, not useful numerical bounds, follows for `Float32.fromInt` in the
current model. No new conversion axiom or unwieldy public condition was added.

**Checkpoint:** 344/360 public standard-library core functions are strict-compatible
(335 unconditional, nine conditional), up from 333/360. The 37 new Math and Audio
laws replay offline. Of the 16 remaining functions, 12 are in Math, three in Audio
and one in GcArena. This is a safety count, not full behavioral coverage.

### Incremental event streams (rounds 21–22)

The [SSE parser](libs/net/src/Net/Sse.xy) used to search an unfinished line
again on every read, then copy the remaining chunk on every newline. Nine
of 27 strict checks were open. It now folds over only the new bytes, decoding
a line on LF and stripping a single trailing CR. `finish` still explicitly
flushes a final unterminated event. All **15/15** strict obligations close,
including those for an optional response limit. No public precondition.

- [Array.fold](std/Std/Array.hol): seven new laws, including splitting a
  left fold at **any** input boundary, without requiring commutativity.
  Hammer tries the worker's suffix law and the wrapper's first step together
  during induction, instead of expanding both implementations.
- [Net.Sse](libs/net/src/Net/Sse.hol): 21 laws. In particular,
  `feedInto acc (Array.append xs ys) = feedInto (feedInto acc xs) ys`.
  The accumulator is **both** the parser state and ordered output array.
  This covers splits inside UTF-8, CRLF and incomplete events. It does not
  by itself say that the byte transition implements every part of WHATWG SSE.
- [Tests](Tests/Streaming.lean) compare every two-way split of a mixed fixture,
  single bytes, immediate delivery via `feedBytes`, exact expected events,
  EOF, limits and deliberately broken implementations. In a local smoke test
  (16,000 `data: x` events in one chunk, ten native runs including process
  startup), median wall time was 83.5 ms before and 7.7 ms after. Not a CI
  threshold or a network benchmark.

For a **finite** model response start with `Sse.limited maxBytes` and thread
only the returned state through `feedLimited`; dispatch does not replenish
it. Every byte counts, including comments. Stop on `Err ResponseTooLarge`:
that entire chunk was rejected, not a partial success. Call `finishLimited`
only on successful EOF. This caps admitted input, not process memory or the
size of a chunk already read. Existing unbounded APIs are for streams with
limits enforced separately. No automatic reconnect, retry handling, bare-CR
framing or full browser EventSource semantics are claimed.

### Offline sessions, cancellation and recovery (rounds 23–25)

The [session engine](examples/session_engine) is the first end-to-end application
of the architecture above. A simulated provider, one tool result and a cancelled
turn produce a v1 journal. The shell interprets **new** commands only. Loading a
journal reconstructs a model, never a command queue. A journal ending at a tool
request stays in `Waiting`. No external calls, subprocesses or real user data.

- **23 · Transitions.** One `Core.Session` model per session. Strictly increasing
  submissions when idle, contiguous deltas, no duplicate completion, no cross-talk
  between generations or sessions. Route information comes from the worker, not
  from SSE data. The sample transport does not implement Freehand's wire format.
- **24 · Ordering.** Tool results must match the outstanding sequence number.
  Cancellation of a stream or outstanding tool emits one `Stop` description.
  All input except the matching acknowledgement is ignored while cancelling.
  These are safety properties, not guarantees that a worker eventually replies.
- **25 · Recovery.** Reuse `Std.Array.fold_append` to prove arbitrary splits of
  replay, including accepted history. When the input length is known, Hammer
  tries a corresponding imported equation and just the wrapper's callback before
  expanding a state transition supplied as a premise. JSON loading requires that
  replay accept the exact recorded rows. Integrity, crash recovery and concurrent
  persistence still need a storage design.

[22 behavioral laws](examples/session_engine/src/Core/Session.hol) and 17 strict
checks (two in the model and tests, 15 in SSE). [Regressions](Tests/SessionEngine.lean)
include interleaved sessions, malformed journals, stale completions, replay of a
pending live command, and changes that pass trap checks but break behavior. This
is not proof of the format layer or of live network or tool orchestration.

### Checkpoint: keeping offline search bounded

The hosted runner hit the three-second discovery limit on four previously
passing proofs. Replaying their stored proofs was inexpensive. Try constructor
equations, array observations of the base case, and checked builder layouts
before expanding both sides of an equality. Split single-record arguments when
a length proof needs a field-by-field layout. For read-after-write, reduce an
inner record once before the observer projects it several times. Each step
still checks the guards and the entire proposed proof in the original context.

In one local comparison the four searches went from 1,425 to 95 ms
(`civilFromDays_exact`), 1,475 to 16 ms (`filterLoop_prepend`), 1,016 to
111 ms (`readU64LE_push`) and 1,040 to 177 ms (`writeDigest_length`).
These are individual timings, not thresholds. No timeout or CI changes.

### A replayable game, not a shared renderer (rounds 26–28)

[Snake](examples/snake) now keeps the entire simulation in `core`. The same
`update : &Msg -> SnakeState -> (SnakeState, Command)` that drives the live
window also runs in the interpreter, headless checks and deterministic replay.

- **26 · Simulation.** [Rules](examples/snake/src/Core/Rules.hol) supplies
  dimensions to [Game](examples/snake/src/Core/Game.hol). Only the retained
  prefix of the old body participates in collision checks and movement. A
  normal move may enter the vacating tail. A move that grows cannot. A
  model restored at `Int.maxValue` now saturates the attempted-move count
  rather than trapping. The core passes 35/35 strict checks, formerly eight
  in Rules alone, with 34 new behavioral laws across the two modules.
- **27 · Actions.** [Input](examples/snake/src/Format/Input.xy) translates
  platform keys, [Render](examples/snake/src/Format/Render.xy) builds vertices
  and reports widget responses. Only the [shell](examples/snake/src/Main.xy)
  knows the clock, audio device or GPU. The shell dispatches `Tick` at the
  gameplay interval; a `Restart` message contains its seed. Paused and finished
  ticks preserve the complete state and return `Silent`.
- **28 · Replay.** The empty, single-message and split replay laws use the
  same checked folds as the session engine. Headless execution compares the
  live transitions to replay, including the generator state. A replay never
  dispatches a sound. Timing and device behavior aren't part of this proof.

An extra check on food placement made the scan easier to specify: keep the
cursor increasing and wrap only the coordinates. An occupied result implies
that **every** cursor in the inspected interval maps to an occupied square.
A witness `j` in the interval refutes that universal. The 320-step window
covers the whole board (the final fallback repeats the starting tile).
`grind` checks the witness against the guard; [a shortened search](Tests/GameProofs.lean)
with the same promise must fail. Hammer can reuse checked dimensions from
both a wrapper and its coordinate helper. This is not a proof of global
playability, reachability by legal moves or the distribution of food.

### A read-only journal view (round 29)

[Build the example and open the HTML file](examples/session_engine#read-the-journal-in-a-browser).
`view FILE` and `replay FILE` share a loader. The view shows the **restored model**,
not unchecked rows, a provider response or commands. A pending tool stays
pending. A malformed or inconsistent journal produces no document. Neither
path runs a worker. All recorded text is present; escaping isn't redaction.

- [`Format.Html`](examples/session_engine/src/Format/Html.xy) exposes an opaque
  fragment type, closed tag and attribute names, and escaping for text, title
  and quoted attribute values. One fixed stylesheet. No script or link API.
- [`Format.View`](examples/session_engine/src/Format/View.xy) borrows the model
  and labels accepted messages in order, including generation, frame and
  cancellation events. It emits a static, responsive page, not the Freehand UI.
- [Native regressions](Tests/SessionEngine.lean) check repeatable output, event
  order, empty history, incomplete recovery, Unicode, markup as literal text,
  exact 64-bit IDs and invalid input. An importer trying to construct raw
  markup must fail to type-check. These are tests of `format` and `shell`,
  not a proof of browser behavior. This example holds the entire journal
  and page in memory. Streaming export and resource limits remain separate problems.

### What the applications share (round 30)

**Share the update convention and the fold laws. Keep scheduling, commands and
views local.** [Session](examples/session_engine/src/Core/Session.xy) and
[Game](examples/snake/src/Core/Game.xy) each need just a `restore` function that
keeps the first half of an update, and a fold. `Std.Array.fold_append` proves that
batch boundaries don't affect the final state in either application, or the
parser state and accumulated events in [SSE](libs/net/src/Net/Sse.hol). Order
still matters. This law does not prove reliable delivery or persistence.

| Decision | Agent session | Game |
|---|---|---|
| What counts as input? | Route, generation, frame, payload, cancellation or result | Turn, tick, pause or restart seed |
| What is recorded? | Accepted inputs, not rejected messages or commands | The input sequence for replay; [live capture added in round 43](#game-inputs-and-frame-timing-rounds-4344) |
| How is time represented? | Explicit arrival order and worker acknowledgements | Explicit ticks, independent of drawing |
| What can replay return? | A model, possibly still waiting, never a tool action | A model including the generator, never a sound |
| What owns effects? | Live simulator; no real provider or tools | Live shell with platform handles |

The two programs don't yet justify a generic event loop, a subscription manager,
a common command type, a public HTML library or new compiler primitives. Factor a
library when a second client needs the **same behavior**, not just the same names.

Additional local comparisons at this checkpoint (not proof or CI requirements):

- Against the pre-migration simulation, 1,024 seeds × 256 messages agreed after
  each transition on all state fields and the corresponding sound decision. Each
  final model also matched replay. This does not include the intentionally fixed
  `Int.maxValue` counter case, which has its own regression.
- A separate HTML parser checked 4,772 events across 128 generated journals,
  covering all four phases, text including markup and Unicode, frame IDs and
  generation order. All 256 histories extended by a duplicate submission or a
  missing frame were rejected. Desktop and phone-width Firefox renders were
  inspected locally. The permanent [session](Tests/SessionEngine.lean) and
  [game](Tests/GameProofs.lean) suites keep small, deterministic regressions.

### Durable cursors and transactional acceptance (rounds 31–35)

- **31 · Cursor.** The length of the accepted prefix is a v1 position within
  one session, independent of provider frames. [Nine session laws](examples/session_engine/src/Core/Session.hol)
  include exact suffix, invalid positions, fresh admission, stale conflicts
  and retries. [Twelve array laws](std/Std/Array.hol) establish prefix and
  suffix order, sizes, and rejoining at an in-range split. `grind` now uses
  guarded agreement of surviving reads after a pop, with the corresponding
  [Lean interpreter proof](Xylem/Proofs/Core/HolKernel.lean). Hammer tries
  length/read laws of composite arrays together and matches imported
  equations exposed by constructor premises before expanding helpers.
- **32–33 · Storage and admission.** [The example](examples/session_engine#durable-sessions)
  uses bound SQLite parameters. Under the writer lock, restore the whole
  accepted log and run the pure batch decision. Publish head and rows
  atomically, **then** return a receipt. Reads use a single snapshot. No
  command interpreter is reachable from append or recovery.
- **34–35 · Failure and isolation.** [Independent client processes](Tests/SessionStore.py)
  check a killed writer, a lost reply, failed inserts, deferred commit
  failure, concurrent retries and conflicts, generation and session bounds,
  truncation, limits and corruption. The store assumes a trusted dedicated
  file and small synthetic logs. These tests do not prove SQLite, power-loss
  durability or exactly-once external work. A pending action is still unknown.

### Read-only loopback (rounds 36–40)

The [interaction review and transport boundaries](examples/session_engine/TRANSPORT.md)
led to an **opt-in**, single-session [viewer](examples/session_engine#temporary-loopback-viewer).
A short-lived URL on IPv4 loopback gives a committed HTML or v1 JSON snapshot
and bounded SSE pages. Only an accepted event advances the per-session cursor.
The first page covers commits between snapshot and subscription; reconnects
can advance from a complete `Last-Event-ID` but not rewind or skip into the
future. There is no new authority to submit, cancel or execute anything.

Twelve [checked delivery laws](examples/session_engine/src/Core/Delivery.hol)
cover origin, site, host and page selection. Offline proof rediscovery is
separate from the native [loopback tests](Tests/SessionPreview.py), which
exercise real sockets, SQLite, split requests, reconnects, slow readers and
process lifetimes. This is a synthetic, local demo, **not** secure hosting,
compatibility with Freehand sessions or a general-purpose HTTP library.

### Incremental presentation (rounds 41–42)

The [viewer](examples/session_engine#watch-an-append) can now follow commits
without refreshing the page. Xylem uses one typed view for the initial
HTML and for appended rows. The same `acceptedPhase` rule drives the model
and the badge; one new behavioral law checks the accepted entry. Searching
one extra nonrecursive helper in a constructor equation keeps these proofs
quick to rediscover. The [adapter and package decision](examples/session_engine/TRANSPORT.md#incremental-view-and-package-decision-rounds-4142)
keep the script fixed, the offline export script-free and the HTML code
example-local. Test the abstraction against another page before publishing it.

### Game inputs and frame timing (rounds 43–44)

- **43 · Capture.** [Snake](examples/snake#record-and-replay) can record
  keyboard and button actions as typed messages along with every clock
  tick and resolved restart seed. The [tape](examples/snake/src/Format/Recording.xy)
  stores inputs and a comparison target, never instructions to a device.
  [Native tests](Tests/GameRecording.py) exercise the live handlers with
  synthetic events, replay, malformed data and the 65,536-input and 3 MiB
  limits. Saving is opt-in, all at once, on normal exit.
- **44 · Cadence.** [The player](examples/snake/src/Core/Play.xy) carries
  nanoseconds, spends the period in force before each tick, and queues
  effects in order. [The frame split proof](examples/snake/src/Core/Play.hol)
  compares two consecutive advances with one combined advance, including
  score changes, carry, commands and tape. It requires a valid carry, no
  intervening input or queue flush and a combined delta within the 250 ms
  cap. [Tests](Tests/GameProofs.lean) include a split just beyond the cap
  where the equality is false. This is not a timing guarantee about the OS.

An additional [fold law](std/Std/Array.hol) connects the two operations:
`fold (Array.push xs m) s f = f (fold xs s f) m`. Consequently one live
step extends a matching recording while there is space, and only the live
command queue gets the command. `grind` can now specialize a lemma using
outputs in an observed constructor result, with each premise still checked.
For splitting an interval, the base branch may leave the other worker call
alone while the recursive branch steps both. Hammer can select the worker's
range bounds and wrapper equations without a game-specific rule.

### What should survive a restart? (round 45)

The common abstraction is still **ordered inputs plus checked folds**. A
session records only accepted events and acknowledges a committed prefix.
The browser can discard its entire projection and build it again. A game
records even ignored turns and paused ticks, because the tape describes
**what was delivered**; a tape is not an event receipt. The shared proof
pattern does not imply shared storage, a generic scheduler, a common view
runtime or permission to rerun a command.

Additional local checks, independent of normal CI:

- In a fresh Firefox profile, followed the nine demo events one at a time,
  then 147 further events in one commit across three stream pages. Earlier
  nodes stayed in place. The resulting view matched a new load, including
  an exact maximum integer label and literal markup. After shutdown the
  last view remained visible and retries stopped.
- Temporarily made the synthetic event table unavailable at cursor 3. Firefox
  retained the three rows, reconnected and applied the next 1,021 in order
  across 16 pages. The full 1,024-event view matched a fresh load. With
  JavaScript disabled in a separate profile, loading the snapshot after a
  restart produced the same content as the offline export.
- Compared 512 seeded runs × 256 intervals, each advanced as one frame,
  an uneven pair, 16,666,667 ns samples and 1 ms samples (with fractional
  last samples). All four produced the same full frames, and all final
  games survived recording and replay. A live tape filled to capacity
  replayed successfully; one extra input prevented export.

**Question for rounds 56–60:** a crash after a tool request was committed can occur
before execution, during execution or after the effect but before the
result commit. The same prefix can describe all three. Start with a fake
worker and explicit attempt IDs. Require a known outcome, a safe query or
an explicit decision for an ambiguous attempt. A retryable database write
is not a retry policy for an external action.

### Structural benchmark

Run `.lake/build/bin/xylem_test hammerplan` after the build above. The
[suite](Tests/HammerPlan.lean) removes one whole hand-written proof at a time in a temporary
strict project. It runs the real CLI with `--solvers none`, pastes the printed answer back
and calls `verify`. No branches or induction choices are supplied to search.

| Theorem | Native plan | Negative check |
|---|---|---|
| [`priorityBonus_bounds`](examples/job_broker/src/Core/Protocol.hol) | Split `Priority` into all three constructors. | Change the high bonus from 4 to 5. |
| [`flipSign_inv`](examples/expr_vm/src/Core/Ast.hol) | Induct on `Expr`, including both subtrees of `Add` and `Mul`. | Construct `Add` in the `Mul` branch. |

Both must pass. For each mutation the generated proof must fail on that theorem, and a new
search must not suggest a partial answer. The suite also exercises polymorphic trees, nested
splits, name collisions, strict obligations, proof budgets and an imported conditional theorem
about an opaque implementation. This measures discovery, not general behavioral correctness.

### Which proof should win?

Isabelle2026 schedules a selection of provers in parallel, tries to replay suggestions and
minimizes the facts used (§§5.5 and 7 of the Sledgehammer manual). It can show several proofs;
it does not guarantee the shortest script. LeanHammer normally stops at the first proof and
can return multiple suggestions. For Xylem:

- **Interactive search (implemented):** return the first successfully replayed proof. A solver reporting
  `unsat` is not a reason to stop other searches.
- **Optional deeper search (planned):** use the remaining budget to compare distinct proofs. Remove
  unused facts and redundant steps, then prefer reliable, inexpensive replay, fewer dependencies
  and simpler scripts. Use text length only as a tie-breaker. Show alternatives on request.
- **For both:** reparse and recheck the generated proof in its original context without external
  tools. For a batch of replacements, replay the whole file before reporting success. Never
  silently change a theorem, add a precondition or weaken the verification policy.

Minimizing the *facts a proof needs* is different from minimizing the *characters it takes to
write*. A short `by grind` that is slow to replay on every build can be worse than a slightly
longer proof that names the one lemma it needs.

### External solvers

Separate the tools Xylem **supports** from the tools it **runs by default**. More solvers
compete for CPU and memory, and each adapter needs tests for its input format and results.
Keep discovery local. Do not require a solver suite for ordinary builds or send proof goals
to remote services.

| Tools | Current status | Next decision |
|---|---|---|
| Z3, cvc5 | Default when available; SMT-LIB cores and scalar witnesses. CI installs Z3. | Keep as the reference pair alongside native-only search. |
| Zipperposition, Vampire | Opt-in typed TPTP adapters | Benchmark quantified and equational goals. |
| E, SPASS | Opt-in untyped FOF adapters with uninterpreted arithmetic | Measure equality reasoning separately from arithmetic. |
| [Alt-Ergo](https://github.com/OCamlPro/alt-ergo) | Opt-in SMT-LIB adapter; [2.7](https://github.com/OCamlPro/alt-ergo/releases/tag/v2.7.0) supports `get-unsat-core`. | Test quantified contracts, array bounds and loop invariants. |
| veriT | Opt-in SMT-LIB adapter for its supported logic fragment | Measure complementary SMT results before considering proof-trace reconstruction. |
| [CVC4](https://github.com/CVC4/CVC4-archived) | Archived upstream | Target its maintained successor cvc5; do not assume identical search behavior. |
| Other specialist provers | Deferred | Add only for demonstrated gaps, not to match another project's solver list. |

All eight have passed a live premise-extraction and offline replay smoke test. This is not
evidence that every tool handles every goal or belongs in the default portfolio.

**Measure the benefit.** Compare native-only, individual solvers and combinations under the
same time and CPU limits. Count new goals with independently replayed proofs, time to first
proof, replay cost, and failures to reconstruct. Record fully automatic, assisted and unsolved
goals separately. A new default solver should add useful proofs or materially reduce latency.
These are automation benchmarks, not a percentage of intended behavior proved correct.

## Parallel work

Continue the [compiler proof work](SPEC.md#8-staged-lean-4-compiler-milestones), particularly
soundness of HOL export and verified interfaces, ownership, type inference and lowering.
Editor diagnostics, hover and navigation between code and proofs remain tooling priorities.
