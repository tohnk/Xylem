# Xylem

A lean, agent-first, formally verifiable pure functional systems language.

Xylem is a fresh rewrite succeeding Ruskell: Hindley–Milner types without type classes, affine
ownership with first-class read-only lifetimes (`&'a T`), linear capability/resource types (no
algebraic effects, no Perceus GC/RC), compiler-enforced 4-layer architecture (`core` / `format` /
`shell` / `ffi`), direct LLVM IR codegen, and separate Isar-style HOL specifications and proofs.

See [THESIS.md](THESIS.md) for the design philosophy, [SPEC.md](SPEC.md) for the language and
compiler specification, and [ROADMAP.md](ROADMAP.md) for application architecture,
proof automation and the standard library.

## Two applications, one update pattern

Both the [session engine](examples/session_engine) and [Snake](examples/snake)
use the [Elm-inspired application pattern](ROADMAP.md#elm-inspired-application-architecture).
`core` borrows one message and consumes the old model. It returns a model and a
command **value**. The live `shell` may execute that command. Replay discards it.
There is no special compiler syntax or shared renderer.

- **Session:** stream a simulated reply, handle a tool result, cancel a second
  turn, and render the saved journal to a self-contained, read-only HTML file.
  [Save or resume by event cursor](examples/session_engine#durable-sessions) with SQLite.
  [Follow one synthetic session](examples/session_engine#temporary-loopback-viewer)
  or [switch between conversations in the read-only browser desk](examples/session_engine#session-desk).
  [Schedule a synthetic clock and recover its result](examples/session_engine#synthetic-clock-worker)
  from the CLI. Restoring a pending request never runs it. [Transition laws](examples/session_engine/src/Core/Session.hol).
- **Game:** run a seeded simulation through typed turns, ticks and restarts.
  [Record an interactive run and replay it headlessly](examples/snake#record-and-replay),
  including the generator and body, without playing sounds. [Inspect a tick or
  input and render a still](examples/snake#inspect-a-recording). See the
  [simulation laws](examples/snake/src/Core/Game.hol), [frame timing](examples/snake/src/Core/Play.hol)
  and [agreement with sequential replay](examples/snake/src/Core/History.hol).

After `lake build xylem`, try the first example without a server or credentials:

```sh
mkdir -p out
.lake/build/bin/xylem build examples/session_engine/src/Main.xy -o out/session
out/session > out/session.json
out/session view out/session.json > out/session.html
```

Open `out/session.html` in a browser. Both examples use the same checked
[`Array.fold` law](std/Std/Array.hol): replaying an input log in two batches
produces the same final model as replaying it in one, in the same order.

## Branching and migration

Use `case` with a subject for patterns and without a subject for Boolean decisions. Every arm
starts with `|`. A matched pattern can have its own guards:

```elm
classify : Maybe Int -> Int
classify value =
  case value
    | Just n
      | n < 0 -> -1
      | n > 0 -> 1
      | otherwise -> 0
    | Nothing -> 0
```

Build the compiler, then migrate older `.xy` files **before** checking or building a project:

```sh
lake build
.lake/build/bin/xylem fmt --check std libs examples  # preview; nonzero if changes are needed
.lake/build/bin/xylem fmt std libs examples          # rewrite in place
.lake/build/bin/xylem fmt --check std libs examples  # should now be clean
```

`fmt` also accepts individual files. Inside a project, `xylem fmt` with no paths targets `src`.
The compiler no longer accepts `case x of`. Simple matches on `True` and `False` are still legal;
the formatter prefers guards when it can check that the subject is a `Bool` value.

In `.hol` terms, replace `if p then a else b` with `(case | p -> a | otherwise -> b)`.
Proof steps such as `cases` and `induction` still use `case … =>`. `fmt` only edits `.xy` files.

## Local iteration

Use `loop` to name the initial state and `recur` to update just the bindings that change:

```elm
countDown : Int -> Int
countDown n =
  loop i = n
       count = 0
       decreases i
  in case
    | i <= 0 -> count
    | otherwise -> recur { i = i - 1, count = count + 1 }
```

An ordinary result ends the loop. Each `recur` must be in tail position and uses constant
native stack space. For a named loop with a checked `.hol` invariant, see
[the language spec](SPEC.md#24-local-iteration) and the log analyzer's
[scan](examples/log_analyzer/src/Core/Model.xy) and [proof](examples/log_analyzer/src/Core/Model.hol).

## Verification as you go

**Proofs are optional to write, but not optional to check.** Start with just `.xy` files.
Types, ownership, termination and layer boundaries apply from day one. Add a sibling `.hol`
file when a particular behavior matters. For example, start with `Calc.xy`:

```elm
core module Calc exposing (value, divide)

value : Int
value = 42

divide : Int -> Int -> Int
divide x y = x / y
```

Add `Calc.hol` next to it:

```text
proof Calc
theorem answer : value = 42 by simp [value]
```

`xylem check Calc.xy` now rejects changing `value` to `41`. It does **not** ask for a
proof that `divide` is safe. `check`, `build`, `run`, `eval`, `emit-ll` and `test` check
sibling proofs for every module they load, including imports. A declared `requires`
contract also binds callers without proof files. `xylem verify` reports the results without
generating code. Removing a theorem removes that guarantee; the compiler cannot infer your
intent or check an unrelated file outside the loaded modules.

You can also sketch a recursive function before proving its `decreases` clause.
Its **equation** is available to proofs only after the checker establishes descent.
Until then you can mention it by name and prove unrelated properties, but neither
you nor an importer can unfold it or its local callers. If a bound comes from an
imported theorem, a `discharge_all by simp [...]` line can supply it. See the
[game clock](examples/snake/src/Core/Play.hol) and [termination rules](ROADMAP.md#what-crosses-a-proof-boundary-rounds-7680).

Use `xylem verify --coverage` to preview strict checks. When ready, add to `xylem.toml`:

```toml
[verify]
no_traps_in_core = true
```

Now `divide` must guard or prove its inputs safe, even though no theorem mentions it.
Strict mode adds trap-freedom checks for all project `core` functions, including private
helpers. It does not require a hand-written theorem per function or prove the whole program
meets its intended specification.

## Rechecking while editing

```sh
xylem check --session                    # check now; press Enter after saving
xylem check --timings src/Main.xy        # one cold check with phase and module costs
xylem check --session --timings          # see which verifications run again
```

The session reads the project again on each line of standard input. It prints one
`ok: …` or `failed` line per request; diagnostics and optional timings go to stderr.
End input (Ctrl-D on an empty line) to exit with the last result. This is **not**
a file watcher. It never runs the program. Use a normal one-shot check in CI.

There is no disk cache. Changing executable source reruns type, ownership and
totality checks. A successful module verification can be reused only for the same
typed tree, proof, policy and ordered upstream inputs. Editing a public function always
rechecks its own module. A caller that only uses its type and contract need
not recheck a proof just because that function's body changed. A proof that
mentions the function, even as the base of a field projection, keeps the
whole definition including parameter names. The same distinction applies to
opaque signatures. Checks keep named facts, potential automatic safety rules,
all contracts, container identities and trap verdicts. Every successful check
still runs whole-program lowering and drop checks.

For measurements, run `python3 scripts/bench_check.py` after building `xylem`.
The last three edits distinguish adding an unused theorem, renaming a public
parameter and actually changing executable behavior. Add `--timings` to
see which modules are rechecked. All edits take place in temporary copies.

## Finding a proof with `xylem hammer`

Not sure how to prove `answer`? In the example above, replace `by simp [value]` with
`by hammer` **temporarily**, then run:

```sh
xylem hammer Calc.xy                          # native first, then installed Z3 and cvc5
xylem hammer --list-solvers                   # local versions and paths, no project needed
xylem hammer --solvers none Calc.xy           # native only
xylem hammer --solvers z3,alt-ergo Calc.xy    # choose external tools by name
xylem hammer --solvers all --jobs 3 --timeout 5 Calc.xy
```

The hammer suggests `Try this: by simp [value]`. It checks the replacement in memory,
including the rest of `Calc.hol`, and **doesn't edit your files**. Copy the suggestion
back over `by hammer` and run `xylem verify Calc.xy`. No external solver is needed to
build or verify the resulting project. Without a file argument, `hammer` uses the project
entry point; `--proof Other.hol` uses the same single-module override as `verify`.

When several theorems end in `by hammer`, search works in file order. A completed,
replayed theorem can help prove the next one. A successful branch alone cannot. The
command withholds suggestions until the entire module replays.

Search defaults to three seconds per goal and at most three simultaneous solver processes.
All tools are optional. `--solvers all` includes every installed adapter, not a request to
wait for every answer or to find the shortest possible proof. See the [solver list](ROADMAP.md#external-solvers).

A **validated counterexample** means the kernel checked that the given values satisfy the
assumptions and falsify the HOL goal. A **candidate** is only a solver hint. A timeout,
an inconclusive search, or a solver result the kernel couldn't reconstruct settles nothing.
None of these outcomes counts as a proof.

### Discovering a structured proof

`by hammer` can stand for a whole proof, not just a single tactic. For example, keep the
statement in [the expression VM](examples/expr_vm/src/Core/Ast.hol) and temporarily
replace its `proof … qed` block:

```text
theorem flipSign_inv : forall (e : Expr). flipSign (flipSign e) = e
  by hammer
```

Run `xylem hammer --solvers none examples/expr_vm/src/Core/Ast.xy` from the repository
root. The native planner suggests this replacement for **both words** `by hammer`:

```text
proof
  induction e
    case Lit (n : Int) => by simp [flipSign]
    case Neg (child : Expr) => by simp [flipSign]
    case Add (left : Expr) (right : Expr) => by simp [flipSign]
    case Mul (left : Expr) (right : Expr) => by simp [flipSign]
qed
```

The `Add` and `Mul` branches use the induction hypotheses for **both** subexpressions.
The same rule handles a finite enumeration, as in the broker's
[`priorityBonus_bounds`](examples/job_broker/src/Core/Protocol.hol). Search is bounded:
if the planner misses a proof, try writing the first step yourself and putting `by hammer`
in the individual branches. Only ordinary, checked `.hol` proofs belong in a finished build.

### Proving a loop property

What does `map` do to the length of an array? At entry the accumulator is empty,
but after one step it isn't. Instead of trying to reuse a theorem about that first
call, [Std.Array](std/Std/Array.hol) proves this more general statement:

```text
theorem mapLoop_length :
  forall (n : Int). 0 <= n ->
  forall (xs : Array a) (f : a -> b) (i : Int) (acc : Array b).
    0 <= i /\ i + n <= Array.length xs ->
    Array.length (mapLoop xs f i n acc) = Array.length acc + n
proof
  induct_int n >= 0 with ih =>
    by grind [mapLoop]
qed

theorem map_length :
  forall (xs : Array a) (f : a -> b).
    Array.length (map xs f) = Array.length xs
  by grind [map, mapLoop_length]
```

Put the remaining count and its lower bound **before** the other binders. The
induction hypothesis then applies at `n - 1` with the **new** index and accumulator.
One push adds one element and leaves one fewer step, so the sum stays constant.
Hammer can discover both proofs from these statements. The author supplies the
invariant; the planner chooses the induction and the facts to use.

## Reusing a library theorem

The [integer proofs](std/Std/Int.hol) are checked when `Std.Int` is imported. A client can
use those theorems by their qualified names. For example, in `Client.xy`:

```elm
core module Client exposing (floorZero)

import Std.Int

floorZero : Int -> Int
floorZero x = Int.max x 0
```

In `Client.hol`, specialize `Std.Int.max_bounds` to `x` and `0`. Only the client's own
`floorZero` is unfolded; this proof doesn't depend on how `max` chooses its result.

```text
proof Client

theorem floorZero_nonnegative : forall (x : Int). 0 <= floorZero x
proof
  fix x : Int
  unfold floorZero
  have bounds : x <= Std.Int.max x 0 /\ 0 <= Std.Int.max x 0
    by exact Std.Int.max_bounds
  by arith
qed
```

Run `xylem check Client.xy` to check both files. Neither strict mode nor a solver is
required. See the [behavioral benchmark](ROADMAP.md#behavioral-benchmark) to replay
proof discovery or compare optional solvers.

### Combining `Maybe` and `Result` laws

The [Maybe](std/Std/Maybe.hol) and [Result](std/Std/Result.hol) proofs work at different
payload types. For example, converting a `Maybe` into a `Result` and back should preserve
the original value, no matter which error we supply. In a separate `Client.xy`:

```elm
core module Client exposing (roundTrip)

import Std.Maybe
import Std.Result

roundTrip : Maybe Int -> Int -> Maybe Int
roundTrip m err = Result.toMaybe (Maybe.okOr m err)
```

In `Client.hol`, split `m` into its two possible constructors. Each branch uses two
published equations. Neither library implementation needs to be unfolded.

```text
proof Client

theorem roundTrip_id : forall (m : Maybe Int) (err : Int). roundTrip m err = m
proof
  induction m
    case Nothing => by simp [roundTrip, Std.Maybe.okOr_nothing, Std.Result.toMaybe_err]
    case Just (x : Int) => by simp [roundTrip, Std.Maybe.okOr_just, Std.Result.toMaybe_ok]
qed
```

When writing a formula, use `(Nothing : Maybe Int)` or `(Ok x : Result Bool Int)` if a
constructor doesn't supply enough information to infer all the type arguments. In `Result`
the error type comes first. `()` is the unit value, as in `f ()` for a fallback callback.
See the [ADT benchmark](ROADMAP.md#maybe-and-result-benchmark) for the complete set of laws.

### Using array laws without unfolding a loop

`Std.Array.map` and `Std.Array.reverse` use private helpers. A client can still
reason about the output at every valid index. For example, in `Client.xy`:

```elm
core module Client exposing (backwards)
import Std.Array

backwards : &Array Int -> Array Int
backwards xs = Array.reverse (Array.map xs (\x -> copy x))
```

In `Client.hol`, the length law justifies the indexed read through both operations:

```text
proof Client

theorem backwards_get :
  forall (xs : Array Int) (i : Int).
    0 <= i /\ i < Array.length xs ->
    Array.get (backwards xs) i = Array.get xs (Array.length xs - 1 - i)
  by grind [backwards, Std.Array.reverse_get, Std.Array.map_get, Std.Array.map_length]
```

Replace the `by grind [...]` line with `by hammer` and run
`xylem hammer --solvers none Client.xy` to rediscover it. See the
[array benchmark](ROADMAP.md#array-benchmark) for the properties checked and their limits.

### What filtering and sorting guarantee

An implementation that reverses the matches can still return the right number
of elements, all satisfying the predicate. [Std.Array](std/Std/Array.hol) instead
specifies what happens when one element is added to the input:

```text
theorem filter_push :
  forall (xs : Array a) (p : a -> Bool) (x : a).
    filter (Array.push xs x) p =
      (case | p x -> Array.push (filter xs p) x | otherwise -> filter xs p)
  by grind [filter, filterLoop_step, filterLoop_prepend, singleton_append_empty]
```

Together with `filter_empty`, this fixes the whole result, including the order
and number of repeated values. Filtering `[2, 1, 2, 4]` for values greater than
one must produce `[2, 2, 4]`, not `[4, 2, 2]`.

Sorting has two independent guarantees:

- `sortBy_perm` and `sort_perm` preserve every element and its multiplicity,
  even with an inconsistent comparator. Returning the input would pass this test.
- `sortBy_sorted` and `sort_sorted` rule out an inversion at **any** pair of
  indices `i < j`, provided “not greater than” is total and transitive. The
  proof requires these laws explicitly, even for `Ord.compare`. It does not
  promise a stable order for ties.

### What a string match means

`String.indexOf` returns a **byte offset**, not a character number. In
`"é🙂🙂🙂é"`, the two occurrences of `"🙂🙂"` overlap. `indexOf` returns `Just 2`
and `lastIndexOf` returns `Just 6`. For `""` they return `Just 0` and `Just 16`.
The [search proofs](std/Std/String.hol) rule out every earlier or later match,
respectively. `Nothing` rules out **all** fitting offsets.

An importing module can use these results without seeing any of the private
loops. For instance, suppose `first` calls `String.find` and `last` calls
`String.lastIndexOf`. They can disagree about *where* a match is, but not
about *whether* one exists:

```text
theorem agree_on_absence :
  forall (h : String) (s : String).
    (first h s = (Nothing : Maybe Int)) = (last h s = (Nothing : Maybe Int))
  by grind [first, last, Std.String.find_indexOf, Std.String.indexOf_none, Std.String.lastIndexOf_none]
```

The [string benchmark](ROADMAP.md#string-benchmark) also checks the UTF-8
slice boundaries of search results and the exact signed decimal grammar of
`parseInt`. For example `"+00042"` is valid, `" 42"` is not, and
`"-9223372036854775808"` fits even though `"9223372036854775808"` does not.

### Splitting and putting a string back together

Splitting `"🙂é🙂🙂a🙂"` on `'🙂'` gives `["", "é", "", "a", ""]`. The leading,
adjacent and trailing delimiters all matter. Even splitting `""` produces one
piece, `[""]`. Joining the pieces with the same character restores the input.

Here are two ways to do it in a client. The first borrows views of the input;
the second makes an owned copy of each piece.

```elm
core module Client exposing (roundTrip, owned)
import Std.String

roundTrip : &String -> Char -> String
roundTrip s c = String.joinSlices &(String.split s c) &(String.fromChar c)

owned : &String -> Char -> String
owned s c = String.join &(String.splitOwned s c) &(String.fromChar c)
```

`Client.hol` can use the [public laws](std/Std/String.hol) without proving
anything about the loops:

```text
proof Client

theorem reassemble :
  forall (s : String) (c : Char). roundTrip s c = s
  by grind [roundTrip, Std.String.joinSlices_split]

theorem reassemble_owned :
  forall (s : String) (c : Char). owned s c = s
  by grind [owned, Std.String.join_splitOwned]
```

Only this direction is unconditional: joining `["a,b", "c"]` with `","` and
splitting again loses the original grouping. The [benchmark](ROADMAP.md#string-benchmark)
also checks the individual segments, not just their concatenation.

`stripPrefix` and `stripSuffix` remove one exact match or return `Nothing`.
`replace` consumes whole matches from left to right, never rescanning the
replacement. Thus replacing `"aa"` by `"x"` in `"aaaaa"` gives `"xxa"`.
An empty needle leaves the input unchanged.

### Reconstructing a file name

`Std.Path` works on strings with `/` separators. No filesystem lookup is
involved. `stem` and `extension` use the same cut in the last component, so
there is no need to special-case hidden files or names with several dots:

```elm
core module Client exposing (leaf)
import Std.Path

leaf : &String -> String
leaf p = String.append (Path.stem p) (Path.extension p)
```

```text
proof Client

theorem leaf_name :
  forall (p : String). leaf p = Std.Path.fileName p
  by grind [leaf, Std.Path.stem_extension]

theorem leaf_component :
  forall (p : String). Std.String.lastIndexOfSlice p "/" = (Nothing : Maybe Int) -> leaf p = p
  by grind [leaf_name, Std.Path.fileName_no_slash]
```

This preserves `.env`, `file.`, and `é.tar.gz` exactly. It does **not** mean
`join (parent p) (fileName p)` always recovers `p`: `a//b/` becomes `a/b`.
`normalize` also removes `.` and resolves `..` lexically. It leaves unmatched
`..` in relative paths but stops at the root of absolute paths. See the
[path benchmark](ROADMAP.md#path-benchmark) for what is checked in HOL and Lean.

### Reading back an appended word

You can put a 64-bit big-endian field after any byte prefix. The read starts
at the length of the **old** buffer, not necessarily at zero or a multiple of eight.

```elm
core module Client exposing (packet)
import Std.Bytes

packet : &Array Byte -> UInt64 -> Maybe UInt64
packet xs v =
  let buf = Bytes.pushU64BE (copy xs) v
  in Bytes.readU64BE (Array.asSlice &buf) (Array.length xs)
```

```text
proof Client

theorem packet_ok :
  forall (xs : Array Byte) (v : UInt64). packet xs v = Just v
  by grind [packet, Std.Bytes.readU64BE_push]
```

A reader and writer can **both** get the byte order wrong and still pass this
round trip. [Std.Bytes](std/Std/Bytes.hol) checks the layout separately: for
example `pushU16LE [] 0x1234` must give `[52u8, 18u8]`, not `[18u8, 52u8]`.
The 16-bit writers keep just the low 16 bits of their `Int` input. See the
[bytes benchmark](ROADMAP.md#bytes-benchmark) for floating-point bit patterns,
hexadecimal input and search on arbitrary bytes.

### Checking a command-line default

A program choosing an output destination can rely on the public `Std.Args`
interface without reasoning about tokenization or the underlying hash table:

```elm
core module Client exposing (output)
import Std.Args

output : &Args.ParsedArgs -> String
output args = Args.getOptionOr args &"--output" &"stdout"
```

```text
proof Client

theorem output_default :
  forall (a : ParsedArgs). Std.Args.getOption a "--output" = (Nothing : Maybe String) ->
    output a = "stdout"
  by grind [output, Std.Args.getOptionOr_miss]

theorem output_present :
  forall (a : ParsedArgs) (v : String). Std.Args.getOption a "--output" = Just v ->
    output a = v
  by grind [output, Std.Args.getOptionOr_hit]
```

These cases distinguish a **missing** `--output` from a supplied empty value
(`--output=`). The latter stays empty. The [client regression](Tests/ArgsProofs.lean)
also erases the proofs and asks Hammer to rediscover them offline. See the
[parser benchmark](ROADMAP.md#args-benchmark) for repeated flags and the `--` delimiter.

### Using a digest length without a local proof

The [public length law](std/Std/Sha256.hol) states that `hashString` returns
exactly 32 bytes. The verifier can use it for an ordinary array bounds check:

```elm
core module Client exposing (last)
import Std.Sha256

last : &String -> Byte
last s =
  let bs = Sha256.hashString s
  in copy (Array.get &bs 31)
```

This passes strict verification without a `Client.hol`. Changing `31` to `32`
fails with `index_bounds`. The [regression](Tests/Sha256Proofs.lean) checks
both directions without exposing the implementation to the client.

### Using a decoded WAV header safely

A successful `Std.Audio.decodeWav` guarantees a sample rate from 1 to
384000 and one or two channels. The multiplication below needs *both*
bounds. A strict importing project can use the [checked result law](std/Std/Audio.hol)
automatically in the `Ok` branch, without a `Client.hol`:

```elm
core module Client exposing (byteRate)
import Std.Audio

byteRate : &Array Byte -> Int
byteRate bs =
  case Audio.decodeWav bs
    | Ok w -> w.sampleRate * w.channels * 2
    | Err _ -> 0
```

A `Wave` built directly by the caller does not have this guarantee. The
[tests](Tests/AudioProofs.lean) remove the result law and check that the
same client then fails the overflow check.

The encoder checks caller-created records. A successful result contains
exactly `44 + 2 * Array.length &w.samples` bytes. A strict caller can read
the last header byte, but **not** the first payload byte without further
evidence: an empty wave has a header and no samples.

```elm
core module Client exposing (header)
import Std.Audio

header : &Audio.Wave -> Byte
header w =
  case Audio.encodeWav w
    | Ok bs -> copy (Array.get &bs 43)
    | Err _ -> 0u8
```

### Scaling a clamped value

Both a two-sided guard and a proved library range work. For example, this
strict client needs no local proof, even though the scale factor is much
larger than one:

```elm
core module Client exposing (pcm)
import Std.Math

pcm : Float32 -> Float32
pcm x = Float32.round (Math.clampF32 x (-1.0f32) 1.0f32 * 32767.0f32)
```

Multiplying **before** clamping would still allow overflow. Verification
establishes finiteness here, not an exact real-valued product or a bound
on quantization error. A bound on the absolute value works too:

```elm
degrees : Float32 -> Float32
degrees x =
  case
    | Float32.abs x <= 1000.0f32 -> Math.radToDeg x
    | otherwise -> 0.0f32
```

Replacing `Float32.abs x` with `x` loses the lower bound: a large negative
input can still overflow. The strict caller proves `isFinite (x * 57.29578f32)`
from the guard. The library has to prove this condition really suffices;
there is no runtime evaluation of the proof formula.
[Numerical rules](ROADMAP.md#bounded-floating-point-arithmetic-round-12),
[contract comparison](ROADMAP.md#numerical-contracts-and-mixer-boundaries-round-15).

## Verification coverage

`verify --coverage` asks which `core` checks would pass under strict verification. It reads
`.xy` sources and sibling `.hol` proofs without editing the project or executing its code.

```sh
# From the compiler repository after lake build:
.lake/build/bin/xylem verify --coverage examples/log_analyzer/src/Main.xy
.lake/build/bin/xylem verify --coverage std

# Inside a project, with xylem on PATH:
xylem verify --coverage
```

- **Obligations** counts proved versus generated strict checks in the project's `core`
  modules, including private helpers and loops. Read the final strict verdict too: a call
  to an unproven dependency can block a project even if all its local checks pass.
- **Public core API** counts exported, non-`test_*` functions available to strict callers.
  It includes both unconditional proofs and proofs with caller conditions. For example,
  `Std.Int.abs` is conditional: its caller must rule out `Int.minValue`. [Std.Date](ROADMAP.md#date-benchmark)
  accepts every `Int` timestamp for reading and formatting; `toUnixMs` has a field-range
  and representability condition for writing. By contrast, [Std.Image](ROADMAP.md#image-benchmark-pixels-and-clipping-round-6)
  accepts even hand-built records with incomplete buffers: an absent pixel reads
  as transparent black and a write there is a no-op. The `std` target measures the whole
  standard library on this basis, not just the modules a project uses.
- **Blockers** include source locations and check kinds. Each unproven public function is
  attributed to its first blocker, so one check can account for several functions.

At the [round 20 checkpoint](ROADMAP.md#mixer-overlap-and-synthesis-bounds-round-20),
344 of 360 public `core` functions (95.6%) are strict-compatible: 335
unconditional and nine conditional. For example, `Audio.mixInto` checks
multiplication and addition **only in the overlap**. The first product
below would overflow, but its destination would be at index `-1`, so
it is never evaluated. The strict importer needs no handwritten proof:

```elm
core module Client exposing (clipped)
import Std.Audio

clipped : Array Float32
clipped = Audio.mixInto [0.5f32] &[2.0f32, 0.01f32] (-1) 3.0e38f32
```

Change `(-1)` to `0` and the first sample overlaps: strict verification
rejects the call. [Positive and negative examples](Tests/AudioProofs.lean).

With `[verify] no_traps_in_core = false` (the default), missing **strict-only** proofs are
informational. Ordinary verification errors still fail. With `true`, a blocked project
returns a nonzero exit code, just like `xylem verify`. Library coverage gaps on the `std`
target are informational. Coverage measures trap safety, not test execution or functional
correctness; an unproven check is not necessarily a bug.

Add `--json` for a machine-readable report, e.g. `xylem verify --coverage --json std`.
This changes only the format, not the verification policy or exit status. Each module lists
its public functions by qualified name, with an `unconditional`, `conditional` (including
the condition), or `unproven` (including the first blocker) status.

## Continuous integration

[GitHub Actions](https://github.com/tohnk/Xylem/actions/workflows/ci.yml) checks pushes to
`main` and pull requests on a fresh Apple Silicon Mac. A failed check is visible on GitHub;
it does not undo a push. Local edits and commits do not contact GitHub.

To run the same checks locally, install [elan](https://github.com/leanprover/elan) (Lean is
pinned by `lean-toolchain`), the Xcode command line tools, LLVM, Z3 and Python 3. The full
native suite links the macOS platform package. From the repository root:

```sh
brew install llvm z3
lake build xylem XylemProofs xylem_test
.lake/build/bin/xylem check-toolchain
scripts/verify_layers.sh
.lake/build/bin/xylem fmt --check std libs examples
python3 scripts/check_verification.py
.lake/build/bin/xylem_test  # all suites; CI runs independent suites in parallel
```

The verification check requires strict mode for the example projects in this repository
(not for new user projects). It also guards the individual functions in
[Tests/stdlib-coverage.txt](Tests/stdlib-coverage.txt), not a percentage. A missing proof,
a new condition on an unconditional function, or a changed condition fails the check. The
comparison is textual; an intentional change needs review. Adding unproven functions or
improving proofs is fine. Run `python3 scripts/check_verification.py --update` and commit the
baseline diff to protect new gains. The update refuses to overwrite a regression.
