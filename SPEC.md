# Xylem v1 — Language & Compiler Specification

Concrete v1 specification implementing the design philosophy in [THESIS.md](THESIS.md).
Sections marked **planned** describe the next language revision, not syntax accepted by the current compiler.

---

## 1. Lexical & Block Structure

- **Indentation blocks.** Lightweight Elm-style off-side indentation for `let`/`in`, `case` arms, and guards. No Haskell layout-error rule, no `;;` / `begin..end`, and **no `where` clauses** (local bindings use `let ... in ...` exclusively so reading order matches strict evaluation and ownership order).
- **Identifiers.**
  - Values, functions, parameters, type variables, and record fields: `lowerCamelCase`.
  - Types, constructors, and module segments: `UpperCamelCase`.
  - Wildcard & unused bindings: unused bindings, parameters, and imports are **hard compile-time errors**. Intentionally ignored affine/`Copy` bindings use `_` or `_name` (leading underscore); `linear` values can never be ignored with `_` or `_name`.
- **Literals.**
  - `Int`: bare decimal (`42`, `1_000_000`) and hex (`0xFF`) literals are always 64-bit signed `Int`.
  - `Float`: bare decimal literals with fractional part (`3.14`, `1.0e-5`) are always 64-bit `Float`.
  - **Strict typed numeric literal suffixes *(implemented, Stage 4)*:** fixed-width numeric constants use explicit suffixes (`42i32`, `10u32`, `0xFFu64`, `255u8`, `1.5f32`), checked for exact range/finiteness **at compile time** (e.g., `300u8` or `1.0e50f32` is a compile-time error). Every literal token has a single unambiguous type, preserving pure HM inference with zero numeric defaulting.
  - `Char`: single-quoted Unicode scalar (`'a'`, `'\n'`).
  - `String`: double-quoted valid UTF-8 (`"hello"`).
  - `Unit`: `()`.
  - Tuples: `(a, b)` (2+ elements).
  - Arrays: `[1, 2, 3]` constructs a contiguous owned **`Array a`** (Xylem's primary collection; linked `List a` is an ordinary stdlib ADT `data List a = Nil | Cons a (List a)`).
- **Operators & fixed precedence.** No user-defined operators, no `infixl`/`infixr` fixity declarations, no operator sections (`(+ 1)`), and no `++` concatenation operator (use named `String.append` / `Array.append` so heap allocations stay explicit). From tightest to loosest:
  1. Tight prefix `&` (`&x`, `&u.name`, `&(expr)`) and record field access (`u.name`)
  2. Function application (`f x y`) and `copy x` *(negative arguments use parens `f (-1)` to avoid ambiguity with subtraction `f - 1`)*
  3. Unary `-` *(prefix negation on signed primitive numerics `Int`/`Int32`/`Float`/`Float32` and SIMD vectors `Vec2`/`Vec3`/`Vec4`)*
  4. `*`, `/`, `%` *(left-associative: `*`/`/` on primitive numerics & SIMD vectors; `%` on integer types only; Euclidean on signed integers)*
  5. `+`, `-` *(left-associative: primitive numerics & SIMD vectors)*
  6. `|>` *(left-associative, syntactic data-first pipe — tighter than comparisons so `xs |> Array.length == 0` works directly in guards)*
  7. `==`, `!=` *(built-in `Eq`)* and `<`, `<=`, `>`, `>=` *(scalar primitive numerics)* — **non-associative** (`a == b == c` is a syntax error)
  8. `&&` *(right-associative, short-circuiting `Bool`)*
  9. `||` *(right-associative, short-circuiting `Bool`)*
  - Boolean negation is prefix `not` (`not flag`). Short-circuiting `&&` / `||` expose the left-hand condition as an assumption when checking Layer 1 (`core`) VCs on the right-hand side.

---

## 2. Surface Grammar & Core Constructs

### 2.1 Modules, Imports, Exports, & Prelude
- Every file begins with a layer-tagged module header and an explicit `exposing (...)` list (no wildcard `exposing (..)` on module exports):
  ```text
  core module Core.Parser exposing
    ( Token(..)     -- type + all constructors/fields visible
    , Parser        -- opaque type (constructors/fields hidden)
    , parse
    )
  ```
  Valid layer prefixes are `core module`, `format module` *(renamed from `pure module` in Stage 8)*, `shell module`, and `ffi module`.
- **Imports:** qualified by default (using the last module segment unless aliased with `as`), with optional explicit `exposing (...)` list (no wildcard `exposing (..)` on imports so every identifier has an explicit traceable origin):
  ```text
  import Core.Array                       -- qualified as Array.map
  import Core.Array as Arr                -- aliased as Arr.map
  import Core.Parser exposing (Token(..)) -- brings Token, Ident, Eof into scope
  ```
- **Automatic prelude (no import):**
  - Primitives (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Vec2`, `Vec3`, `Vec4`, `Bool`, `Char`, `Unit`), `String`, `Array`, zero-copy slices (`Slice`, `StrSlice`), and explicit heap indirection (`Box`).
  - `assert : Bool -> Unit` and the structural operations `Ord.compare` and `Hash.hash`.
  - The sum types `Ordering` (`LT`, `EQ`, `GT`), `Maybe` (`Nothing`, `Just`), `Result` (`Ok`, `Err`), and `IoError`, and, in `shell` modules, the linear types `Console` and `File` plus the `FileStat` record.
  - **Library extensions of those namespaces:** `Std.Array`, `Std.String`, `Std.StrSlice`, `Std.Maybe`, `Std.Result`, `Std.Char`, `Std.Int`, and (in `shell`) `Std.File` are ordinary `.xy` modules, imported implicitly the first time a module uses one of their functions. `Array.push` (compiler-implemented) and `Array.map` (library) are therefore both available without an import. An explicit `import Std.Array` stays legal, and is still needed for `as` or `exposing`.
- **Compiler-implemented modules that need an import:** heap containers, parallelism, concurrency, and OS services are built into the compiler, but their namespaces and type names are only in scope after an ordinary import (`import Std.Channel exposing (Sender, TryRecv(..))`, then `Channel.send`). The compiler names the missing import in its error. Until then, user code may define its own `Scope`, `Child`, `Arena`, and so on. `Std.Arena`, `Std.GcArena`, `Std.SlotMap`, and `Std.CompactSlotMap` also have a library file of the same name (`std/Std/SlotMap.xy`), so one import gives both the compiler's `SlotMap.get` and the library's `SlotMap.fold`; the layer rules apply to both halves.
  | Layer | Modules (types) |
  | :--- | :--- |
  | `core` | `Std.Arena` (`Arena`, `ArenaId`), `Std.SlotMap` (`SlotMap`, `SlotId`), `Std.CompactSlotMap` (`CompactSlotMap`, `CompactSlotId`), `Std.SecondaryMap`, `Std.CompactSecondaryMap`, `Std.GcArena` (`GcArena`, `GcId`), `Std.Par` |
  | `shell` | `Std.Task` (`Scope`), `Std.Channel` (`Sender`, `Receiver`, `TryRecv(..)`, `RecvTimeout(..)`, `Select2(..)`), `Std.Oneshot` (`Reply`, `Awaiter`), `Std.ReqChannel` (`ReqSender`, `ReqReceiver`), `Std.Cancel` (`CancelTrigger`, `CancelToken`), `Std.Trap` (`TrapError(..)`), `Std.CrashSnapshot`, `Std.Process` (`Child`), `Std.Dir`, `Std.Env`, `Std.Time`, `Std.Signal`, `Std.Os` |
- **Constructor scope:** an unqualified constructor resolves to the nearest declaration: local first, then `exposing (T(..))`, then the prelude. A module may declare `data Token = Ident String | Eof`; `IoError.Eof` still names the prelude constructor. The `Ordering`, `Maybe`, and `Result` constructors are reserved because `try`, `compare`, and `deriving` desugar to them.

### 2.2 Type & Value Declarations
- **Unboxed-by-default ADTs, records, & explicit `Box a` *(Stage 5)*:**
  - All `tuple`s, `record`s, and non-recursive `data` types (including `Maybe`, `Result`, `IoError`, `Vertex`, `Transform`) compile **unboxed inline by value** (registers / stack / tightly packed inside `Array`) with zero hidden heap allocation. Flat all-primitive `record`s have C-compatible inline layout and cross Layer 4 `ffi` inside zero-copy array/slice views directly (no separate `cstruct` keyword needed).
  - Non-linear single-constructor, single-field `data` declarations (e.g., `data NodeId = NodeId Int`) compile with zero wrapper overhead and inherit `Copy` when their inner type is `Copy`; no separate `newtype` keyword exists.
  - **Explicit `Box a` for recursive heap data:** recursive `data` types (`data Tree = Leaf Int | Node (Box Tree) (Box Tree)`) explicitly wrap recursive self-references in affine `Box a` (or store nodes flat in `Arena`/`SlotMap`/`GcArena`) so heap allocation is never hidden.
  ```text
  data Maybe a = Nothing | Just a
  data NodeId = NodeId Int
  data Tree = Leaf Int | Node (Box Tree) (Box Tree)
  linear data File = ...
  ```
- **Nominal records & field punning:** declared with `record` (or `linear record` if any field is `linear`). Construction carries the record type name to avoid field-name collisions across types (`User { name = "Ada", age = 30 }`), with Elm-style field punning in both literals and patterns (`User { name, age }`). Updates (`{ u | age = 31 }`) and field accesses (`u.name`) omit the type name since the base expression's type is known.
  ```text
  record User =
    { name : String
    , age : Int
    } deriving (Eq, Ord, Hash, Debug)
  ```
- **Deriving:**
  - `deriving (Eq)` opts a type into built-in `==` / `!=` (only valid if all fields satisfy `Eq`; forbidden on functions, linear types, and opaque abstract types without opt-in).
  - `deriving (Ord)` opts a type into built-in `Ord` and generates `MyType.compare : &MyType -> &MyType -> Ordering` (`LT | EQ | GT`). *(Stage 7 unifies **all** `T.compare` functions—including primitives like `Int.compare` and generic `Ord.compare`—to take `&T -> &T -> Ordering`, with zero indirection overhead on scalars since lifetimes erase.)*
  - `deriving (Hash)` *(Stage 7)* opts a type into built-in `Hash` (`Hash.hash : Hash a => &a -> UInt64`).
  - `deriving (Debug)` *(Stage 7)* generates `MyType.debug : &MyType -> String` strictly for diagnostic printing (no `Show` constraint; production formatting uses explicit named functions).
- **Functions & annotations (global principal inference + strict written contracts):**
  - **Global HM inference where a unique principal type exists:** top-level type signatures are optional across all layers (including `core` functions and public exports) as well as local `let` bindings and lambdas whenever HM can infer a single principal type (ordinary ML types, rank-1 polymorphism, built-in `Eq`, and `Affine`/`Linear` kind usage).
  - **Explicit annotations required where no single answer can be inferred:** `record`/`data` lifetime declarations, functions with 2+ input borrows returning a borrow, higher-ranked lifetime functions, and `foreign` declarations require explicit signatures.
  - **Strict written-signature contract (no hidden constraints):** whenever a function carries an explicit signature, the body is checked strictly against what is written—the compiler never attaches hidden inferred constraints (such as undeclared `Eq` requirements) behind a written signature.
  - Non-structural recursion in Layers 1 & 2 requires an explicit `decreases <expr>` clause.
  - Potentially non-terminating functions require `partial` and are permitted **only in Layer 3 (`shell`)**.
  - `foreign` declarations are permitted **only in Layer 4 (`ffi`)**.

### 2.3 Expressions & Control Flow
- **`let ... in ...` & irrefutable destructuring:** introduces local bindings in strict top-to-bottom evaluation order. Patterns in `let` and function parameters allow **strictly irrefutable** (single-constructor) destructuring: tuples (`(k, v)`), nominal records (`User { name, age }`, with `User { name, .. }` ignoring remaining fields only if none of the omitted fields are `linear`), and single-constructor `data` (`NodeId n`). Refutable patterns (multi-constructor ADTs or literals like `Just x` / `0`) are rejected at compile time and must use exhaustive `case`, so `let` can never trap. Desugars to a 1-arm `case`.
- **`case` expressions & exhaustive guards** (one branching construct; no `if`/`then`/`else`):
  - **Patterns:** `case subject | pattern -> result | _ -> fallback`. Evaluate the subject once. Each arm starts with `|`, including the first; there is no `of`. Patterns can bind, borrow, or move fields. Maranget's algorithm checks exhaustiveness and rejects redundant arms. `_` matches the remaining values, subject to the usual linearity restrictions.
  - **Boolean decisions:** omit the subject: `case | c1 -> a | c2 -> b | otherwise -> c`. Test guards in source order, stopping at the first true condition. A guard block must end with `otherwise`, even if the preceding conditions appear exhaustive. `_` is not a guard. `try` is permitted in results, not conditions.
  - **Conditions on a pattern:** attach an indented guard block directly to the pattern **without** an intervening `->`. Once a pattern matches, its guards decide the result; they never fall through to a later pattern. Each such block has its own `otherwise`. There are no function-equation-level guards.
  - **Layout:** align sibling bars; indent nested blocks further. Inline arms are allowed. Parenthesize a nested inline `case` to delimit its arms. `in case` is ordinary composition: `in` ends the `let` bindings and `case` starts the result expression. The bars in `data`, record updates, `||`, and `|>` have not changed.
  - **Style, not a type restriction:** `case flag | True -> a | False -> b` is legal. Prefer `case | flag -> a | otherwise -> b`. Use structural matching for compound patterns such as `(True, Just n)` and for borrowed `&Bool`. Guards still lower to Boolean decisions in Core IR.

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

- **Explicit lambdas:** `\x y -> expr`. No implicit partial application or currying, no point-free composition operators (`<<`, `>>`, `<|`).
- **Syntactic data-first `|>`:** desugars directly at parse/elaboration time into the first argument of the target call with zero closure allocation:
  - `xs |> List.map f` → `List.map xs f`
  - `arr |> Array.set 0 42` → `Array.set arr 0 42`
  - `x |> f` → `f x`
  - Every library combinator takes its subject first, so it chains: `m |> Maybe.map f |> Maybe.unwrapOr 0`, `r |> Result.mapErr g`.
- **Record field updates (Elm-style, including nested paths):**
  - `{ user | name = "Ada" }`
  - `{ state | player.score = state.player.score + 1 }`
  - `{ ball | at.x = ball.at.x + 1.0f32 }` *(a path may end in a component of a `Vec2`/`Vec3`/`Vec4`; `{ v | x = 0.0f32 }` updates a vector itself)*
  - `{ user | name = String.append user.name "!" }` *(a new value may use up the old field, so no `copy` is needed)*
  - Semantically produces a new immutable value; compiled to in-place mutation when the base record is uniquely owned (affine).
- **Borrows (`&`) & explicit `copy`:**
  - Read-only borrows are created with tight prefix `&` (`&x`, `&user.name`, `&(expr)`), binding tighter than function application so `String.length &s` parses cleanly without extra parentheses.
  - Reading through `&'a T` requires no `*` deref syntax (`*` remains strictly multiplication): field access (`u.name`) and `case` pattern matching work directly on `&'a T` (binding inner fields as `&'a Field`).
  - Built-in `copy expr` duplicates a non-linear owned value without moving it (`let s2 = copy s` leaves both `s` and `s2` usable) or turns a borrow `&'a T` into an owned `T` (`let x = copy r`). Applying `copy` to a `linear` value is a compile-time error.
  - **Lifetime elision & higher-ranked `forall 'a.` in function signatures:**
    1. `&T`, `Slice a`, or `StrSlice` in a parameter when the return type contains no borrow/slice introduces a fresh anonymous lifetime (`String.length : &String -> Int`, `countWords : StrSlice -> Int`), and in a callback parameter desugars to a higher-ranked lifetime (`(&String -> Int) -> Int`, `(StrSlice -> Int) -> Int`).
    2. When there is exactly one input borrow/slice and the return type contains a borrow/slice, the output ties to that input (`firstWord : &String -> &String`, `trimLine : StrSlice -> StrSlice`).
    3. Functions with 2+ input borrows returning a borrow, all `record`/`data` declarations, and complex higher-ranked callbacks (returning a sub-borrow tied to a local callback input or mixing outer & inner lifetimes) name lifetimes explicitly using `'a` and `forall 'a.` *(Stage 6)* — e.g., `&'cfg Config -> (forall 'line. &'cfg Config -> StrSlice 'line -> Int) -> Int`. Higher-ranked quantification is strictly over lifetimes, keeping HM value polymorphism rank-1.
- **Linear & affine state threading (`!token` sugar):** explicit `let` rebinding (`let (console, line) = Console.readLine console in ...`) permits `let` to shadow a name once the previous binding is moved on the RHS. Purely syntactic **`!var` threading sugar** inside `let` blocks desugars directly at parse time to the same rebindings (with zero `&mut` or semantic change):
  - Bare statement: `let Console.print !c &"hi"` → `let c = Console.print c &"hi"` (and `let !c |> Console.print &"a" |> Console.print &"b"` → `let c = Console.print (Console.print c &"a") &"b"`).
  - Value binding: `let res = File.write !f &"hi"` → `let (f, res) = File.write f &"hi"`, and `let id = !sm |> SlotMap.insert v` → `let (sm, id) = SlotMap.insert sm v`.
  - Multiple tokens: `let swap !a !b` → `let (a, b) = swap a b`, and `let ok = transfer !src !dst 10` → `let (src, dst, ok) = transfer src dst 10`.
  - Parenthesized wrapper calls in a `let`/`try` RHS: `let got = try Result.mapErr (File.tryLock !f) toAppErr` and `let txt = try (File.readAll !f) |> mapIo` hoist `(f, bangTmp) = op f ...` immediately before the outer binding while keeping `defer`/`errdefer` armed on the rebound variable.
  - `!var` is rejected outside `let` binding RHS calls/pipes (with a diagnostic hinting `not x` for boolean negation), on ignored names (`!_x`), on duplicate variables in the same call (`!a !a`), inside lambdas/arrays/records, or when combined with binary operators (`f !x + 1`).
- **Error propagation (`try`) & lexical cleanup (`defer` / `errdefer`) *(Stage 8–9)*:**
  - **Low-precedence prefix `try`:** works in `let` bindings (`let x = try expr`, `try expr`), parenthesized subexpressions (`Ok ((try parsePos n) + 1)`), `case` / guard arms (including `let x = case | flag -> try a | otherwise -> 0`), and `Result`/`Maybe`-returning function/lambda bodies. Binds looser than function application and `|>` (`let raw = try File.readText path |> mapIo`) and desugars into `case` early return on both `Result` and `Maybe` without ever silently converting error types, mixing `Result`/`Maybe`, crossing closure boundaries, or lifting out of short-circuit `&&`/`||` RHS, guard conditions, or `defer` cleanups.
  - **Lexical `defer` / `errdefer` (Layer 3 `shell`):** for live linear resources inside `let` blocks, `errdefer <cleanup>` runs only on `Err`/`Nothing` exits triggered by `try` while the resource is still live (propagating into nested `case` arms / `let` blocks in the `let` body while disarming automatically once consumed/rebound on the normal path); `defer <cleanup>` runs on every exit while the resource is still live. Integrates cleanly with `!token` threading (including nested parenthesized `!var`) and lowers directly into nested `case` branches verified by Xylem's linearity checker (zero leaks, zero double-close).
- **Compile-time typed holes (`_?` / `_?name`):** placeholder expressions that assign a fresh HM type variable, unify normally, and always emit a compile-time error reporting the solved expected type and bindings in scope (never producing a binary). No runtime-trapping `todo` in v1.

### 2.4 Local iteration

`loop ... in` is an expression. Its bindings describe immutable state, not mutable variables.
Returning a value finishes the loop; `recur { ... }` starts the next iteration.

```elm
countPositive : &Array Int -> Int
countPositive xs =
  loop scan
    i = 0
    count = 0
    decreases Array.length xs - i
  in case
    | i >= Array.length xs -> count
    | copy (Array.get xs i) > 0 -> recur { i = i + 1, count = count + 1 }
    | otherwise -> recur { i = i + 1 }
```

- **Header.** Write one or more distinct simple bindings using `let` layout. Omit the label to start directly with a binding (`loop i = 0`). Initializers run once, left to right, and may refer to earlier bindings. `loop` and `recur` are contextual: `loop n` and `recur n` remain ordinary function applications.
- **Named updates.** `recur { i = i + 1, state }` targets the innermost loop. Evaluate the right-hand sides in written order in the current environment, then transfer *all* next-state values together. Thus `recur { a = b, b = a }` swaps the values. A pun (`state`) means `state = state` using the current lexical binding. Omitting `state` carries the original loop parameter, **not** a local shadowing it. A moved parameter cannot be carried implicitly. Repeated and unknown fields are errors. `recur {}` carries every parameter unchanged; termination rules still apply.
- **Captures.** Invariant `Copy` values and existing read-only borrows are available directly. Outer owners used through `&` are borrowed for the invocation. Put owners you need to consume or update, and all linear resources, in the header. Each path must discharge or transfer every linear resource exactly once. For example, after `let (rx, msg) = Channel.recv rx`, write `recur { rx }` to transfer the replacement receiver.
- **Tail position.** `recur` is valid as the body result and through `let … in`, pattern arms and guard results. Not in an initializer, guard condition, argument, update expression, or across a lambda. A nested loop introduces a new target; labels are for proofs, not jumps.
- **Native stack guarantee.** The compiler lifts each loop into a private, typed helper, with no loop closure. It checks borrows, verifies continuation positions after drop insertion and hoisting, and requires LLVM `musttail` on each back edge. A loan of an iteration-local owner cannot cross this edge. This guarantee is about iteration in native code; it does not change ordinary recursion or the reference evaluator's budget.
- **Cleanup.** `try` propagates through a loop, not to an implicit closure boundary. Evaluate the updates, then run iteration-local `defer` cleanups before continuing. Enclosing cleanup stays armed across iterations. `errdefer` fires on propagated `try` failures, not on an ordinary error value. Rename a shadowing local if it would change which resource a deferred cleanup refers to.
- **Termination.** Use `decreases` in the header after the bindings. The same totality and trap checks apply as for a recursive function. A `partial` shell function may contain a loop without a measure; it still has the native stack guarantee.

**Proofs.** A label must be unique within its enclosing function. In the corresponding `.hol`
file, refer to the loop as `function.label`. State and captured variables are in scope by
source name, without a second parameter list. For the example above in module `Scan`:

```text
proof Scan

invariant countPositive.scan :
  0 <= count /\ count <= i /\ i <= Array.length xs

discharge_all by arith
```

This declares a checked precondition, not an axiom. Verification must establish it both at
entry and at each `recur`, including in non-strict projects. Inserting unrelated loops does not
change the name. See `analyzeLog.scan` in `examples/log_analyzer` and `summarizeReceipts.collect`
in `examples/job_broker` for strict examples; the broker's workers use unnamed linear loops.

---

## 3. Type System & Primitives

- **Hindley–Milner core:** simple types + rank-1 polymorphism (global principal generalization for top-level functions; local `let` bindings are monomorphic). No type classes, no instance resolution, no superclasses, no coherence rules, no numeric defaulting, no GADTs, no HKTs, no dependent types in the executable language.
- **Monomorphization:** whole-program monomorphization specializes all polymorphic functions before LLVM lowering. Polymorphic recursion is rejected at compile time.
- **Primitive types:**
  - **Fixed-width integers:** `Int` (`i64`, default integer literal type), `Int32` (`i32`), `UInt32` (`u32`), `UInt64` (`u64`), and `Byte` (`u8`). Every integer type provides named bounds constants (`*.minValue`, `*.maxValue`), trapping checked operators (`+`, `-`, `*`, `/`, `%`, plus unary `-` on signed `Int`/`Int32`), ordering operators (`<`, `<=`, `>`, `>=`, `*.compare`), explicit conversions (`fromInt`, `toInt`, `wrappingFromInt` across `Byte`/`Int32`/`UInt32`/`UInt64`, `UInt64.wrappingToInt`, and bit-reinterpreting `Int32.fromUInt32` / `UInt32.fromInt32`), explicit wrapping arithmetic (`wrappingAdd`, `wrappingSub`, `wrappingMul`), bitwise logic (`bitAnd`, `bitOr`, `bitXor`, `bitNot`), and **(Stage 4)** explicit bit shifts & bit-manipulation ops (no `<<`/`>>` infix operators; shift count always `Int`):
    - `shl : T -> Int -> T` *(pure bitwise left shift; traps `.invalidShift` / emits `0 <= n && n < bitWidth` VC only on invalid count)*
    - `lshr : T -> Int -> T` *(logical zero-fill right shift across all 5 integer types)* and `ashr : T -> Int -> T` *(arithmetic sign-extending right shift on signed `Int`/`Int32` only; no ambiguous `shr`)*
    - `rotl`, `rotr : T -> Int -> T` *(bit rotates via `llvm.fshl`/`llvm.fshr` with the same `0 <= n < bitWidth` check/VC)*
    - Total bit counts (never trap, zero VCs): `countOnes`, `leadingZeros`, `trailingZeros : T -> Int` (`ctpop`/`ctlz`/`cttz`).
    Signed `/` and `%` use **Euclidean** semantics (`0 <= a % b < |b|` for all `b != 0`, satisfying `a == (a / b) * b + (a % b)`), trapping on `b == 0` and `(min, -1)`; truncated-toward-zero operations are `Int.quot`/`Int.rem` and `Int32.quot`/`Int32.rem`.
    For bounded counters, the library functions `Int.saturatingAdd` and `Int.saturatingSub` clamp the result to `[Int.minValue, Int.maxValue]` instead of trapping or wrapping.
  - **Finite-only floating-point:** `Float` (IEEE 754 `f64`, default float literal type) and `Float32` (IEEE 754 `f32`, GPU/game precision) — both strictly constrained to **finite values only** (no `NaN`, no `±Inf`). Producing `NaN` or `±Inf` traps in runtime layers and emits a finiteness VC under opt-in `core` trap checks. Both support built-in `+`, `-`, `*`, `/`, unary `-`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `compare`, explicit conversions (`Float.fromInt`, `Float.toInt`, `Float.toFloat32`, `Float.toBits`, `Float.fromBits : UInt64 -> Maybe Float`, `Float32.fromInt`, `Float32.fromFloat`, `Float32.toFloat`, `Float32.toInt`, `Float32.toBits`, `Float32.fromBits : UInt32 -> Maybe Float32`), `abs`, `sqrt`, and trig/math builtins (`sin`, `cos`, `tan`, `asin`, `acos`, `atan2`, `floor`, `ceil`, `round`, `min`, `max`, `pow`, `exp`, `log`). Because values are strictly finite, `==` and `compare` are total and well-behaved (`fromBits` returns `Nothing` for `NaN`/`±Inf` bit patterns).
    `-0.0` and `0.0` are the same number: they are equal, and no operation tells them apart. `toBits`, `atan2`, `String.fromFloat`, and `debug` treat `-0.0` as `0.0`, as hashing does, so equal values can always replace each other, in programs and in proofs.
  - **SIMD game vectors:** `Vec2` (`<2 x float>`), `Vec3` (`<3 x float>`), and `Vec4` (`<4 x float>`), all finite-only and `Copy`. They support built-in element-wise `+`, `-`, `*`, `/`, unary `-`, `==`, `!=`, component field projection (`.x`, `.y`, `.z`, `.w` on both owned and `&Vec*` borrows), component updates (`{ v | x = 0.0f32 }`), and named vector operations (`Vec{2,3,4}.new`, `scale`, `dot`, `length`, plus `Vec3.cross`).
  - `Bool` (`True | False`), `Char` (valid Unicode scalar value), `Unit` (`()`) — together with the integer, float, and SIMD vector types above, these are the primitive `Copy` value types.
  - `String` (valid UTF-8) and `Array a` (owned contiguous array) are heap-owning built-in types.
    - Both grow geometrically in place because the owner is unique, so building one with repeated `String.append`, `String.appendSlice : String -> StrSlice -> String`, `String.pushChar : String -> Char -> String`, or `Array.push` is amortized O(1) per byte or element.
  - **Zero-copy borrowed slices *(Stage 6)*:** `Slice 'a a` (borrowed read-only window into `Array a`) and `StrSlice 'a` (borrowed valid-UTF-8 read-only window into `String`), both represented as 16-byte `{ ptr, len }` views, implicitly `Copy`, with zero heap allocation and no implicit coercion from `&Array`/`&String`. Range bounds use **inclusive `start` and exclusive `end`** (`[start, end)` — e.g., `Array.slice &xs 0 mid` and `Array.slice &xs mid len`), providing both `try*` (`Maybe`, Tier 2 for untrusted offsets) and trapping/`core`-VC variants:
    - `Array.asSlice`, `Array.slice`, `Array.trySlice`, `Array.extend`, `Array.appendSlice`, `Slice.len`, `Slice.get`, `Slice.tryGet`, `Slice.sub`, `Slice.trySub`, `Slice.toArray` (explicit owned copy), plus `Eq` when `Eq a`.
    - `String.asSlice`, `String.slice`, `String.trySlice` (UTF-8 char-boundary checked byte offsets), `String.asBytes`, `String.toBytes`, `String.fromBool`, `StrSlice.len`, `StrSlice.byteAt`, `StrSlice.charAt : StrSlice -> Int -> Maybe Char` (decodes the character at a byte offset; `Nothing` out of range or inside a character), `StrSlice.asBytes`, `StrSlice.toBytes`, `StrSlice.sub`, `StrSlice.trySub`, `StrSlice.toString` (explicit owned copy), plus `Eq` and `Ord` (`StrSlice.compare`).
  - **Built-in primitive/SIMD operators only (Odin/Zig approach):** `+`, `-`, `*`, `/`, `%`, unary `-`, and `<`, `<=`, `>`, `>=` are compiler-defined exclusively on the fixed set of built-in numeric/vector primitives above. **User-defined operator overloading on `record`/`data` types is forbidden** (zero type classes, zero hidden allocations). Operators require a concretely resolved operand type — ambiguous polymorphic/unresolved numeric variables are a compile-time error (zero silent numeric defaulting).
- **Closed built-in structural constraints (`Eq`, `Ord`, `Hash`):** a tiny fixed set of unmodifiable compiler-tracked constraints (still with **zero** user-defined type classes, instance blocks, or coherence rules). `Eq` is implemented now; `Ord` and `Hash` land in Stage 7:
  - **`Eq`:** governs `==` and `!=` for primitives (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Vec2`, `Vec3`, `Vec4`, `Bool`, `Char`, `String`, `StrSlice`, `Unit`), slices (`Slice 'a a` when `Eq a`), typed heap handles (`ArenaId`, `SlotId`, `CompactSlotId`, `GcId`), and `deriving (Eq)` types.
  - **`Ord` *(Stage 7)*:** governs `Ord.compare : Ord a => &a -> &a -> Ordering` (unified `&T -> &T -> Ordering` across all primitive and `deriving (Ord)` types, including `Int.compare`, `String.compare`, `SlotId.compare`, etc.).
  - **`Hash` *(Stage 7)*:** governs `Hash.hash : Hash a => &a -> UInt64` on hashable primitives, handles, `StrSlice`, and `deriving (Hash)` types.
  - **Inference & written signatures:** on **unannotated** functions, HM infers `Eq`/`Ord`/`Hash` automatically; on **written** signatures, every required constraint must be stated explicitly (`Eq a =>`, `Ord k =>`, `(Hash k, Eq k) =>`). Combining any of `Eq`/`Ord`/`Hash` with `linear a` is a compile-time error.
  - **Standard library collections & `By` escape hatches *(Stage 7, `.xy` stdlib on top of `Array`)*:** `HashMap k v`, `HashSet k` (`(Hash k, Eq k) =>`), `BTreeMap k v`, `BTreeSet k` (`Ord k =>`), and `Array.sort` (`Ord a =>`), paired with plain higher-order `By` functions (`Array.sortBy : Array a -> (&a -> &a -> Ordering) -> Array a`, custom-hasher maps) whenever non-default ordering or hashing is needed.
- **Linearity kinding:**
  - On **unannotated** functions, HM infers the principal kind under `Affine <: Linear` (`Linear` when a polymorphic parameter is passed through/discharged linearly without dropping, copying, or comparing; `Affine` otherwise).
  - On **written** signatures, unannotated type variables (`a`) default to ordinary **affine** kind (`Affine`), which permits implicit drop; functions accepting linear resources annotate the parameter explicitly (`linear a`), checked strictly against the body (`Affine <: Linear` so affine values can also be passed where `linear a` is accepted, while linear values cannot be passed where affine `a` is required).
- **Single function arrow (`->`):**
  - Functions and lambdas may accept `linear` parameters (e.g., `\c line -> Console.print c line`).
  - Closures **may not capture** `linear` values from an enclosing scope, preserving a single `->` function type throughout the language and stdlib.

---

## 4. Ownership, Lifetimes, & Linearity

### 4.1 Affine Ownership (Default)
- Every ordinary `data` value has a single owner.
- Passing a non-`Copy` value across `->` or binding it to another variable **moves** ownership. Using a moved value is a compile-time error.
- A lambda takes ownership of every non-`Copy` outer variable it uses, even through `&s`, because it may outlive the scope it was written in. To only lend `s`, bind `sRef = &s` before the lambda and use `sRef` inside it; a lambda that is returned or stored needs its own `copy s`. The compiler's errors name the lambda that took the value and suggest both.
- Reading a non-`Copy` field by value (`e.name`) moves the whole record, except in the new values of an update of that record: there each field is moved on its own. `{ e | name = f e.name }` and `{ w | hero.name = w.foe.name, foe.name = w.hero.name }` need no copies, linear fields beside the updated one are carried over, and a field that is taken but not replaced is an error. If the new values need the record as a whole (`show &e`), they must do so before the first field is taken.
- Live owned affine values are dropped deterministically in reverse lexical order at scope exit (or at last use / branch death).
- Because affine values are guaranteed uniquely owned, the compiler lowers record updates and owned collection operations (`Array.set`, `Array.swap`, etc.) to **in-place mutation** with zero runtime uniqueness checks and zero reference counting.

### 4.2 First-Class Read-Only Lifetimes (`&'a T`)
- Borrows are strictly read-only (no `&mut`).
- Lifetimes are **covariant** (`&'long T` usable as `&'short T`) and multiple read-only borrows never conflict with each other.
- Borrows may be returned from functions and stored inside records/ADTs (enabling zero-copy slices, views, cursors, and AST/graph views into arenas).
- An owner cannot be moved or dropped while any borrow referencing it is live; non-lexical lifetimes (NLL) release borrows after their last use, and each tuple slot is tracked independently across destructuring (`let (_, b) = (&s1, &s2)` frees `s1` while keeping `s2` borrowed by `b`).
- **One checker for moves, borrows, and lifetimes:** every place a value can hold a borrow has a region, borrowing a local variable records a loan at its region, and flow between values adds edges. Every borrow question is one reachability query over that graph (`reachFrom_sound` proves it never misses a flow). Two consequences:
  - `copy` peels exactly the borrow it reads through and keeps the borrows inside, for generic code too: `duplicate : &a -> a`, `firstCopy : &Array a -> a`, and `&'x Array (StrSlice 'a) -> StrSlice 'a` are all accepted.
  - A borrow sent through a channel is seen by whoever holds the other end, so its owner cannot be moved or go out of scope while a receiver could still read it.
- Lifetimes exist solely for static memory safety and are **completely erased** before monomorphization and before exporting Layer 1 (`core`) code to the HOL verifier.

### 4.3 Copying Rules
- **Implicitly `Copy`:** primitive scalars & SIMD vectors (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Vec2`, `Vec3`, `Vec4`, `Bool`, `Char`, `Unit`), typed runtime-tagged heap handles (`ArenaId a`, `SlotId a`, `CompactSlotId a`, `GcId a`), fieldless enums, non-linear single-constructor single-field `data` wrapping a `Copy` type (e.g., `NodeId`), read-only borrows (`&'a T`), and zero-copy slices (`Slice 'a a`, `StrSlice 'a`).
- **Explicit `copy` required:** all `record` types (including all-scalar records like `Point` — no `deriving (Copy)` in v1), multi-field/multi-constructor ADTs, `Box a`, and heap-owning built-ins (`String`, `Array`). Allocations and bulk struct copies are never hidden behind implicit copies.

### 4.4 Arenas & Pay-as-You-Go Heaps (No Global GC / RC)
- No compiler-wide Perceus runtime, no global tracing GC, and no `Rc` in v1. The compiler core remains strictly affine + `&'a T` + `linear`, while specialized graphs, dynamic pools, and cyclic structures use three isolated pay-as-you-go container heaps whose handles are implicitly `Copy`, support `Eq`/`Ord`/`Hash`, and carry runtime container-identity (`uid`) and generation (`gen`) tags so wrong-container or stale handles can never silently read the wrong slot:
- **Compiler-managed bit-packed handle layout & overflow safety *(Stage 5)*:** all bit packing stays internal to the compiler/runtime (handles remain abstract/opaque), with a **FIFO freelist** to spread slot churn evenly and zero silent wraparound anywhere:
  - **`ArenaId a` & `GcId a` → 8 bytes (`u64`):** `[32-bit uid | 32-bit idx]` (4.29B arenas/compactions, 4.29B items; traps immediately if `uid` or `idx` cap is exceeded).
  - **`SlotMap a` / `SlotId a` (default) → 16 bytes (`{ u64 uid, u32 gen, u32 idx }`):** unlimited map creations, 4.29B slots, 4.29B generations/slot, zero bit-shifting, 4B `gens` metadata per slot.
  - **`CompactSlotMap a` / `CompactSlotId a` (opt-in for hot 8-byte ECS tables) → 8 bytes (`u64`):** `[16-bit uid (65,535 maps) | 24-bit gen (16.7M reuses/slot) | 24-bit idx (16.7M slots)]`.
  - **Generation overflow policy:** when a slot reaches `gen == GEN_MAX` on `remove`, the value is moved out/dropped normally and that single slot index is **retired** (never pushed back to the freelist; backing storage frees when the `SlotMap` is dropped/drained), avoiding both silent ABA wraparound and unexpected crashes. `uid`/`idx` exhaustion traps immediately.
  - **`Arena a` / `ArenaId a`** *(bump-allocated immutable arena with runtime UID verification)*:
    - `Arena.new : Unit -> Arena a`
    - `Arena.alloc : Arena a -> a -> (Arena a, ArenaId a)`
    - `Arena.get : &'a Arena a -> ArenaId a -> &'a a` *(traps `.invalidHandle` on wrong-arena or out-of-range ID)*
    - `Arena.tryGet : &'a Arena a -> ArenaId a -> Maybe (&'a a)` *(returns `Nothing` on wrong-arena or out-of-range ID)*
    - `Arena.next : &Arena a -> Maybe (ArenaId a) -> Maybe (ArenaId a)` *(the item added right after the given one; `Nothing` as argument starts at the first. Returns `Nothing` after the last item and for an ID from another arena. Items added during a loop are visited too)*
    - `Arena.len : &Arena a -> Int`
    - `ArenaId.index : ArenaId a -> Int`
    - **Library loops (`std/Std/Arena.xy`), in the order the items were added:** `Arena.{fold, ids, find, findId, any, all, isEmpty}`, with `Arena.fold : &Arena a -> linear b -> (linear b -> ArenaId a -> &a -> linear b) -> linear b`. `arenaNext_item` and `arenaNext_done` prove that a loop built on `next` skips no item. All of them are proven free of traps, so strict `core` code can use them.
  - **`SlotMap a` / `SlotId a` (opaque) & `SecondaryMap a b`** *(generational freelist pool with ABA protection, safe dynamic deletion, full support for **linear** element types — `SlotMap File`, `SlotMap (Sender a)`, etc. are linear and must be drained before exit, while affine `SlotMap`s drop automatically — and an opaque `SlotId` with no raw `.index` escape hatch so side tables use `SecondaryMap` safely)*:
    - `SlotMap.new : Unit -> SlotMap (linear a)`
    - `SlotMap.insert : SlotMap (linear a) -> linear a -> (SlotMap (linear a), SlotId (linear a))`
    - `SlotMap.get : &'a SlotMap (linear a) -> SlotId (linear a) -> Maybe (&'a (linear a))` *(returns `Nothing` on wrong-map, freed, or stale-generation ID)*
    - `SlotMap.set : SlotMap a -> SlotId a -> a -> (SlotMap a, Bool)` *(affine `a`; overwrites a live slot in place preserving its `SlotId`/generation and dropping the old value, or drops the passed value and returns `False` on a wrong-map/stale ID without trapping; mirrored by `CompactSlotMap.set`)*
    - `SlotMap.update : SlotMap (linear a) -> SlotId (linear a) -> (linear a -> linear a) -> (SlotMap (linear a), Bool)` *(supports both affine and linear `a`; moves the live element out into the callback and stores the returned value back at the same slot & generation with zero cloning, or returns `False` without calling the callback on a stale/wrong-map ID; mirrored by `CompactSlotMap.update`)*
    - `SlotMap.remove : SlotMap (linear a) -> SlotId (linear a) -> (SlotMap (linear a), Maybe (linear a))` *(returns owned element once — linear when `a` is linear — incrementing slot generation and freeing its slot)*
    - `SlotMap.len : &SlotMap (linear a) -> Int`
    - `SlotMap.drain : SlotMap (linear a) -> linear b -> (linear b -> linear a -> linear b) -> linear b` *(consumes the `SlotMap`, moves every live element in ascending slot-index order into the callback while threading a linear or affine accumulator, and frees the backing buffers)*
    - `SlotMap.next : &SlotMap (linear a) -> Maybe (SlotId (linear a)) -> Maybe (SlotId (linear a))` *(visits live elements in slot order without consuming the map: `Nothing` gives the first ID, `Just id` the one after it, and `Nothing` comes back at the end. Only the slot position of `id` counts, so removing the current element does not end the loop; an ID from another map gives `Nothing`. It returns an ID rather than a borrow, so a loop may change the map between steps: removed elements are not visited, and an element inserted mid-loop is visited only if its slot is still ahead. `slotMapNext_live` and `slotMapNext_done` prove that every returned ID is live and that no live slot is skipped; mirrored by `CompactSlotMap.next`)*
    - **Library loops on `SlotMap.next`** *(`std/Std/SlotMap.xy`, mirrored by `CompactSlotMap`; all accept linear elements)*:
      - `SlotMap.fold : &SlotMap (linear a) -> linear b -> (linear b -> SlotId (linear a) -> &(linear a) -> linear b) -> linear b`
      - `SlotMap.updateAll : SlotMap (linear a) -> (linear a -> linear a) -> SlotMap (linear a)` *(replaces every element in place; all IDs stay valid)*
      - `SlotMap.ids : &SlotMap (linear a) -> Array (SlotId (linear a))`
      - `SlotMap.find : &'a SlotMap (linear a) -> (&(linear a) -> Bool) -> Maybe (&'a (linear a))` and `SlotMap.findId`, which returns the ID instead
      - `SlotMap.any`, `SlotMap.all`, `SlotMap.isEmpty`
    - `SlotId.compare : SlotId (linear a) -> SlotId (linear a) -> Ordering` *(total lexicographic ordering over `(uid, idx, gen)`, also supported in `deriving (Ord)`)*
    - `SecondaryMap.new : &SlotMap (linear a) -> SecondaryMap (linear a) b` *(binds an affine generational side table to the primary `SlotMap`'s UID)*
    - `SecondaryMap.set : SecondaryMap (linear a) b -> SlotId (linear a) -> b -> SecondaryMap (linear a) b` *(in-place update; drops overwritten value and traps `.invalidHandle` on wrong-map UID or stale older generation)*
    - `SecondaryMap.get : &'a SecondaryMap (linear a) b -> SlotId (linear a) -> Maybe (&'a b)` *(returns `Nothing` on wrong-map, empty, or stale-generation slot)*
    - `SecondaryMap.remove : SecondaryMap (linear a) b -> SlotId (linear a) -> (SecondaryMap (linear a) b, Maybe b)`
    - `SecondaryMap.clear : SecondaryMap (linear a) b -> SecondaryMap (linear a) b` *(drops occupied entries and resets occupancy while reusing allocated storage for repeated passes)*
    - `SecondaryMap.len : &SecondaryMap (linear a) b -> Int`
    - `CompactSecondaryMap (linear a) b` *(opt-in generational side table keyed by 8-byte `CompactSlotId (linear a)` with the exact same `new`/`set`/`get`/`remove`/`clear`/`len` API, sharing the runtime `XySecondaryMap` backing with 16-bit UID and 24-bit generation/index checks)*
  - **`GcArena a` / `GcId a`** *(localized arena with in-place node updates for cycles and explicit-root Cheney BFS copying compaction; zero LLVM stack maps or compiler taint)*:
    - `GcArena.new : Unit -> GcArena a`
    - `GcArena.alloc : GcArena a -> a -> (GcArena a, GcId a)`
    - `GcArena.get : &'a GcArena a -> GcId a -> &'a a` *(traps `.invalidHandle` on wrong-arena, pre-compaction stale, or out-of-range ID)*
    - `GcArena.tryGet : &'a GcArena a -> GcId a -> Maybe (&'a a)`
    - `GcArena.set : GcArena a -> GcId a -> a -> GcArena a` *(in-place update; traps `.invalidHandle` on invalid handle)*
    - `GcArena.len : &GcArena a -> Int`
    - `GcId.index : GcId a -> Int`
    - `GcArena.compact : GcArena a -> Array (GcId a) -> (&a -> Array (GcId a)) -> (a -> (GcId a -> GcId a) -> a) -> (GcArena a, Array (GcId a))` *(BFS-traces reachable nodes from `roots`, remaps every live handle via the user `remap` callback, drops unreachable garbage, and mints a fresh arena UID so old pre-compaction `GcId`s fail cleanly)*
    - **Library loop (`std/Std/GcArena.xy`):** `GcArena.foldReachable : &GcArena a -> &Array (GcId a) -> (&a -> Array (GcId a)) -> linear b -> (linear b -> GcId a -> &a -> linear b) -> linear b` *(`foldReachable gc roots children init f` visits everything reachable from `roots` once, cycles included, nearest first. Traps `.invalidHandle` if a root or child ID is not in `gc`, as `compact` does)*
      - It visits exactly the items `compact` keeps, in the order `compact` lays them out, so running `compact` changes nothing but the IDs passed to `f`.
      - There is deliberately no loop over every item. Unreachable items stay in the arena until `compact`, so its result would silently depend on when `compact` last ran.
      - Each call allocates one `Bool` per item in the arena.

### 4.5 Linear Resources (`linear data` / `linear record`)
- Values of `linear data` and `linear record` types (`File`, `Console`, `Scope`, `Sender`, `Receiver`, `Reply`, `Awaiter`, `ReqSender`, `ReqReceiver`, `Tx`, etc.) **cannot** be implicitly dropped or duplicated.
- Every control-flow path (including all `case` arms and guard branches) must consume each live linear value **exactly once** via a discharging operation (`File.close`, `Channel.closeSender` / `Channel.closeReceiver`, `Oneshot.send` / `Oneshot.recv`, `ReqChannel.closeSender` / `ReqChannel.closeReceiver`, `Tx.commit` / `Tx.rollback`, or returning it to the caller).

### 4.6 Layered Parallelism & Structured Concurrency
- **Layers 1 & 2 (`core` & `format`) — Deterministic Scoped Fork-Join:**
  - `Par.join : (Unit -> a) -> (Unit -> b) -> (a, b)`
  - `Par.map : &'a Array a -> (&'a a -> b) -> Array b`
  - Read-only `&'a T` borrows are shared across a lazily initialized persistent worker thread pool (up to 8 lanes, deadlock-free inline fallback on nested/contended `Par` calls, clean `atexit` shutdown) with zero `Arc` and zero data races (runtime allocation/FD/sync counters in `runtime/xylem_rt.c` are C11 `_Atomic`). Both operations have purely sequential functional semantics in `Eval` and `HolExport` (`core` modules verify `Par.join` trap-freedom directly in HOL/Isar).
- **Layer 3 (`shell` only) — Structured Concurrency & Linear Channels (Zero `async`/`await` Coloring):**
  - **Scoped tasks (`Scope`, linear):**
    - `Task.scope : (Scope -> (Scope, linear a)) -> linear a` *(joins all spawned workers before returning and before dropping outer borrows)*
    - `Task.scopeWith : linear env -> (Scope -> linear env -> (Scope, linear a)) -> linear a` *(passes an explicit linear/affine environment — such as `Console`, `File`, or `CancelTrigger` — into the scope body without linear closure capture)*
    - `Task.spawn : Scope -> linear b -> (linear b -> Unit) -> Scope` *(passes a linear payload explicitly into the worker body, preserving the single `->` function arrow with no linear closure capture)*
    - **Scoped borrow safety:** ownership checking enforces a `Task.scope` / `Task.scopeWith` barrier forbidding spawned closures (and calls passing `Scope` into helpers) from capturing borrows of `scopeWith`'s moved-in `env`, locals declared inside the scope, or owned locals/by-value parameters inside a `Scope`-receiving helper, while allowing borrows of values living strictly outside `Task.scope` (and `&'a` parameters) with zero `Arc`.
  - **Cooperative OS-level cancellation (`CancelTrigger`, `CancelToken`, linear opaque handles) & cancellable/timed I/O:**
    - `Cancel.new : Unit -> (CancelTrigger, CancelToken)` *(backed by a lock-free atomic flag + non-blocking `O_CLOEXEC` POSIX self-pipe)*
    - `Cancel.cloneToken : &CancelToken -> CancelToken`
    - `Cancel.trigger : CancelTrigger -> Unit` *(fires cancellation, waking all `poll()` waiters immediately, and discharges the trigger)*
    - `Cancel.closeTrigger : CancelTrigger -> Unit` *(discharges trigger without cancelling)*
    - `Cancel.isCancelled : &CancelToken -> Bool` *(fast atomic load)*
    - `Cancel.closeToken : CancelToken -> Unit` *(frees pipe/object when last handle closes)*
    - `Console.readLineCancel : Console -> &CancelToken -> Int -> (Console, Result IoError String)` *(supports both cooperative cancellation and monotonic timeout; `timeout_ms < 0` waits indefinitely until line/EOF/cancel, `>= 0` enforces millisecond deadline; returns `Err TimedOut` / `Err Cancelled`)*
    - `Process.runCancel : &String -> &Array String -> &CancelToken -> Int -> Result IoError (Int, String, String)` *(isolates child in its own process group via `setpgid(0, 0)`, polls stdout/stderr + cancel pipe with optional millisecond timeout, and sends `SIGTERM`/`SIGKILL` to the full process group + reaps cleanly on timeout or cancel)*
    - `Process.runBytes : &String -> &Array String -> &String -> &Array (String, String) -> &Array Byte -> &CancelToken -> Int -> Result IoError (Int, Array Byte, Array Byte)` *(full batch runner supporting `cwd`, async-signal-safe `env` overrides, multiplexed non-blocking `stdin` bytes, raw binary non-UTF-8 stdout/stderr, process-group isolation, timeout, and `CancelToken`)*
    - **Interactive two-way piped subprocesses (`Child`, linear opaque handle):**
      - `Process.spawn : &String -> &Array String -> &String -> &Array (String, String) -> Result IoError Child` *(creates `O_CLOEXEC` stdin/stdout/stderr pipes, isolates child in its own process group, applies `cwd` + `env` overrides, and reports `exec`/`chdir` errors immediately)*
      - `Process.writeStdin : &Child -> &Array Byte -> Result IoError Int` and `Process.closeStdin : &Child -> Unit`
      - `Process.readStdout` / `Process.readStderr : &Child -> Int -> &CancelToken -> Int -> Result IoError (Array Byte)` *(independent per-pipe mutexes allow concurrent stdout/stderr reads and stdin writes across `Task.spawn` workers; returns empty `Array Byte` on EOF)*
      - `Process.kill : &Child -> Result IoError Unit` *(sends `SIGKILL` to `-pid` under `state_mu` only while unreaped, preventing PID-reuse races)*
      - `Process.waitCancel : &Child -> &CancelToken -> Int -> Result IoError Int` *(waits without killing on timeout/cancel, caching exit code once reaped)*
      - `Process.close : Child -> Int` *(infallible linear destructor compatible with `defer Process.close ch`; closes pipes, kills & reaps if still running, frees handle, returns exit code)*
  - **Split linear MPSC channels (`Sender a`, `Receiver a`):**
    - `Channel.new : Unit -> (Sender a, Receiver a)`
    - `Channel.cloneSender : &Sender a -> Sender a`
    - `Channel.send : Sender a -> a -> (Sender a, Bool)` *(moves `a` zero-copy; returns `False` and drops `a` cleanly if receiver already closed)*
    - `Channel.closeSender : Sender a -> Unit`
    - `Channel.recv : Receiver a -> (Receiver a, Maybe a)` *(blocks until an item arrives or all senders close)*
    - `Channel.tryRecv : Receiver a -> (Receiver a, TryRecv a)` *(non-blocking 3-way poll: `TryOk a | TryEmpty | TryClosed`)*
    - `Channel.recvTimeout : Receiver a -> Int -> (Receiver a, RecvTimeout a)` *(monotonic millisecond wait: `RecvOk a | RecvTimedOut | RecvClosed`)*
    - `Channel.select2 : Receiver a -> Receiver b -> (Receiver a, Receiver b, Select2 a b)` *(fair 2-channel wait exploiting linear single-receiver MPSC for zero-allocation waiter registration: `SelectFirst a | SelectSecond b | SelectFirstClosed | SelectSecondClosed | SelectBothClosed | SelectTimedOut`)*
    - `Channel.select2Timeout : Receiver a -> Receiver b -> Int -> (Receiver a, Receiver b, Select2 a b)` *(2-channel select with monotonic millisecond timeout)*
    - `Channel.closeReceiver : Receiver a -> Unit` *(drains and drops any unread queued elements)*
  - **Linear one-shot reply channels (`Reply a`, `Awaiter a`):**
    - `Oneshot.new : Unit -> (Reply a, Awaiter a)`
    - `Oneshot.send : Reply a -> a -> Unit` *(linearly guarantees every reply is sent exactly once)*
    - `Oneshot.recv : Awaiter a -> a`
  - **Request-reply channels (`ReqSender req resp`, `ReqReceiver req resp`, single-owner actor pattern):**
    - `ReqChannel.new : Unit -> (ReqSender req resp, ReqReceiver req resp)`
    - `ReqChannel.cloneSender : &ReqSender req resp -> ReqSender req resp`
    - `ReqChannel.call : ReqSender req resp -> req -> (ReqSender req resp, Maybe resp)` *(returns `Nothing` cleanly if the actor closes before replying)*
    - `ReqChannel.closeSender : ReqSender req resp -> Unit`
    - `ReqChannel.accept : ReqReceiver req resp -> (ReqReceiver req resp, Maybe (req, Reply resp))` *(delivers a linear `Reply resp` token the actor must discharge)*
    - `ReqChannel.acceptTimeout : ReqReceiver req resp -> Int -> (ReqReceiver req resp, RecvTimeout (req, Reply resp))` *(monotonic millisecond timeout; `RecvTimeout (req, Reply resp)` stays linear so `Reply resp` cannot be dropped)*
    - `ReqChannel.closeReceiver : ReqReceiver req resp -> Unit`

---

## 5. 4-Layer Architecture, Totality, & Safety Semantics

### 5.1 Compiler-Enforced Module Layers

Layers 1 (`core`) and 2 (`format`, renamed from `pure` in Stage 8) share the **exact same pure, total executable language**; the distinction is the **audit surface**:

| Layer | Header | Allowed Imports | Purity / Totality | Runtime Traps | Linear IO / `partial` | `foreign` FFI | Verification / Audit |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1. `core`** | `core module` | `core` | Pure, total | Loud trap at runtime; opt-in HOL trap VCs (`no_traps_in_core`) | No | No | Separate Isar-HOL behavioral theorems + opt-in project-wide trap-freedom proofs |
| **2. `format`** | `format module` | `core`, `format` | Pure, total | Loud trap at runtime | No | No | Tautological/presentation logic: code review + snapshot/diff tests + optional lightweight proofs |
| **3. `shell`** | `shell module` | `core`, `format`, `shell`, `ffi` | Effectful via linear tokens; `partial` allowed | Loud trap at runtime | Yes | No | Line-by-line IO/TOCTOU/domain-leak audit |
| **4. `ffi`** | `ffi module` | *(none — strict leaf)* | Unsafe C/OS boundary | Trapping / validated at boundary | No | **Yes** | Adversarial line-by-line audit + sanitizers + diff tests |

- Cycles in the module import graph are rejected at compile time.
- **FFI boundary contract (`ffi` layer):**
  - Only primitive C-safe types (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Bool`, `Char`, `Float`, `Float32`, flat C-layout all-primitive `record`s, `&String`), plus **(Stage 6)** symmetric zero-copy decoupled buffer views, cross `foreign` declarations. Returned `Float`/`Float32` values are checked finite and returned `Char` values are checked as valid Unicode scalars at the boundary.
  - **Symmetric decoupled FFI buffer views *(Stage 6)*:** `&Array T`, `Slice 'a T`, `StrSlice 'a` (read-only Xylem → C) and uniquely owned affine `Array T` (zero-copy in-place C → Xylem fill, returning ownership to Xylem) lower to a **2-field C struct** `typedef struct { [const] T *ptr; int64_t len; } XyView;` (`{ ptr, i64 }` — never exposing internal `XyArray *`, preserving 1-to-1 parameter counts, passing in 2 registers on x86-64/ARM64). Empty arrays substitute a non-null aligned static dummy pointer when `len == 0` so C11 `memcpy`/`memcmp` never hits `NULL` UB; owned `Array Float`/`Array Float32` buffers returned from C are validated finite across all elements.
  - External bytes decoded into `String` (including `File.readAll`, `Console.readLine`, and `String.fromUtf8`) are validated as strict RFC 3629 UTF-8 and return `Result IoError String` (with prelude `data IoError = Eof | InvalidUtf8 Int | NotFound | PermissionDenied | OsError Int | TimedOut | Cancelled`) on malformed input — never silently substituting `U+FFFD`. Callers that explicitly want lossy decoding (e.g., displaying arbitrary subprocess logs) opt in via `String.fromUtf8Lossy : &Array Byte -> String` (WHATWG maximal-subpart `U+FFFD` replacement, pure `core`).

### 5.2 Totality (Layers 1 & 2)
- Every recursive function in `core` and `format` must terminate:
  - Direct structural recursion on a strictly smaller ADT subterm is accepted automatically.
  - Non-structural recursion (and mutual recursion) requires an explicit well-founded `decreases` measure.
  - Measures are compared only on calls within a recursion cycle. One recursive helper can start an independent helper with a larger measure. This does not waive checks on arguments or callee preconditions.
- Functions marked `partial` bypass totality checking and are legal only in `shell`.

### 5.3 Trap Catalog & Opt-In Verification Conditions
The following operations **never** produce undefined behavior or silent sentinel values:
1. Signed/unsigned integer overflow or underflow (`+`, `-`, `*`, signed unary `-`, `Int.minValue / -1`, `Int.minValue % -1`, `Int32.minValue / -1`, `Int32.minValue % -1`)
2. Integer division or modulo by zero
3. Invalid bit shifts or rotates (`n < 0 || n >= bitWidth` — `.invalidShift`)
4. Out-of-bounds `Array` / `Slice` / `StrSlice` indexing, non-UTF-8 string slice boundaries, or invalid/stale/wrong-container handle access (`Arena.get`, `SecondaryMap.set`, `GcArena.get`, `GcArena.set`)
5. `Float`, `Float32`, or `Vec2`/`Vec3`/`Vec4` operations producing `NaN` or `±Inf`
6. Failed explicit assertions (`assert : Bool -> Unit` — traps `.assertionFailed`)
7. Stack or heap exhaustion *(runtime-only resource limit)*

- **Runtime safety everywhere:** conditions 1–6 always trap immediately and cleanly at runtime (defensive trap checks stay enabled in compiled binaries).
- **State-preserving trap recovery stack (Layer 3 `shell` — Implemented):** traps never unwind stacks through live linear resources and never expose half-mutated state, while preventing user data loss across three complementary opt-in layers:
  1. **Fault-isolated pure calls (`Trap.catchPure : &'a env -> (&'a env -> a) -> Result TrapError a`):** callable only from `shell` on statically verified pure (`core`/`format`) callbacks capturing no linear, moved affine, or function-bearing values (and forbidding function-bearing `env`). Runs under a thread-local C recovery trampoline and hash-set allocation tracker (forcing `Par` inline while active): on a trap inside the pure call, all allocations made during the call are freed (zero leaks) and `shell` receives `Err TrapError` with `&'a env` untouched so it can save state, log, or continue.
  2. **Crash-consistent atomic checkpoints (`File.{rename, sync, size, readChunk, chmod, lock, unlock, isDir, stat, seek}`, `FileStat`, `Dir.cwd`, `Env.all`, `Signal.{installInterrupt, wasInterrupted, clearInterrupt}`, `Os.randomBytes`):** durable temp-file + `fsync` + atomic replace, `flock` file locks, byte-chunk & random-access seek reads, stat/permissions/cwd/env inspection, `SIGINT`/`SIGTERM` atomic flags, and OS CSPRNG (`arc4random_buf`/`getrandom`) for normal saves, autosaves, and turn-based loops—surviving `shell`/`ffi` traps, OOM, stack overflow, `SIGKILL`, and power loss.
  3. **Opt-in emergency crash snapshots (`CrashSnapshot`, linear):** `CrashSnapshot.open : &String -> Result IoError CrashSnapshot`, `CrashSnapshot.commit : &CrashSnapshot -> &Array Byte -> Unit`, `CrashSnapshot.close : CrashSnapshot -> Unit`. Zero cost when unused; when opted in, `commit` copies serialized bytes into a lock-free double buffer (pre-allocated paths), and a fatal `xylem_trap` outside `Trap.catchPure` performs a lock-free, allocation-free POSIX `open` → `write` → `close` → atomic `rename` of the last complete buffer before aborting (surviving even OOM traps).
- **Project-wide opt-in trap-freedom proofs:** by default (`[verify] no_traps_in_core = false` in `xylem.toml`), **zero** automatic trap VCs are generated — authors choose contextually which behavioral `theorem`s (and optional `requires` preconditions) to prove in `.hol` files. Setting `[verify] no_traps_in_core = true` in `xylem.toml` enables exhaustive compiler-generated trap-freedom VCs across all `core` modules: routine obligations are proved automatically inside the LCF HOL kernel, and any remaining unproven trap sites fail verification and compilation until manually proved unreachable or guarded in code.

---

## 6. Compiler Pipeline & Core IR

The Xylem compiler is implemented in **Lean 4** (following the same clean layered architecture internally) and compiles via textual LLVM IR (`.ll`) with zero `libLLVM` C++ FFI dependencies.

```text
Source (.xy)
  │
  ▼
1. Lexer & Indentation Tokenizer (off-side virtual tokens)
  ▼
2. Parser → Surface AST (with exact source spans)
  ▼
3. Name Resolution & 4-Layer Import/Construct Checker
  ▼
4. HM Type Checker & Constraint Solver (Eq, linear kinds, signature checks)
  ▼
5. Exhaustiveness Checker (Maranget for case; otherwise-check for guards)
  ▼
6. Ownership, Read-Only Lifetime (&'a), & Linearity Checker
  ▼
7. Totality Checker (structural / decreases for Layers 1 & 2)
  ├──► If sibling proofs or strict mode: HOL export → VC generation → HOL/Isar check
  ▼
8. Desugaring & Lifetime Erasure → Typed Core IR (ANF)
  ▼
9. Whole-Program Monomorphization (rejects polymorphic recursion)
  ▼
10. Drop Insertion & In-Place Reuse Lowering → Low IR
  ▼
11. Textual LLVM IR (.ll) Emitter
  ▼
12. `opt -passes=verify` → `clang` (+ minimal C/OS runtime shim) → Native Binary
```

### Compiler Verification & Internal Layering (Lean 4)
The Xylem compiler dogfoods its own 4-layer + separate-proof-file architecture inside Lean 4:
- **`Xylem/Core/` (Layer 1):** Pure, total executable compiler core (lexer, parser, 4-layer module graph, Maranget, HM typechecker, ownership/lifetime/linearity checker, totality checker, HOL/Isar kernel, Core IR, lowering, drop insertion, reference interpreter). Zero `sorry`, `admit`, `axiom`, `partial`, `unsafe`, `IO`, `panic!`, `unreachable!`, `@[extern]`.
- **`Xylem/Pure/` (Layer 2):** Pure, total formatting and textual LLVM IR emission (`Diag`, `Fmt`, `LlvmEmit`). Same purity/totality bans.
- **`Xylem/Shell/` (Layer 3):** Thin CLI & `opt`/`clang` orchestration (`IO`, `partial` permitted; zero `unsafe`/`@[extern]`).
- **`Xylem/Ffi/` (Layer 4):** Strict leaf for any Lean C FFI stubs (zero `Xylem.*` imports).
- **`Xylem/Proofs/{Core,Pure}/` (Separate Proof Tree):** CompCert-style **extrinsic** Lean 4 proofs over `Xylem/Core/` (and optional structural/safety proofs over `Xylem/Pure/`). Enforced by `scripts/verify_layers.sh` to contain zero `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`IO` and to never be imported by executable layers.
- **Proof style:** Extrinsic proofs by default (keeping executable ASTs/IRs plain and non-indexed); intrinsic invariants are permitted situationally where they cleanly prevent invalid states without dependent-type transport friction (e.g., LCF-style opaque `Thm` constructors in the HOL kernel and Lean's required termination obligations).
- **Explicit TCB:** Lean 4 kernel, `LlvmEmit` → `opt`/`clang`, and `runtime/xylem_rt.c` (validated via differential testing against `Xylem.Core.Eval`, `opt -passes=verify`, `ASan+UBSan`, and deterministic heap/FD leak checks).

### Core IR & Backend Engineering Invariants
- **Explicitly typed ANF Core IR:** every subexpression has a concrete type; `|>`, nested record updates, and `deriving` are fully desugared; lifetimes are erased.
- **Exhaustive compiler passes:** every Lean 4 IR traversal matches all AST/IR constructors explicitly (no catch-all `_ =>` wildcards that can silently drop new constructs).
- **LLVM IR codegen targets:**
  - Hardware overflow intrinsics (`llvm.sadd.with.overflow.i64`, etc.) branching directly to `@xylem_trap` on overflow.
  - Explicit finiteness check (`llvm.is.fpclass` / NaN+Inf check) branching to `@xylem_trap` on `Float` operations.
  - `noalias` metadata on uniquely owned affine pointers and non-escaping read-only borrows.
  - Tail-call emission (`tail` / `musttail` where ABI permits) for self-recursive loops.
- **Validation & testing:** generated `.ll` is always verified by `opt -passes=verify`; C/OS runtime shim and compiled binaries are tested under both `-O3` and ASan+UBSan, plus differential testing against an independent Lean 4 Core IR reference interpreter.

---

## 7. Formal Verification (HOL & Isar), Project Workflow, & CLI

- **Separate proof files:** Specifications and proofs live in sibling Isar-style `.hol` files beside `core` (and optionally `format`) modules. Executable Xylem stays strictly Hindley–Milner.
- **Built-in LCF-style HOL kernel (`Xylem/Core/HolKernel.lean`):** implemented directly in Lean 4 with an opaque `Thm` type (private `Thm.mk`, no external Isabelle bridge) so HOL semantics match Xylem natively:
  - Complete primitive HOL rules: `assume`, `refl`, `sym`, `trans`, `mp`, `impIntro`, `eqMp`, `truthIntro`, `exFalso`, `conjIntro`/`conjLeft`/`conjRight`, `disjIntroLeft`/`disjIntroRight`/`disjElim`, `byCases`, `forallIntro`/`forallElim`, `existsIntro`/`existsElim` (eigenvariable escape check), `funExt`, `propExt`, `typeInst`, `defUnfold`, `beta`, `iteTrue`/`iteFalse`, `matchReduce`, `rewriteTerm`, `adtInduction` (strict positivity + inhabitedness), `intInduction` (strong well-founded integer induction over `n >= base`), direct `ctorDistinct`/`ctorInjective`, and `arithDecide`.
  - Mathematical `Int` with explicit runtime bounds and trap preconditions (no silent `1 div 0 = 0`) and sound Euclidean `ediv`/`emod` arithmetic bounds (constant & symbolic positive divisors), finite-only `Float` axioms, native valid-UTF-8 `String` model, and core `Array` axioms (`arrLenNonneg`, `arrLenSet`, `arrGetSet`, `arrLenPush`, `arrGetPush`, `arrLenReplicate`, `arrGetReplicate`, `arrLenSwap`, `arrGetSwap`) proven faithful to `Xylem/Core/Eval.lean`.
  - **Finite array rules:** `arrLenLiteral` and `arrGetLiteral` describe structural literals (only in-range reads); `arrExt` requires equal lengths and agreement at every index in that range. `arrPopNonempty` requires a positive length and provides an existential witness for the shortened array, its length, agreement of all reads strictly inside that prefix and the returned last element. `arrPopPush` recovers the exact original array and pushed value. `arrLenAppend` adds the two lengths; `arrGetAppend` requires an in-bounds index and subtracts the left length when reading the right array. See the [Lean interpreter fidelity proofs](Xylem/Proofs/Core/HolKernel.lean).
  - For a known positive integer divisor `d` and Euclidean quotient `q = a / d`, `arith` uses `d * q <= a` and `a <= d * q + d - 1` even for a symbolic dividend. It also uses `a = d * q + a % d`, including for negative `a`. Bounds propagate through affine combinations and nested divisions, e.g. to bound hours in a signed Unix timestamp. The quotient–remainder equality requires a proved, fixed positive `d`; it is not assumed for unknown or zero divisors.
  - **Numbers and vectors in proofs (`Xylem/Core/HolNumbers.lean`):** operators and literals (`e.hp - 5i32`, `p.at.x + 1.5f32`) mean what they mean in a program.
    - **Runtime inputs vs. mathematical variables.** In generated checks, `Int` and `Byte` fields of a visible record parameter carry machine bounds, and `Float` and `Float32` fields are finite. This includes nested projections, instantiated generic records and lambda parameters. Only recognized paths rooted at inputs get these facts, not arbitrary computed results. A theorem quantifying `s : State` still needs `inI64 s.count` when it relies on this property of a mathematical `Int` field.
    - **Box transparency.** In `.hol`, `Box a` denotes the same value type as `a`. `Box.new`, `Box.get` and `Box.unbox` on one value are identities in proofs. This makes no statement about allocation or ownership.
    - `Byte`, `Int32`, `UInt32`, and `UInt64` are the integers of their range, and arithmetic is exact when the result fits. `Int32.toInt x` and `UInt64.value x` give the value (`UInt64.toInt` is the program's function, which returns a `Maybe`); `Int32.ofInt n` is the `Int32` with value `n`, and says nothing if `n` does not fit. `arith` knows the range of every value, so most overflow and division checks are proved without help.
    - **Fixed-width bit equality.** `grind` can compare all output bits of `bitAnd`, `bitOr`, `shl`, `lshr`, wrapping conversions, unsigned widening and same-width signed/unsigned reinterpretation. Shift amounts must be in-range literals for this rule. Bits above a truncated width do not survive a later right shift. `Int32.toInt` is not zero extension. Opaque mathematical `Int` inputs need `inI64` evidence; fixed-width types already have bounded representations. An unsuccessful comparison proves nothing. [Kernel model and interpreter checks](Xylem/Proofs/Core/BitWires.lean).
    - `Vec2`, `Vec3`, and `Vec4` are records of `Float32` components: `v.x`, `Vec2.new a b`, and `induction v` with `case Vec2 (x : Float32) (y : Float32) =>`. `simp [Vec2.add]` unfolds a vector operation into operations on components.
    - For `Float` and `Float32`, `arith` reasons about the order of **finite** values separately at each precision. An arbitrary HOL expression need not be finite: provide `isFinite` evidence, or establish it using the primitive rules. `Float.min` and `Float.max` (also `Float32.min` and `Float32.max`) unfold to selection by comparison, taking the first argument on ties. Strict checks require both evaluated operands to be finite.
    - For finite `x` and a finite literal `c` in the target precision, `x * c` is finite when `abs c <= 1`, and `x / c` when `abs c >= 1`. `arith` also propagates conservative magnitude bounds through addition, subtraction, multiplication, division by a nonzero literal, negation, absolute value and rounding. For a finite argument, `sin` and `cos` at either precision are modeled as finite with magnitude at most one (a runtime library assumption, not an exact trigonometric identity). Two-sided literal bounds can come from guard branches or checked library theorems. An upper bound on `Float.abs x` or `Float32.abs x` also supplies both sides for finite `x`. A tighter magnitude bound can discharge a looser one. Comparisons of literals respect target precision and equal signed zeros. This does not treat rounded operations as real arithmetic: `isFinite (a + b)` does not follow from finiteness alone. [Example](README.md#scaling-a-clamped-value), [model and limits](ROADMAP.md#bounded-floating-point-arithmetic-round-12).
    - A `core` module cannot be verified under the name of a built-in (`String`, `Int32`), because proofs could not tell their functions apart.
- **Structured Isar proofs & trusted LCF tactics (`Xylem/Core/Isar.lean`):**
  - Ergonomic `.hol` syntax including record dot-projection (`a.balance`, nested `w.hero.hp`, nullary constants `defaultWorld.hero.hp`, and parenthesized `(applyTx a tx).balance`) lowering directly to single-constructor `match` expressions.
  - **Unit and constructor terms:** `()` denotes the value of `Unit`, including in `f ()`. A constructor must be saturated. If the payloads do not determine every type argument, annotate the whole construction, e.g. `(Nothing : Maybe a)`, `(Ok x : Result e a)`, `(Err err : Result e a)`. The registered datatype, type arity and field types must agree. This is not a cast or general expression ascription. The proof printer preserves polymorphic constructor types and prints the arguments of an application together for type inference.
  - **Guarded terms:** write `(case | x < 0 -> -x | otherwise -> x)` in a formula. Multiple arms and nesting are allowed, with the same final `otherwise` rule as `.xy`. An unparenthesized `->` in a guard head separates it from its result; write `(p -> q)` for implication inside a condition. Parenthesize the entire `case` when using it as an operand. The parser builds nested HOL `ite` terms and the goal printer uses guards. The old `if … then … else …` term is rejected. Logical connectives and equality still use HOL notation. No new kernel rule is involved.
  - **Proof steps are distinct from terms.** `cases`, `cases_or` and `induction` keep their `case Constructor =>` branches. Do not add bars or replace `=>` with `->` in those steps.
  - Structured steps: `fix`, `assume`, `have`, `unfold`, `rewrite [...]`, `obtain (x : T) where h : P from hEx`, `cases` (`case True =>` / `case False =>`), `cases_or h` (`case Left hL =>` / `case Right hR =>`), `induction` (`case Ctor (x : T) ... =>`, also on a variable that an earlier `case` introduced), `induct_int n >= base with ih =>`, and `show`.
  - Offline LCF tactics (built strictly on top of opaque `Thm.*` rules): `arith`, `refl`, `assumption`, `exact`, `rewrite [...]`, `simp [...]` (definitions + proved theorems + `Array` axioms), `auto [...]`, `grind [...]` (bounded E-matching, context unpacking, `Array` reduction, automatic `ite` case splitting in goals and constructor equalities in the context, a final bidirectional rewrite with local equations after simplification, `funExt`/`propExt`), and `blast [...]` (classical natural-deduction/tableau prover over `grind`).
  - **Loop proofs:** for `forall (n : Int). base <= n -> P n`, `induct_int n >= base with ih =>` provides the lower bound and the hypothesis for every `k` with `base <= k /\ k < n`. Put changing arguments inside `P` so they stay universally quantified. The [one-step path of `grind`](Xylem/Core/HolSteps.lean) unfolds the chosen loop once, specializes hypotheses and lemmas at the new arguments and proves their guards, including index bounds. For bounded predicates, `grind` can prove both directions of a Boolean equality, specialize observations at relevant indices and use a counterexample to rule out a universal claim. Array equality can be reduced to equal lengths and in-bounds reads. `grind` can use `Array.append` length and guarded index equations, cancel a `pop` of a `push`, and re-establish quantified comparison invariants. `Ord.compare x y` denotes an opaque, type-indexed comparator; the proof language assumes no order laws for it. These tactics produce kernel proofs, not induction axioms about individual loops. [Example](README.md#proving-a-loop-property).
  - **String terms:** HOL uses one `String` value for an owned string or a `StrSlice` view. `String.length` counts UTF-8 bytes. `String.slice s i j` denotes the bytes in `[i, j)` when `0 <= i`, `i <= j`, `j <= String.length s`, `String.isBoundary s i` and `String.isBoundary s j`. Under these hypotheses `StrSlice.trySub s i j = Just (String.slice s i j)` and adjacent ranges reassemble with `String.append`. No slice value is specified outside that domain. The endpoints are boundaries; an empty byte match alone is not a boundary witness. A nonempty whole-string hit and a successful `StrSlice.charAt s i = Just c` establish both boundaries. The width of `c` is `String.length (String.pushChar "" c)` (1–4 bytes). These are [proof rules](Xylem/Core/HolStrings.lean), not unchecked executable operations.
  - **Tuple terms:** write `(x, y)` or `(x, y, z)` just as in `.xy`. Element types are inferred. In particular, `Array.replace xs i x` in a program exports as `(Array.set xs i x, Array.get xs i)` on the **original** array; strict verification still checks the index.
  - **Array terms:** `([] : Array Byte)` is the typed empty array; the element type is required. In proofs, a `Slice` denotes its visible elements as an `Array`, indexed from zero.
  - **Byte observations:** `.hol` literals `0u8` through `255u8` have type `Byte`. Arithmetic can use `0 <= Byte.toInt b /\ Byte.toInt b <= 255` for any term of type `Byte`, including an array or slice read. `Byte.fromInt` returns `Nothing` outside this interval. For example, `grind` proves `Byte.toInt (x + 0u8) = Byte.toInt x`; replacing zero with one requires a bound on `x` for the corresponding exact sum. This does not discharge the read’s own bounds check. Literal lengths and reads use UTF-8 bytes, not character indices. An in-bounds byte equal to an ASCII literal (`0u8`–`127u8`) witnesses boundaries on both sides; an arbitrary byte does not. A valid slice has byte length `j - i`, and its byte `k` agrees with the original byte `i + k` for `0 <= k < j - i`. Executable `StrSlice.sub` and `String.slice` have the same HOL range semantics; their trapping preconditions still need to be checked in strict mode.
  - **Range summaries:** strict checking may discharge an outstanding obligation from already verified local or imported result laws (e.g. bounds and boundary witnesses for a successful search). Only a closed kernel derivation of the obligation counts. A summary is not a new caller precondition. Hammer retries this check after reconstructing earlier theorems and replays the complete edited module before reporting success.
- **Proof discovery (`xylem hammer`), separate from verification:**
  - The driver searches for `by hammer` goals and outstanding strict `core` obligations. It first tries native `arith`, `simp`, `grind` and `blast` reconstruction, then retries with a small MePo-style selection of relevant facts, **even when external solvers are installed**. `hammer --list-solvers` reports local versions and paths without loading a project.
  - **Native proof planning** (`Xylem/Pure/HammerPlan.lean`): if one tactic does not suffice, search for an ordinary Isar block. Try introducing variables and assumptions, splitting Boolean variables or disjunctive hypotheses, proving conjuncts with separate `have` steps, using selected theorems (recursively proving their premises), unfolding relevant definitions and performing structural `induction` or strong `induct_int` on a lower-bounded counter. An enumeration is a split with no recursive hypotheses. Constructor fields are instantiated at the subject's type arguments. Only direct recursive fields of that same type receive induction hypotheses. Every branch must succeed. Imported opaque signatures are available to parse generated statements, never to unfold bodies.
  - The planner tries one-line tactics again at each subgoal. Native search is bounded to 10 levels and 64 visited goals **in total per target**, including failed alternatives, within the same wall-clock budget. It need not discover every proof. If time remains after a miss, selected external solvers can try the original goal. No native or external search runs during ordinary verification.
  - `--solvers none` is native only. By default the external portfolio is the installed subset of Z3 and cvc5; `--solvers all` selects all installed adapters, and `--solvers name,...` requires the named adapters. The Layer 2 exporters feed SMT-LIB2 to `z3`, `cvc5`, `alt-ergo` and `veriT`, typed TPTP to `vampire` and `zipperposition`, and an untyped FOF abstraction with uninterpreted arithmetic to `eprover` and `spass`. An adapter need not support every formula. No goals are sent to a remote service.
  - **SMT instances:** selected definitions are specialized at the call types in the query, including their preconditions. The exporter follows up to three dependency hops and emits at most 128 instances; further calls are left uninterpreted. Different instances have distinct symbols but map back to the original premise name. A callback is an opaque value with a typed application operator, not a general higher-order solver encoding.
  - `--timeout N` sets one search budget per goal in positive whole seconds (default 3), shared by native search, external workers, model queries and reconstruction. It is not a fresh allowance per solver. Project loading and whole-file verification are separate. `--jobs N` bounds concurrent external processes (1–8, default 3). The driver uses private temporary files, processes completed jobs as they arrive, and cancels unneeded process groups on a checked answer or deadline. An over-budget native tactic stops the command.
  - **No external solver in the trusted computing base.** A refutation only suggests premises. Xylem must reconstruct an independent kernel proof, either directly or in each branch of a single outer datatype split (at most eight constructors). That split uses only the returned premise names, not a second full planner search. The driver greedily removes unnecessary facts from reconstructed tactics. Each suggested tactic or structured proof is parsed and checked against the original goal and available hypotheses. A block replaces the complete `by hammer`; within an existing block a terminal placeholder takes steps instead. A structured `discharge_all` result is written as individual `obligation` declarations. A replayed, closed `theorem ... by hammer` can supply a lemma for later goals in the same file. Nested steps and obligations do not become batch lemmas. The driver then replays the complete file with its proposed edits in memory using the normal verifier. Verified interfaces flow to later modules. No suggestions for a file are printed unless that file replays. Search does not edit files or guarantee the shortest proof. Compilation and `verify` reject remaining `by hammer` placeholders, even in a vacuous `discharge_all`.
  - On `sat`, Z3 and cvc5 can supply scalar `Int` and `Bool` assignments via `get-value`. A **validated counterexample** requires a closed kernel proof of the instantiated local assumptions, exposed antecedents and negated conclusion of the original HOL goal. A complete but unvalidated assignment is a **candidate** only. This is not a claim that the inputs are reachable at runtime. An incomplete or timed-out model query isn't a witness. Counterexamples, uncertified refutations, timeouts, inconclusive searches and failed file replay all return nonzero.
- **Modular multi-module composition & workflow *(Stage 8)*:**
  - **Optional to write, mandatory to check:** `check`, `build`, `run`, `eval`, `emit-ll` and `test` check the sibling `.hol` files of the loaded `.xy` modules, including imports, before lowering or execution. A malformed, mismatched or unproved declaration is an error. Test filters never suppress this check. Only the loaded module graph is in scope; deleting a theorem removes the claim. `verify` runs the same project verification without lowering. The single-module `verify --proof` override is for explicit proof work, not a build option. `fmt`, `export-hol` and `hammer` remain usable to work on incomplete proofs.
  - **In-process checking:** `xylem check --session` checks immediately and once per line of stdin. Every snapshot must match a fresh `check`, including the selected proof files, layer and strictness policy, the ordered inputs from upstream interfaces and final lowering checks. `--timings` reports per-stage costs and reuse on stderr. No persisted cache is evidence of a theorem.
    - Both fresh and repeated checks select imported proof inputs in order. Retain qualified names from the proof lexer (including failed lookups and candidate bases of field projections), potential automatic rules and implicit vector definitions for safety checking. On lexer failure retain the full environment. Retain whole selected equations and opaque signatures separately. An executable call is not itself an unfolding. Always compare exported function identities, contracts, container identities and trap verdicts. Search for new proofs is not restricted to the old proof's references.
  - **Strictness is independent of behavioral proofs:** `[verify] no_traps_in_core = false` (default) needs no behavioral theorems and adds no automatic trap VCs. A graph with no sibling proofs skips HOL during ordinary compilation. Declared `requires` contracts still bind callers, including modules without proof files. With `true`, compilation also requires all project `core` trap checks and the relevant library guarantees. This is not a requirement to specify every function's behavior. Runtime checks are retained in both modes.
  - In automatic strict mode a theorem may need a recursive definition before the final obligation pass. If there is no `discharge_all`, independently provable implicit `decreases` checks are tried with `arith` first, in verification and discovery. Explicitly named obligations retain their order. Unproved recursive definitions and their callers stay hidden. A plain self loop with a `traps_unless` condition may unfold in proofs without that condition if all recursive decreases are separately proved from the branch hypotheses alone. This never waives a call-site obligation or removes a `requires` guard.
  - **Equations need evidence of termination.** Structural recursion uses the frontend check. A `decreases` annotation by itself never licenses unfolding. When termination obligations are optional the checker tries closed arithmetic proofs of the recursive steps, then the first `discharge_all` tactic with pending equations, their callers and later local facts unavailable. A `traps_unless` domain may be retried as an explicit hypothesis on the equation, without imposing a relaxed-mode call-site obligation. Failure leaves signatures usable but withholds the unresolved equations and their transitive local callers from verification, Hammer and imports. Strict project `core` obligations remain mandatory. Logical descent must hold on mathematical inputs under the equation's domain and path conditions, not merely on representable inputs; machine bounds are still used for runtime safety checks.
  - **Bottom-up Verified Interfaces:** `xylem verify` checks modules in topological DAG order, exporting proved `theorem`s, `requires` preconditions, and exposed definitions across module boundaries while respecting opaque exports.
  - **Nominal identity:** `Left.Flag` and `Right.Flag` are distinct in HOL even if their constructor labels coincide. An unambiguous short type name is resolved in the module's proof context; explicit type qualifications denote the defining module, not an import alias. Qualifying a type never makes private constructors available. A public `requires` or `traps_unless` must use public vocabulary; private helpers and hidden constructors in such a contract are errors, not permission to omit a caller condition. Private laws remain local. Qualification cannot capture a pre-existing target constant; it never renames a lexical binder. Specialization is simultaneous on all type annotations, including quantifiers and pattern binders. A lifted loop is private; its presence does not suppress unrelated exported theorems.
  - **Dependencies of a check:** a proof can refer to a qualified theorem of an earlier verified module even without a direct executable import. Checking keeps names mentioned by the proof (including potential lookups that previously found nothing). Strict core checks and library safety analysis also keep every possible automatic range or result summary. Definitions, signatures, contracts, container makers, trap status and interface order remain inputs. Discovery sees the full set of earlier facts; its final proof is checked normally.
  - **Generic functions in proofs:** a proof can unfold a generic function at any type, and a theorem or `requires` condition stated with type variables (`requires at (xs : Array item) (i : Int) : ...`) applies at every type; proof files may name the variables as they like. A concrete parameter or record field can determine result-only type variables of a fully applied function, e.g. `Std.HashMap.new ()` in a `ParsedArgs` value. Actual arguments retain their types. This needs no trusted rule of its own: the equation is proved for arbitrary arguments, generalized, and instantiated with `Thm.typeInst`. To keep that sound, the kernel refuses to unfold a function whose body uses a type its signature does not determine, such as `empty n = Array.length &[] == n` (`Thm.defUnfold_types_determined`).
  - **Containers have identity in proofs:** every new `Arena`, `GcArena`, `SlotMap`, or `CompactSlotMap` gets its own hidden ID at run time, so two calls of `mk () = Arena.new ()` give containers that reject each other's handles. In HOL, a function that creates a container therefore takes a hidden identity, different at each call site, and nothing can be proved about whether two of them are equal; a container bound once and used twice is still one container. The consequences:
    - A proof may only mention such a function with all its arguments, and each mention stands for a separate call. A proved theorem holds for every identity, so it applies to other calls of the same function.
    - When a function that creates containers is passed to a call (`Array.map &xs (\x -> build x)`), the result of that call is an unknown value in proofs. Storing such a function in a variable or record is not supported by `xylem verify`.
    - The interpreter (`xylem eval`) starts each run with fresh ID counters. Calls and callbacks pass the counters along, and `GcArena.compact` reserves a new identity before running its callbacks. Copies retain their original identity. Parallel callbacks run in a deterministic order in the interpreter; native allocation order can differ.
  - **Strict `requires` enforcement:** any call to a `requires`-guarded function must prove its precondition in HOL; unverified `format`/`shell` callers may only call precondition-free `core` entry points (enforced during verification and compilation).
  - **Conditions that only guard against traps (`traps_unless`):** `traps_unless abs (x : Int) : i64Min < x` gives a sufficient condition for avoiding a trap. Outside the condition execution may trap; there is no extra runtime check of the formula. It binds only `core` callers under `no_traps_in_core = true`; `format` and `shell` code may call the function freely. Use `requires` when a broken condition would give a wrong answer. A condition is checked against the function itself and against every call that relies on it, so a wrong one only leaves the function unproven.
  - **Library code under `no_traps_in_core = true`:** library functions are judged one by one, and `core` code may only call the ones that are proven never to trap.
    - Proven: allowed. Proven under a `traps_unless` condition: the caller has to prove the condition.
    - Not proven yet: a compile-time error that names the function and the check, for example a `float_finite` check in `Std.Math.mat4Perspective`. `verifyModuleWithInterface_rejects_unproven_import` proves that such a call is always rejected.
    - `format` and `shell` code may call any library function; its traps are caught at run time as before.
    - Only library modules that the project's `core` modules reach are judged.
    - Library modules have proof files too. `std/Std/Array.hol` states why each private loop stays inside its array, including the heap prefix used by `sort` and `sortBy`. [`std/Std/Int.hol`](std/Std/Int.hol) holds the condition on `Int.abs`, so a strict caller has to rule out `Int.minValue` first, for example with `case | x > Int.minValue -> Int.abs x | otherwise -> 0`.
    - `Std.Int` also exports behavioral theorems. For example, `Std.Int.clamp_spec` characterizes `clamp x lo hi` as `min (max x lo) hi` for `lo <= hi`; it makes no promise for reversed endpoints. `Std.Int.saturatingAdd_spec` and `Std.Int.saturatingSub_spec` compare the implementation on representable inputs to clamping the mathematical sum or difference. These are checked independently of strict mode and are available to [client proofs](README.md#reusing-a-library-theorem).
    - [`Std.Array`](std/Std/Array.hol) exports length and index laws for `map`, `mapIndexed` and `reverse`, map identity and composition, and reverse involution. `contains_none` characterizes absence by all in-bounds reads. `filter_empty` and `filter_push` specify exactly the matching subsequence, preserving order and multiplicity. `sort` and `sortBy` preserve length and every swap-invariant observation (permutation) without requiring order laws. Their sortedness theorems require totality and transitivity of `x ≤ y` defined by `~(cmp x y = GT)`, also for `Ord.compare`. They cover all in-bounds pairs `i < j`, not stability among ties. Private loop laws stay local. [Client example](README.md#using-array-laws-without-unfolding-a-loop).
    - [`Std.String`](std/Std/String.hol) specifies exact prefix and suffix matching and substring search on UTF-8 **bytes** for owned strings and slices. `indexOf` and `find` choose the least matching offset, `lastIndexOf` the greatest. For an empty needle these are zero and the haystack's byte length. `contains` agrees with the presence of a result. `parseInt` and `parseIntSlice` accept an optional ASCII `+` or `-` followed by one or more ASCII digits, with no trailing input or whitespace and a mathematical value in `[−2^63, 2^63−1]`. Leading zeros are allowed. [Proofs and limits](ROADMAP.md#string-benchmark).
    - `String.stripPrefix` and `String.stripSuffix` (and the slice variants) remove exactly one matching prefix or suffix, returning `Nothing` on mismatch. A successful removal is reversible by concatenation in the original order. `String.replace` consumes the first remaining match from left to right, skipping the whole needle and never searching newly inserted text. An empty needle is a no-op.
    - [`StrSlice.split`](std/Std/StrSlice.hol), `String.split` and `String.splitOwned` split on one Unicode scalar. Empty input yields one empty segment; leading, adjacent and trailing separators preserve empty segments. `String.join` and `String.joinSlices` return `""` for an empty array and otherwise put one separator between successive elements. Joining a split with the original delimiter always reconstructs the input. The converse does not hold for arbitrary arrays. [Client proofs](README.md#splitting-and-putting-a-string-back-together).
    - [`Std.Bytes`](std/Std/Bytes.hol) compares and searches arbitrary bytes, without UTF-8 assumptions. The first occurrence of the empty needle is at offset zero. Integer layout and read-after-write laws cover both byte orders; U16 keeps the low 16 bits. A negative offset or incomplete field returns `Nothing`. Floating readers apply the finite-only `fromBits` decoder to the unsigned word. Hex output is lowercase, two digits per byte; input accepts exactly even-length ASCII hex in either case, including the empty string. [Checked equations and Lean consequences](ROADMAP.md#bytes-benchmark).
    - [`Std.Base64`](std/Std/Base64.hol) uses the standard padded or URL-safe alphabet. `encodeUrl` omits padding; `decodeUrl` accepts either canonical padding or its omission. Neither decoder accepts nonzero unused bits (`Zg==` succeeds, `Zh==` fails). [Length, round-trip and acceptance proofs](ROADMAP.md#base64-benchmark).
    - [`Std.Uuid`](std/Std/Uuid.hol) formats 16 bytes as lowercase hex with hyphens in `8-4-4-4-12` groups. `toBytes` and `isValid` check this syntax case-insensitively, not the UUID version. `fromRandomBytes` sets the version-4 and variant bits, retaining 122 input bits. [Proofs](ROADMAP.md#uuid-benchmark).
    - [`Std.HashMap`](std/Std/HashMap.hol) continues probing through deleted slots. For an existing key, `updateBy` retains the stored key when changing its value. For a missing key it either leaves the map unchanged or inserts the new entry. [Probe and update laws, including limits on resizing and custom equality](ROADMAP.md#hashmap-benchmark).
    - [`Std.Date`](std/Std/Date.hol) uses UTC with proleptic Gregorian dates, astronomical year numbering (including year zero) and 86400 seconds per day. `fromUnixMs` and formatting accept the entire signed `Int` range. Strict callers of `toUnixMs` must establish the field ranges in its `traps_unless` and that the mathematical result fits in an `Int`; this does not validate all month/day combinations. [Checked equations and Lean calendar model](ROADMAP.md#date-benchmark).
    - [`Std.Audio`](std/Std/Audio.hol) verifies `decodeWav` on arbitrary byte arrays and `encodeWav` on arbitrary waves. Successful encoding produces exactly 44 header bytes plus two little-endian bytes per interleaved sample. The encoder clamps samples to `[-1,1]` before scaling by 32767. [PCM and RGBA checks](ROADMAP.md#pcm-and-rgba-encoding-round-13). A decoded `Ok w` has 1 or 2 channels and a sample rate in `1..384000` Hz. These bounds follow from the checked result law, **not** the open `Wave` record type. [Strict client](README.md#using-a-decoded-wav-header-safely), [format limits](ROADMAP.md#audio-benchmark-wav-decoding-round-11). `mixInto` touches only the overlap at any signed offset. Strict callers must prove multiplication by gain and addition finite before the clamp, only at overlapping pairs. Returning synthesis calls produce at most 4,410,000 samples; this does not prevent earlier arithmetic traps. [Audio domains](ROADMAP.md#mixer-overlap-and-synthesis-bounds-round-20).
    - [`Std.Math`](std/Std/Math.hol) checks both precisions of `min`, `max` and `clamp`. For ordered endpoints, clamping is monotone, idempotent and equal to `min hi (max lo x)`. `degToRad` accepts every finite `Float32`; `radToDeg` can overflow. `mat4RotateX`, `mat4RotateY` and `mat4RotateZ` are safe at every finite angle, with [checked axis and column laws](ROADMAP.md#rotations-and-numerical-counterexamples-round-14). `colorPackRgba8` is also unconditional. Strict callers of `radToDeg` prove the product finite. `rectContains` and `rectIntersects` need finite edge sums only on the branches reached. `rectInset` checks doubling, position shifts and both subtractions before clamping. [Numerical contracts](ROADMAP.md#checked-angle-and-rectangle-contracts-round-16).
    - The [two `lerp` operations](ROADMAP.md#interpolation-across-extreme-endpoints-round-17) check intermediate finiteness on the executed branch. Interpolate by weighted endpoints when the difference would overflow; extrapolation may still trap. `vec2Normalize`, `vec3Normalize`, `quatNormalize` and `quatFromAxisAngle` are unconditional; large inputs are [scaled before squaring](ROADMAP.md#vectors-and-guarded-division-round-18). This does not make raw vector lengths, products or matrix arithmetic unconditionally safe.
    - [`Std.Sha256`](std/Std/Sha256.hol) hashes bytes or the borrowed UTF-8 view of a string. Both raw digests have exactly 32 bytes; `toHex` agrees with `Std.Bytes.toHex`. Padding uses block-local positions. The standard byte-aligned message domain is fewer than 2^61 bytes; the encoded bit length uses wrapping 64-bit arithmetic. See the [implementation checks](ROADMAP.md#sha-256-benchmark-round-9).
    - [`Std.Rand`](std/Std/Rand.hol) advances once per draw except `nextIntRange` for `hi <= lo`, which returns `(rng, lo)`. The normal integer result lies in `[lo, hi]`; it is not necessarily uniform. Seeded results use the same SplitMix64 transition. [Proofs and limits](ROADMAP.md#rand-benchmark-round-8).
    - [`Std.Image`](std/Std/Image.hol) treats a pixel outside the dimensions or missing any RGBA byte as transparent black on read and unchanged on write. Rectangles are half-open and clipped without overflowing, even on incomplete public records. Packing places red in the low byte. Uncompressed 24-bit BMP decoding supplies opaque alpha; 32-bit BMP preserves it. QOI indexes the initial opaque black when it first appears in a run. [Codec checks and limits](ROADMAP.md#image-benchmark-codecs-round-7).
    - [`Std.Args`](std/Std/Args.hol) separates inline values at the first `=` and keeps the rest, including any further `=`. A declared value option consumes its next argument literally; at the end of the list it becomes a flag. A standalone `--` outside a value position makes all following arguments positional, including further `--` tokens. [Coverage and assumptions](ROADMAP.md#args-benchmark).
    - [`Std.Maybe`](std/Std/Maybe.hol) and [`Std.Result`](std/Std/Result.hol) export polymorphic constructor equations and laws for mapping, chaining, filtering, recovery and conversion. For example, `Std.Maybe.filter_satisfies` says that `filter m p = Just x` implies both `m = Just x` and `p x`. Higher-order laws describe results for mathematical functions in HOL, not callback invocation counts, evaluation costs, or functions that can vary between equal calls. [Client example](README.md#combining-maybe-and-result-laws).
    - `examples/json_cli` is a strict project. Its `Core/Query.hol` supplies bounds for traversal and dotted paths; `std/Std/Json.hol` and `std/Std/String.hol` supply the loop invariants for parsing, stringification, field lookup and joining strings.
    - `examples/log_analyzer` also uses strict mode. `Core/Model.hol` bounds line counts by the cursor. `std/Std/StrSlice.hol`, `std/Std/String.hol` and `std/Std/HashMap.hol` cover trimming, decimal parsing and hash-table operations used by the analyzer. A service whose summed latency exceeds `Int.maxValue` retains its counts and maximum but reports `avg=overflow` rather than averaging a saturated sum.
    - All seven example projects enable strict mode. In `examples/job_broker`, `Core/Protocol.hol` proves that every priority bonus is between 1 and 4 and bounds the receipt cursor. Oversized jobs score zero without overflowing. If a running total overflows in job-ID order, `BrokerSummary.scoreOverflow` stays true, `totalScore` retains the first limit reached, and the report prints `total=overflow` without dropping receipts.
  - **Functions that vary from call to call:** a function that creates a container, reads a clock, or otherwise looks outside the program can answer two equal calls differently, while a proof about `f : a -> b` assumes it cannot. Under `no_traps_in_core = true`, every `core` function that is given functions is therefore checked a second time with nothing assumed about their results. One that passes may be given any function (`Maybe.unwrapOrElse m (\() -> SlotMap.new ())`); one that does not may only be given functions known to be steady.
  - **Project-wide trap VCs (`xylem.toml`):** `[verify] no_traps_in_core = false` (default) generates zero automatic trap VCs so authors prove behavioral theorems contextually; setting `no_traps_in_core = true` enables exhaustive trap-freedom VCs across all `core` modules (auto-proving routine sites inside the HOL kernel and surfacing any remaining unproven sites for manual proof or code guards). It covers the library functions they call too.
- **Project workflow & tooling:**
  - **Core workflow *(Stage 7)*:** minimal `xylem.toml` project manifest, automatic `import Foo.Bar` → `src/Foo/Bar.xy` and built-in `std/` resolution, `xylem test` (discovering and running `test_*` functions), and `xylem hammer` (offline-reconstructed multi-solver proof search & counterexample finding).
  - **`xylem verify --coverage [file.xy ...]`:** use the same project entry, imports, manifest and sibling `.hol` files as `verify` (not the single-module `--proof` override). With `no_traps_in_core = false`, first require ordinary verification to succeed, then preview strict verification without changing the project. Strict-only failures are informational in this mode. With `true`, strict failures remain errors. Coverage reports are diagnostic only; they never authorize a build or supply proofs to `verify`.
    - The **obligation** count is strict `core` obligations discharged / generated, including preconditions, termination, private functions, tests and lifted loops, not behavioral theorems. No obligations means `0/0 (n/a)`, not a claim of safety. Blocked imports and callback restrictions can fail strict verification independently of this count. `format`, `shell` and `ffi` have no trap-coverage denominator.
    - The **public core API** count is strict-compatible / exported source functions, excluding `test_*`, compiler built-ins and private helpers. Conditional functions count as compatible but list their `requires`, `traps_unless` or steady-callback restrictions. Open project obligations are counted individually. API blocker totals instead count the first unresolved check per unproven function, propagated through calls; shared locations are grouped. Unproven does not mean a trap has been demonstrated.
    - **`xylem verify --coverage std`** measures that API across all source `core` modules of the resolved standard library (`XYLEM_STD_DIR`, `./std`, or the compiler's library), independent of the current project. Missing trap proofs do not fail this inventory; source and declared proof errors do. `std` cannot be mixed with project inputs. Neither metric measures test coverage or functional correctness.
    - **`--json`** is supported only with `verify --coverage`. When a report is available, stdout is one JSON object (`version: 1`, `target: "project" | "std"`, `strict` indicating enforcement, `modules`). Each module records `name`, `layer`, `obligations` (total or null), `unresolved`, `failure` (strict verdict diagnostic or null), and `api`. API entries give `name` and `status`: `unconditional`, `conditional` with a rendered `condition`, or `unproven` with a `blocker`. A project can have no unresolved local obligations but a failed import or callback handoff. Preview and strict exit codes are unchanged; errors that prevent a report go to stderr.
  - **`xylem fmt [--check] [file.xy | directory ...]`:** format `.xy` files in place. Directories are recursive; hidden entries, `out` and symlinks are skipped. With no paths, use the nearest manifest's `src` or otherwise the working directory. `--check` lists files that would change, writes nothing, and returns nonzero on differences or errors. The formatter validates the batch before writing, including re-lexing, checking layout tokens and reparsing. It preserves literal spellings, comments and author-chosen line breaks rather than reflowing to a fixed width.
  - **Migration:** only `fmt` accepts the former `case subject of` form. It inserts bars at the arm boundaries, normalizes spacing and case indentation, turns simple two-arm `Bool` matches into guards (using `not` for `False` first), and attaches direct multiline decisions to patterns. It uses the compiler's type information when available; if the module cannot be checked, it still migrates syntax but skips type-directed rewrites. It leaves `&Bool`, compound patterns and subjects with `try` or nested layout structural. Format the whole project before building with the new compiler. `.hol` files are not formatter inputs; replace any old conditional terms with guards as above.

---

## 8. Staged Lean 4 Compiler Milestones

See [ROADMAP.md](ROADMAP.md) for current priorities and acceptance criteria.

- **Milestone 0 — Repo & Lean 4 Scaffolding:**
  - Initialize `git` and Lean 4 Lake project with clean internal layered module boundaries and `verify_layers.sh`.
  - Verify local toolchain (`lake`/`lean`, `opt`, `clang`).
  - Establish test runner scaffolding (unit tests, golden `.ll` checks, end-to-end compile+run tests).
- **Milestone 1 — Minimal End-to-End Spine:**
  - `lex → parse → HM check → Core IR → Core IR reference interpreter → textual LLVM IR (.ll) → opt -passes=verify → clang → run`.
  - Scope: single module, `Int` & `Bool`, Euclidean trapping arithmetic (`+`, `-`, `*`, `/`, `%`, comparisons), top-level functions, recursion, `let`/`in`, `case` on `Bool` + scrutinee-less `otherwise` guards, minimal `@xylem_trap` runtime shim.
  - Differential testing: compare compiled binary exit/output against the Lean 4 Core IR interpreter.
- **Milestone 2 — Data, Surface Language, & Monomorphization:**
  - ADTs (`data`), records + nested updates, `case` + Maranget exhaustiveness, self-contained `otherwise` guards, syntactic data-first `|>`, explicit lambdas, finite-only `Float`, `deriving (Eq, Ord)`, and whole-program monomorphization (with polymorphic-recursion rejection).
- **Milestone 3 — Ownership, Lifetimes, Linear IO, & 4 Layers:**
  - Affine move checking, deterministic drop insertion, in-place record/array reuse.
  - Read-only lifetimes (`&'a T`), `Arena a`, explicit `copy`.
  - `linear data` resources, linear kinding (`linear a`), closure no-linear-capture check, minimal C/OS IO runtime shim (`Console`, `File`).
  - Multi-module compilation with strict 4-layer (`core`/`pure`/`shell`/`ffi`) DAG & construct enforcement.
- **Milestone 4 — Totality & Built-in HOL/Isar Verifier:**
  - Structural recursion + explicit `decreases` checker for Layers 1 & 2.
  - Layer 1 (`core`) HOL exporter and automatic trap-freedom VC generator (plus optional lightweight safety proofs on Layer 2 `pure` modules).
  - Small LCF-style HOL kernel and Isar proof checker in Lean 4 verifying `core` modules end-to-end (written in proof-friendly pure recursive style ready for Milestone 5 verification).
- **Milestone 5 — Verified Compiler Core (CompCert-Style Lean 4 Proofs):**
  - Extrinsic Lean 4 soundness and semantic-preservation theorems in `Xylem/Proofs/` covering the frozen v1 compiler pipeline up to Core IR and the HOL kernel:
    - `ModuleGraph` 4-layer DAG, strict-leaf, and topological-order soundness.
    - `Maranget` exhaustiveness soundness (no well-typed fallthrough).
    - `TypeCheck` unifier and Core IR type preservation (`Eval` never hits `.internalError`).
    - `Ownership` soundness (move-once, no escaping local borrows, exact-once linear discharge).
    - `DropReuse` semantic preservation under `Eval` + heap-balance (no leak / no double-free).
    - `Lower` semantic preservation (`TModule → CoreProgram`).
    - `HolKernel` soundness & VC-implies-trap-freedom theorem, plus optional Layer 2 (`Pure`) structural invariants (`Diag`, `Fmt`, `LlvmEmit`).
- **Staged Roadmap (Post-Milestone 5):**
  - **Stage 1 (Implemented — v1 Type Inference & Strict Contracts):** Global HM principal inference across all layers (including `core` and public exports, automatic `Eq` and `Affine`/`Linear` inference on unannotated functions, plus bidirectional lambda parameter type propagation), explicit `Eq a =>` / `(Eq a, Eq b) =>` built-in constraint syntax on written signatures, and strict written-signature checking with zero hidden inferred constraints.
  - **Stage 2 (Implemented — Pay-as-You-Go Container Heaps & Handle Safety):** Runtime-UID-tagged `Arena a` / `ArenaId a` (`.invalidHandle` trap on `Arena.get`, `Maybe` on `Arena.tryGet`), linear-capable generational `SlotMap (linear a)` / opaque `SlotId (linear a)` (with `SlotId.compare`, `deriving (Ord)`, `SlotMap.drain` for linear resource pools, ABA-safe generational `SecondaryMap (linear a) b` side tables, and verified `Eval` freelist `Nodup` + unoccupied-slot invariants and `DropReuse` preservation), and localized `GcArena a` / `GcId a` (explicit-root Cheney BFS copying compaction with zero LLVM stack maps or compiler taint, proven under `Eval` and `DropReuse` semantic preservation & heap-balance theorems). Optional stdlib immutable `Rc a` remains deferred unless real workloads demand it.
  - **Stage 3 (Implemented — Layered Parallelism, Structured Concurrency, `!token`, & Odin/Zig Numerics/SIMD):**
    - Layers 1 & 2 (`core`/`pure`): deterministic scoped fork-join (`Par.join`, `Par.map`) sharing read-only `&'a T` across worker threads with zero `Arc`, atomic runtime alloc/FD/sync counters in `runtime/xylem_rt.c`, and unchanged sequential `Eval`/`HolExport` semantics (verified end-to-end in HOL/Isar and Lean `DropReuse` proofs).
    - Layer 3 (`shell`): structured concurrency (`Task.scope`, `Task.spawn` with compile-time scoped borrow barrier) + split linear channels (`Channel`, `Oneshot`, `ReqChannel`) with **zero `async`/`await` function coloring**, `Console.readLine`, and `!token` linear/state threading sugar.
    - Numerics & SIMD: `assert`, named integer bounds (`*.minValue`/`*.maxValue`), fixed-width `Int32`/`UInt32`/`UInt64` + wrapping/bitwise ops, `Float`/`Float32` trig & math, SIMD `Vec2`/`Vec3`/`Vec4`, and Odin/Zig built-in primitive/vector operators with zero user-defined overloading and zero numeric defaulting.
  - **Stage 4 (Implemented — Bit Shifts & Typed Numeric Literal Suffixes):**
    - `shl`, `lshr`, `ashr` (`Int`/`Int32`), `rotl`, `rotr` (`T -> Int -> T`, trapping `.invalidShift` + HOL VC), plus total `countOnes`, `leadingZeros`, `trailingZeros`.
    - Compile-time range-checked typed literal suffixes (`42i32`, `10u32`, `0xFFu64`, `255u8`, `1.5f32`).
  - **Stage 5 (Implemented — Unboxed-by-Default Layout, `Box a`, & Bit-Packed Handles):**
    - Unboxed inline layout for all `tuple`s, `record`s, and non-recursive `data` types (flat primitive records directly C-layout compatible); explicit `Box a` for recursive heap types.
    - Bit-packed 8B `ArenaId`/`GcId` (`32/32`), 16B `SlotId` (`u64/u32/u32`), opt-in 8B `CompactSlotMap`/`CompactSlotId` (`16/24/24`), FIFO freelist, and deterministic slot retirement on generation overflow.
  - **Stage 6 (Implemented — Zero-Copy Slices, Higher-Ranked `forall 'a.`, & Decoupled FFI Views):**
    - Built-in `Copy` `Slice 'a a` and `StrSlice 'a` (`{ ptr, len }`, inclusive `start` / exclusive `end`, explicit conversions, `try*` + trapping/`core`-VC variants).
    - Higher-ranked `forall 'a.` on function types + uniform lifetime elision on `Slice`/`StrSlice`.
    - Symmetric decoupled 2-field C struct (`{ ptr, len }`) FFI views for read-only `&Array T`/`Slice`/`StrSlice` and zero-copy owned affine `Array T` fill (with non-null empty dummy ptr and float finiteness validation).
  - **Stage 7 (Implemented — `Ord`/`Hash`, Unified `compare`, `Debug`, & Project/Stdlib Workflow):**
    - Built-in `Ord` and `Hash` constraints (`Ord.compare : Ord a => &a -> &a -> Ordering`, unified `&T -> &T -> Ordering` across all `T.compare`, `Hash.hash : Hash a => &a -> UInt64`), `deriving (Debug)`, `Array.pop` / `Array.replace`, minimal `xylem.toml` + `src/`/`std/` resolution + `xylem test`, and `.xy` stdlib `Std.Array` (`sort`/`sortBy`/`reverse`/`map`/`fold`/`filter`/`contains`/`any`/`all`), `Std.HashMap`, `Std.HashSet`, `Std.BTreeMap`, `Std.BTreeSet`, and `By` escape hatches.
  - **Stage 8 (Implemented — Layer 2 `format` Rename, Modular Verification, & Error Ergonomics):**
    - Renamed Layer 2 `pure` → `format`, gated automatic trap VCs behind `[verify] no_traps_in_core = false` (default) / `true` in `xylem.toml` (both modes now check sibling proofs during compilation), and added bottom-up Verified Interfaces (respecting opaque exports) + strict `requires` boundary checking on `format`/`shell` callers.
    - Implemented low-precedence prefix `try` (for `Result` and `Maybe` + `!token`), lexical `defer`/`errdefer` in `shell`, and structured `IoError` prelude ADT across `File.*` & `Console.readLine`.
    - Implemented Layer 3 CLI/OS shell primitives (`Process.args`, `Process.run`, `Env.get`, `Console.{printRaw, eprint, eprintRaw}`, `File.{openAppend, readBytes, writeBytes, exists, remove}`, `Dir.{list, createAll}`, `Time.{nowMs, monotonicMs, monotonicNs, sleepMs}`, and `main : Console -> (Console, Int)` exit codes), `std/Std/String.xy` + `Float.parse`/`String.fromFloat`, single-column nested refutable HOL `case` arms, and unescaped module-qualified type diagnostics.
    - Implemented Platform & App Foundations: local path `[dependencies]` with cycle detection and diamond dedup, OS-scoped `[package.macos]`/`[package.linux]` `c_shims`/`c_flags`/`link_flags` with automatic macOS SDK (`-isysroot`) & Objective-C `.m`/framework linking, pure Xylem standard libraries (`Std.Rand`, `Std.Math`, `Std.Args`, `Std.Json`, `Std.Image` QOI+BMP, `Std.Audio` WAV+synth+mixer), reusable zero-third-party macOS platform package (`libs/platform`: Cocoa + Metal + CoreAudio with opaque linear `Window`/`AudioStream` handles and headless Metal GPU render verification), pure Xylem immediate-mode UI (`libs/ui`), and end-to-end 100%-Xylem demos (`examples/json_cli`, `examples/gui_game_demo`).
    - Implemented Xylem’s LCF HOL proof kernel and multi-solver hammer: added `disjElim`, `existsElim`, `funExt`, `propExt`, `typeInst`, strong `intInduction`, direct `ctorDistinct`/`ctorInjective`, and core `Array` rules (with Lean 4 soundness & `Eval` fidelity proofs in `Xylem/Proofs/Core/HolKernel.lean`); added LCF `rewrite`, `grind`, `blast`, lemma-aware `simp`/`auto`, Isar `rewrite`/`obtain`/`cases_or`/`induct_int`, Layer 2 `SmtExport`/`TptpExport` (MePo premise selector), and Layer 3 `xylem hammer` (`z3`/`cvc5`/`vampire`/`eprover`/`zipperposition`/`spass`) with mandatory LCF kernel reconstruction and SMT model queries.
  - **Stage 9 (In Progress — Systems Runtime, Stdlib, Networking, & SQLite Implemented; CompCert-Level Proof Pass & Tooling Remaining):**
    - **Implemented:**
      - Unified barred `case` arms, `.hol` guard terms and `xylem fmt` / `fmt --check`. All standard-library, package and example `.xy` sources use the new grammar.
      - Layer 3 (`shell`) 3-tier trap state-preservation stack & OS primitives: `Trap.catchPure` (statically verified pure `core`/`format` calls with zero-leak hash-set allocation tracking and inline `Par` fallback), opt-in linear `CrashSnapshot` lock-free double-buffered fatal-trap atomic flush, `File.{readText, writeText, readFileBytes, writeFileBytes, rename, sync, size, readChunk, chmod, lock, tryLock, unlock, isDir, stat, seek}`, prelude `FileStat` record, `Dir.{cwd, removeAll}` (symlink-safe via `lstat`), `Env.all`, `Signal.{installInterrupt, wasInterrupted, clearInterrupt}`, and `Os.randomBytes`.
      - Full subprocess control: `Process.runBytes` (`cwd`, async-signal-safe `env` overrides, multiplexed non-blocking `stdin`, raw non-UTF-8 stdout/stderr bytes, process-group kill, timeout, and `CancelToken`) and opaque linear `Child` two-way piped subprocess API (`Process.{spawn, writeStdin, closeStdin, readStdout, readStderr, kill, waitCancel, close}`).
      - Pure `core` Xylem standard library & builtin helpers: `String.{fromUtf8Lossy, asBytes, toBytes, fromBool}`, `StrSlice.{asBytes, toBytes}`, `Array.{extend, appendSlice}`, `Byte`/`Int32`/`UInt32` `wrappingFromInt` + `Int32.fromUInt32` / `UInt32.fromInt32`, IEEE-754 finite-checked `Float.{toBits, fromBits}` & `Float32.{toBits, fromBits}`, `Std.Result` & `Std.Maybe` (`linear`-polymorphic combinators extending built-in `Result`/`Maybe` namespaces), `Std.Char` (extending built-in `Char` with ASCII predicates, case conversions, digit parsers, and RFC 3629 UTF-8 `toString`), `Std.Int` (extending built-in `Int` with `min`, `max`, `abs`, `clamp`, `saturatingAdd`, `saturatingSub`), `Std.StrSlice` (`trim`, `trimStart`, `trimEnd`, `split`, `nextChar`, `chars`), `Std.File` (`shell`: `readText`, `writeText`, `readFileBytes`, `writeFileBytes`), `Std.Math` (`absF64`/`minF64`/`maxF64`/`clampF64`/`lerpF64`/`smoothstepF64`), `Std.Array` (`isEmpty`, `first`, `last`, `find`, `findIndex`, `indexOf`, `mapIndexed`, `foldIndexed`, `flatMap`, `zip`, `zipRef`, `enumerate`, `take`, `drop`, `takeSlice`, `dropSlice`), `Std.HashMap`/`Std.BTreeMap` (`values`, `entries`, `intoEntries`, zero-copy `getOr`/`getOrBy`, single-pass `update`/`updateBy`), `Std.HashSet`/`Std.BTreeSet` (`intoArray`, `fold`, `fromArray`, `union`, `intersection`, `difference` + `By` variants), `Std.Bytes` (binary endianness readers/writers, hex, `sliceEq`, `startsWith`, `indexOf`), `Std.Path` (`isAbsolute`, `join`/`joinAll`, `parent`/`dirname`, `fileName`/`basename`, `extension`, `stem`, `withExtension`, `normalize`), `Std.String.{isEmpty, indexOfSlice, lastIndexOfSlice, indexOf, lastIndexOf, find, replace, toLower, toUpper, trim, trimStart, trimEnd, trimStartSlice, trimEndSlice, split, splitOwned, concat, padLeft, padRight, fromChar, parseInt, parseFloat}` + $O(N)$ exponentiation-by-squaring `Std.String.repeat`, zero-per-block-allocation `Std.Sha256` (RFC 6234), `Std.Base64` (RFC 4648 standard + URL-safe), `Std.Uuid` (RFC 9562 v4), and `Std.Date` (UTC ISO-8601 + Howard Hinnant civil/days).
      - Local `loop ... in` / `recur { ... }` with checked native `musttail`, named `.hol` invariants and linear state (§2.4). Used in `log_analyzer` and `job_broker`.
      - Language, ownership, and HOL ergonomics: nested parenthesized `!var` hoisting in `let`/`try` RHS, improved `!flag` boolean-negation diagnostic, expression-position & `case`-arm `try` with `errdefer` propagation, `CompactSecondaryMap k v` for `CompactSlotId k`, per-element tuple NLL borrow provenance (`OriginTree` in `Ownership.lean`), sound Euclidean `ediv`/`emod` bounds in `HolKernel` (with Lean 4 soundness proofs in `Xylem/Proofs/Core/HolKernel.lean`), entry-parameter `Array.length`/`String.length <= i64Max` VC bounds (`entryParamTypeHypsFor`), multi-`forall` `exact` & qualified cross-module `.hol` types, `.hol` record dot-projection (`a.field`, `w.hero.hp`, `(expr).field`), and invariant collection-length linear measures (`decreases Array.length xs - i` / `String.length s - i`) in `Totality.lean`.
      - Compiler & CLI reliability: guaranteed `musttail`/`tail` direct-return emission through `caseBool`/`caseInt` branches (`TailCtx` in `Xylem/Pure/LlvmEmit.lean`, preventing stack overflow even in `-O0` and stack-slot runtime loops like `Channel`/`File`/`Console`/`Process`/`ReqChannel`), early / pre-tail-call drop hoisting (`hoistEarlyDropsProgram` in `Xylem/Core/DropReuse.lean`, tracking outer lexical borrows via top-down `AliasEnv` + outer borrow sinks via `noHoist` while preserving O(1) stack & O(1) heap and guarding diverging trap branches, backed by CompCert-style Lean 4 type-preservation & `evalMain` proofs in `Xylem/Proofs/Core/DropReuse.lean` and full `HeapBalanced` zero-leak / zero-double-free / zero-lexical-UAF preservation proofs in `Xylem/Proofs/Core/HoistDropsHeapSafety.lean`), canonical relative `xylem.toml` discovery (`xylem build src/Main.xy`), and collision-free PID+monotonic-ns temp build paths for parallel builds.
      - Reusable cross-platform `libs/net` package (`Ffi.Net`, `Net.Http`, & pure `core` `Net.Sse` backed by system `libcurl` `curl_multi`): linear `HttpStream`, immediate response status/header arrival in `openStream`/`openStreamCancel`/`waitHeaders`, progressive chunked streaming with backpressure, custom headers (CRLF-injection safe) & request bodies, auto-redirects disabled by default (`CURLOPT_FOLLOWLOCATION = 0L`, preventing credential/API-key leakage on `3xx`), TLS verification enabled by default with optional custom CA bundle (`openStreamWithCa`/`openStreamWithCaCancel`/`requestWithCa`, verified end-to-end over encrypted TLS + SSE), incremental WHATWG SSE parser (lossy UTF-8 safe), monotonic timeouts, and mid-stream `CancelToken` cancellation with zero compiler changes and zero per-app C code.
      - Reusable cross-platform `libs/sqlite` package (`Ffi.Sqlite` + `Sqlite.Db` backed by system `libsqlite3`): opaque linear `Db` and `Stmt` handles, WAL + `busy_timeout` + `foreign_keys` defaults, `open`/`openReadOnly`/`openMemory`, transactions (`begin`/`commit`/`rollback`), typed parameterized binding (`SqlNull`/`SqlInt`/`SqlFloat`/`SqlText`/`SqlBlob`, preserving empty blobs distinct from `NULL`), exact-size text/blob column reads, and `readRow` with zero compiler changes.
    - **Remaining:**
      - Close remaining end-to-end Lean 4 proofs once the language surface stabilizes (`Ownership` region-flow lifetime soundness, `HolExport` VC + Verified Interface soundness, `TypeCheck` HM soundness, `Lower` semantic preservation).
      - LSP (`diagnostics`, hover types, go-to-definition).
