# Xylem v1 — Language & Compiler Specification

Concrete v1 specification implementing the design philosophy in [THESIS.md](THESIS.md). All v1
design decisions are locked; ready for Milestone 0 scaffolding and implementation.

---

## 1. Lexical & Block Structure

- **Indentation blocks.** Lightweight Elm-style off-side indentation for `let`/`in`, `case` arms, and guards. No Haskell layout-error rule, no `;;` / `begin..end`, and **no `where` clauses** (local bindings use `let ... in ...` exclusively so reading order matches strict evaluation and ownership order).
- **Identifiers.**
  - Values, functions, parameters, type variables, and record fields: `lowerCamelCase`.
  - Types, constructors, and module segments: `UpperCamelCase`.
  - Wildcard & unused bindings: unused bindings, parameters, and imports are **hard compile-time errors**. Intentionally ignored affine/`Copy` bindings use `_` or `_name` (leading underscore); `linear` values can never be ignored with `_` or `_name`.
- **Literals.**
  - `Int`: decimal (`42`, `1_000_000`) and hex (`0xFF`) literals.
  - `Float`: decimal with fractional part (`3.14`, `1.0e-5`).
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
  Valid layer prefixes are `core module`, `pure module`, `shell module`, and `ffi module`.
- **Imports:** qualified by default (using the last module segment unless aliased with `as`), with optional explicit `exposing (...)` list (no wildcard `exposing (..)` on imports so every identifier has an explicit traceable origin):
  ```text
  import Core.Array                       -- qualified as Array.map
  import Core.Array as Arr                -- aliased as Arr.map
  import Core.Parser exposing (Token(..)) -- brings Token, Ident, Eof into scope
  ```
- **Automatic prelude:** built-in primitives (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Vec2`, `Vec3`, `Vec4`, `Bool`, `Char`, `String`, `Array`, `Unit`), built-in assertion (`assert : Bool -> Unit`), pay-as-you-go heap containers & typed handles (`Arena`, `ArenaId`, `SlotMap`, `SlotId`, `SecondaryMap`, `GcArena`, `GcId`), core sum types `Bool` (`True`, `False`), `Ordering` (`LT`, `EQ`, `GT`), `Maybe` (`Nothing`, `Just`), and `Result` (`Ok`, `Err`), and (in `shell` modules) linear IO & concurrency capability types (`Console`, `File`, `Scope`, `Sender`, `Receiver`, `Reply`, `Awaiter`, `ReqSender`, `ReqReceiver`) are automatically in scope without explicit imports.

### 2.2 Type & Value Declarations
- **Algebraic data types (ADTs) & zero-cost wrappers:** declared with `data` (affine by default) or `linear data` (linear resource/capability). Any non-linear single-constructor, single-field `data` declaration (e.g., `data NodeId = NodeId Int`) automatically compiles with zero wrapper overhead (unboxed to the inner type's LLVM representation) and inherits `Copy` when its inner type is `Copy`; no separate `newtype` keyword exists.
  ```text
  data Maybe a = Nothing | Just a
  data NodeId = NodeId Int
  linear data File = ...
  ```
- **Nominal records & field punning:** declared with `record` (or `linear record` if any field is `linear`). Construction carries the record type name to avoid field-name collisions across types (`User { name = "Ada", age = 30 }`), with Elm-style field punning in both literals and patterns (`User { name, age }`). Updates (`{ u | age = 31 }`) and field accesses (`u.name`) omit the type name since the base expression's type is known.
  ```text
  record User =
    { name : String
    , age : Int
    } deriving (Eq)
  ```
- **Deriving:**
  - `deriving (Eq)` opts a type into built-in `==` / `!=` (only valid if all fields satisfy `Eq`; forbidden on functions, linear types, and opaque abstract types without opt-in).
  - `deriving (Ord)` generates an explicit `MyType.compare` function returning `Ordering` (`LT | EQ | GT`).
- **Functions & annotations (global principal inference + strict written contracts):**
  - **Global HM inference where a unique principal type exists:** top-level type signatures are optional across all layers (including `core` functions and public exports) as well as local `let` bindings and lambdas whenever HM can infer a single principal type (ordinary ML types, rank-1 polymorphism, built-in `Eq`, and `Affine`/`Linear` kind usage).
  - **Explicit annotations required where no single answer can be inferred:** `record`/`data` lifetime declarations, functions with 2+ input borrows returning a borrow, higher-ranked lifetime functions, and `foreign` declarations require explicit signatures.
  - **Strict written-signature contract (no hidden constraints):** whenever a function carries an explicit signature, the body is checked strictly against what is written—the compiler never attaches hidden inferred constraints (such as undeclared `Eq` requirements) behind a written signature.
  - Non-structural recursion in Layers 1 & 2 requires an explicit `decreases <expr>` clause.
  - Potentially non-terminating functions require `partial` and are permitted **only in Layer 3 (`shell`)**.
  - `foreign` declarations are permitted **only in Layer 4 (`ffi`)**.

### 2.3 Expressions & Control Flow
- **`let ... in ...` & irrefutable destructuring:** introduces local bindings in strict top-to-bottom evaluation order. Patterns in `let` and function parameters allow **strictly irrefutable** (single-constructor) destructuring: tuples (`(k, v)`), nominal records (`User { name, age }`, with `User { name, .. }` ignoring remaining fields only if none of the omitted fields are `linear`), and single-constructor `data` (`NodeId n`). Refutable patterns (multi-constructor ADTs or literals like `Just x` / `0`) are rejected at compile time and must use exhaustive `case`, so `let` can never trap. Desugars to a 1-arm `case`.
- **`case` expressions & exhaustive guards (single branching construct; no `if`/`then`/`else`):**
  - **Structural `case`:** `case <expr> of` matches patterns structurally with compile-time exhaustiveness via Maranget's algorithm and zero fall-through between arms. Any arm may attach a self-contained guard block ending in `otherwise` (never falling through to subsequent pattern arms).
  - **Scrutinee-less `case` (pure guard chains):** `case | c1 -> e1 | c2 -> e2 | otherwise -> e3` branches directly on boolean conditions without needing a dummy scrutinee.
  - All guard blocks desugar to nested 2-way `case <cond> of True -> ... / False -> ...` in Core IR; there are no `if`, `then`, `else` keywords and no function-equation-level guards.
- **Explicit lambdas:** `\x y -> expr`. No implicit partial application or currying, no point-free composition operators (`<<`, `>>`, `<|`).
- **Syntactic data-first `|>`:** desugars directly at parse/elaboration time into the first argument of the target call with zero closure allocation:
  - `xs |> List.map f` → `List.map xs f`
  - `arr |> Array.set 0 42` → `Array.set arr 0 42`
  - `x |> f` → `f x`
- **Record field updates (Elm-style, including nested paths):**
  - `{ user | name = "Ada" }`
  - `{ state | player.score = state.player.score + 1 }`
  - Semantically produces a new immutable value; compiled to in-place mutation when the base record is uniquely owned (affine).
- **Borrows (`&`) & explicit `copy`:**
  - Read-only borrows are created with tight prefix `&` (`&x`, `&user.name`, `&(expr)`), binding tighter than function application so `String.length &s` parses cleanly without extra parentheses.
  - Reading through `&'a T` requires no `*` deref syntax (`*` remains strictly multiplication): field access (`u.name`) and `case` pattern matching work directly on `&'a T` (binding inner fields as `&'a Field`).
  - Built-in `copy expr` duplicates a non-linear owned value without moving it (`let s2 = copy s` leaves both `s` and `s2` usable) or turns a borrow `&'a T` into an owned `T` (`let x = copy r`). Applying `copy` to a `linear` value is a compile-time error.
  - **Lifetime elision in function signatures:** (1) `&T` in a parameter when the return type contains no borrow introduces a fresh anonymous lifetime (`String.length : &String -> Int`); (2) when there is exactly one input borrow and the return type contains `&U`, the output ties to that input (`firstWord : &String -> &String`); (3) functions with 2+ input borrows returning a borrow, and all `record`/`data` declarations, name lifetimes explicitly (`&'a T`).
- **Linear & affine state threading (`!token` sugar):** explicit `let` rebinding (`let (console, line) = Console.readLine console in ...`) permits `let` to shadow a name once the previous binding is moved on the RHS. Purely syntactic **`!var` threading sugar** inside `let` blocks desugars directly at parse time to the same rebindings (with zero `&mut` or semantic change):
  - Bare statement: `let Console.print !c &"hi"` → `let c = Console.print c &"hi"` (and `let !c |> Console.print &"a" |> Console.print &"b"` → `let c = Console.print (Console.print c &"a") &"b"`).
  - Value binding: `let res = File.write !f &"hi"` → `let (f, res) = File.write f &"hi"`, and `let id = !sm |> SlotMap.insert v` → `let (sm, id) = SlotMap.insert sm v`.
  - Multiple tokens: `let swap !a !b` → `let (a, b) = swap a b`, and `let ok = transfer !src !dst 10` → `let (src, dst, ok) = transfer src dst 10`.
  - `!var` is rejected outside direct `let`-bound calls/pipes, on ignored names (`!_x`), on duplicate variables in the same call (`!a !a`), or when combined with binary operators (`f !x + 1`).
- **Compile-time typed holes (`_?` / `_?name`):** placeholder expressions that assign a fresh HM type variable, unify normally, and always emit a compile-time error reporting the solved expected type and bindings in scope (never producing a binary). No runtime-trapping `todo` in v1.

---

## 3. Type System & Primitives

- **Hindley–Milner core:** simple types + rank-1 polymorphism (global principal generalization for top-level functions; local `let` bindings are monomorphic). No type classes, no instance resolution, no superclasses, no coherence rules, no numeric defaulting, no GADTs, no HKTs, no dependent types in the executable language.
- **Monomorphization:** whole-program monomorphization specializes all polymorphic functions before LLVM lowering. Polymorphic recursion is rejected at compile time.
- **Primitive types:**
  - **Fixed-width integers:** `Int` (`i64`, default integer literal type), `Int32` (`i32`), `UInt32` (`u32`), `UInt64` (`u64`), and `Byte` (`u8`). Every integer type provides named bounds constants (`*.min`, `*.max`), trapping checked operators (`+`, `-`, `*`, `/`, `%`, plus unary `-` on signed `Int`/`Int32`), ordering operators (`<`, `<=`, `>`, `>=`, `*.compare`), explicit conversions (`fromInt`, `toInt`, plus `UInt64.wrappingFromInt` / `UInt64.wrappingToInt`), explicit wrapping arithmetic (`wrappingAdd`, `wrappingSub`, `wrappingMul`), and bitwise logic (`bitAnd`, `bitOr`, `bitXor`, `bitNot`). Signed `/` and `%` use **Euclidean** semantics (`0 <= a % b < |b|` for all `b != 0`, satisfying `a == (a / b) * b + (a % b)`), trapping on `b == 0` and `(min, -1)`; truncated-toward-zero operations are `Int.quot`/`Int.rem` and `Int32.quot`/`Int32.rem`.
  - **Finite-only floating-point:** `Float` (IEEE 754 `f64`, default float literal type) and `Float32` (IEEE 754 `f32`, GPU/game precision) — both strictly constrained to **finite values only** (no `NaN`, no `±Inf`). Producing `NaN` or `±Inf` traps in Layers 2 & 3 and emits a finiteness verification condition (VC) in Layer 1 (`core`). Both support built-in `+`, `-`, `*`, `/`, unary `-`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `compare`, explicit conversions (`Float.fromInt`, `Float.toInt`, `Float.toFloat32`, `Float32.fromInt`, `Float32.fromFloat`, `Float32.toFloat`, `Float32.toInt`), `abs`, `sqrt`, and trig/math builtins (`sin`, `cos`, `tan`, `asin`, `acos`, `atan2`, `floor`, `ceil`, `round`, `min`, `max`, `pow`, `exp`, `log`). Because values are strictly finite, `==` and `compare` are total and well-behaved.
  - **SIMD game vectors:** `Vec2` (`<2 x float>`), `Vec3` (`<3 x float>`), and `Vec4` (`<4 x float>`), all finite-only and `Copy`. They support built-in element-wise `+`, `-`, `*`, `/`, unary `-`, `==`, `!=`, component field projection (`.x`, `.y`, `.z`, `.w` on both owned and `&Vec*` borrows), and named vector operations (`Vec{2,3,4}.new`, `scale`, `dot`, `length`, plus `Vec3.cross`).
  - `Bool` (`True | False`), `Char` (valid Unicode scalar value), `Unit` (`()`) — together with the integer, float, and SIMD vector types above, these are the primitive `Copy` value types.
  - `String` (valid UTF-8) and `Array a` (owned contiguous array) are heap-owning built-in types.
  - **Built-in primitive/SIMD operators only (Odin/Zig approach):** `+`, `-`, `*`, `/`, `%`, unary `-`, and `<`, `<=`, `>`, `>=` are compiler-defined exclusively on the fixed set of built-in numeric/vector primitives above. **User-defined operator overloading on `record`/`data` types is forbidden** (zero type classes, zero hidden allocations). Operators require a concretely resolved operand type — ambiguous polymorphic/unresolved numeric variables are a compile-time error (zero silent numeric defaulting). User types with `deriving (Ord)` use explicit `MyType.compare`.
- **Built-in `Eq` constraint:** a single fixed compiler-tracked `Eq` constraint governs built-in `==` and `!=` (still with zero user-defined type classes). It holds for primitives (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Vec2`, `Vec3`, `Vec4`, `Bool`, `Char`, `String`, `Unit`), typed heap handles (`ArenaId a`, `SlotId a`, `GcId a`), and algebraic/record types with `deriving (Eq)`. Comparing functions, linear types (`Console`, `File`, `Scope`, `Sender`, `Receiver`, `Reply`, `Awaiter`, `ReqSender`, `ReqReceiver`), heap containers (`Arena`, `SlotMap`, `SecondaryMap`, `GcArena`), or opaque types without `Eq` with `==` is a compile-time error.
  - On **unannotated** functions, HM infers `Eq a` automatically whenever the body uses `==`/`!=` on `a`.
  - On **written** signatures whose body uses `==`/`!=` on a polymorphic type variable `a`, the constraint must be stated explicitly (`Eq a => a -> a -> Bool`, or `(Eq a, Eq b) => ...`). Omitting `Eq a` from a written signature whose body compares `a` is a compile-time error (no hidden constraints). Combining `Eq a` with `linear a` is a compile-time error.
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
- Live owned affine values are dropped deterministically in reverse lexical order at scope exit (or at last use / branch death).
- Because affine values are guaranteed uniquely owned, the compiler lowers record updates and owned collection operations (`Array.set`, `Array.swap`, etc.) to **in-place mutation** with zero runtime uniqueness checks and zero reference counting.

### 4.2 First-Class Read-Only Lifetimes (`&'a T`)
- Borrows are strictly read-only (no `&mut`).
- Lifetimes are **covariant** (`&'long T` usable as `&'short T`) and multiple read-only borrows never conflict with each other.
- Borrows may be returned from functions and stored inside records/ADTs (enabling zero-copy slices, views, cursors, and AST/graph views into arenas).
- An owner cannot be moved or dropped while any borrow referencing it is live.
- Lifetimes exist solely for static memory safety and are **completely erased** before monomorphization and before exporting Layer 1 (`core`) code to the HOL verifier.

### 4.3 Copying Rules
- **Implicitly `Copy`:** primitive scalars & SIMD vectors (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Vec2`, `Vec3`, `Vec4`, `Bool`, `Char`, `Unit`), typed runtime-tagged heap handles (`ArenaId a`, `SlotId a`, `GcId a`), fieldless enums, non-linear single-constructor single-field `data` wrapping a `Copy` type (e.g., `NodeId`), and read-only borrows (`&'a T`).
- **Explicit `copy` required:** all `record` types (including all-scalar records like `Point` — no `deriving (Copy)` in v1), multi-field/multi-constructor ADTs, and heap-owning built-ins (`String`, `Array`). Allocations and bulk struct copies are never hidden behind implicit copies.

### 4.4 Arenas & Pay-as-You-Go Heaps (No Global GC / RC)
- No compiler-wide Perceus runtime, no global tracing GC, and no `Rc` in v1. The compiler core remains strictly affine + `&'a T` + `linear`, while specialized graphs, dynamic pools, and cyclic structures use three isolated pay-as-you-go container heaps whose handles are implicitly `Copy`, support `Eq`, and carry runtime arena-identity tags (and generation counters for `SlotId`) so wrong-arena or stale handles can never silently read the wrong slot:
  - **`Arena a` / `ArenaId a`** *(bump-allocated immutable arena with runtime UID verification)*:
    - `Arena.new : Unit -> Arena a`
    - `Arena.alloc : Arena a -> a -> (Arena a, ArenaId a)`
    - `Arena.get : &'a Arena a -> ArenaId a -> &'a a` *(traps `.invalidHandle` on wrong-arena or out-of-range ID)*
    - `Arena.tryGet : &'a Arena a -> ArenaId a -> Maybe (&'a a)` *(returns `Nothing` on wrong-arena or out-of-range ID)*
    - `Arena.len : &Arena a -> Int`
    - `ArenaId.index : ArenaId a -> Int`
  - **`SlotMap a` / `SlotId a` (opaque) & `SecondaryMap a b`** *(generational freelist pool with ABA protection, safe dynamic deletion, full support for **linear** element types — `SlotMap File`, `SlotMap (Sender a)`, etc. are linear and must be drained before exit, while affine `SlotMap`s drop automatically — and an opaque `SlotId` with no raw `.index` escape hatch so side tables use `SecondaryMap` safely)*:
    - `SlotMap.new : Unit -> SlotMap (linear a)`
    - `SlotMap.insert : SlotMap (linear a) -> linear a -> (SlotMap (linear a), SlotId (linear a))`
    - `SlotMap.get : &'a SlotMap (linear a) -> SlotId (linear a) -> Maybe (&'a (linear a))` *(returns `Nothing` on wrong-map, freed, or stale-generation ID)*
    - `SlotMap.remove : SlotMap (linear a) -> SlotId (linear a) -> (SlotMap (linear a), Maybe (linear a))` *(returns owned element once — linear when `a` is linear — incrementing slot generation and freeing its slot)*
    - `SlotMap.len : &SlotMap (linear a) -> Int`
    - `SlotMap.drain : SlotMap (linear a) -> linear b -> (linear b -> linear a -> linear b) -> linear b` *(consumes the `SlotMap`, moves every live element in ascending slot-index order into the callback while threading a linear or affine accumulator, and frees the backing buffers)*
    - `SlotId.compare : SlotId (linear a) -> SlotId (linear a) -> Ordering` *(total lexicographic ordering over `(uid, idx, gen)`, also supported in `deriving (Ord)`)*
    - `SecondaryMap.new : &SlotMap (linear a) -> SecondaryMap (linear a) b` *(binds an affine generational side table to the primary `SlotMap`'s UID)*
    - `SecondaryMap.set : SecondaryMap (linear a) b -> SlotId (linear a) -> b -> SecondaryMap (linear a) b` *(in-place update; drops overwritten value and traps `.invalidHandle` on wrong-map UID or stale older generation)*
    - `SecondaryMap.get : &'a SecondaryMap (linear a) b -> SlotId (linear a) -> Maybe (&'a b)` *(returns `Nothing` on wrong-map, empty, or stale-generation slot)*
    - `SecondaryMap.remove : SecondaryMap (linear a) b -> SlotId (linear a) -> (SecondaryMap (linear a) b, Maybe b)`
    - `SecondaryMap.clear : SecondaryMap (linear a) b -> SecondaryMap (linear a) b` *(drops occupied entries and resets occupancy while reusing allocated storage for repeated passes)*
    - `SecondaryMap.len : &SecondaryMap (linear a) b -> Int`
  - **`GcArena a` / `GcId a`** *(localized arena with in-place node updates for cycles and explicit-root Cheney BFS copying compaction; zero LLVM stack maps or compiler taint)*:
    - `GcArena.new : Unit -> GcArena a`
    - `GcArena.alloc : GcArena a -> a -> (GcArena a, GcId a)`
    - `GcArena.get : &'a GcArena a -> GcId a -> &'a a` *(traps `.invalidHandle` on wrong-arena, pre-compaction stale, or out-of-range ID)*
    - `GcArena.tryGet : &'a GcArena a -> GcId a -> Maybe (&'a a)`
    - `GcArena.set : GcArena a -> GcId a -> a -> GcArena a` *(in-place update; traps `.invalidHandle` on invalid handle)*
    - `GcArena.len : &GcArena a -> Int`
    - `GcId.index : GcId a -> Int`
    - `GcArena.compact : GcArena a -> Array (GcId a) -> (&a -> Array (GcId a)) -> (a -> (GcId a -> GcId a) -> a) -> (GcArena a, Array (GcId a))` *(BFS-traces reachable nodes from `roots`, remaps every live handle via the user `remap` callback, drops unreachable garbage, and mints a fresh arena UID so old pre-compaction `GcId`s fail cleanly)*

### 4.5 Linear Resources (`linear data` / `linear record`)
- Values of `linear data` and `linear record` types (`File`, `Console`, `Scope`, `Sender`, `Receiver`, `Reply`, `Awaiter`, `ReqSender`, `ReqReceiver`, `Tx`, etc.) **cannot** be implicitly dropped or duplicated.
- Every control-flow path (including all `case` arms and guard branches) must consume each live linear value **exactly once** via a discharging operation (`File.close`, `Channel.closeSender` / `Channel.closeReceiver`, `Oneshot.send` / `Oneshot.recv`, `ReqChannel.closeSender` / `ReqChannel.closeReceiver`, `Tx.commit` / `Tx.rollback`, or returning it to the caller).

### 4.6 Layered Parallelism & Structured Concurrency
- **Layers 1 & 2 (`core` & `pure`) — Deterministic Scoped Fork-Join:**
  - `Par.join : (Unit -> a) -> (Unit -> b) -> (a, b)`
  - `Par.map : &'a Array a -> (&'a a -> b) -> Array b`
  - Read-only `&'a T` borrows are shared across worker threads with zero `Arc` and zero data races (runtime allocation/FD/sync counters in `runtime/xylem_rt.c` are C11 `_Atomic`). Both operations have purely sequential functional semantics in `Eval` and `HolExport` (`core` modules verify `Par.join` trap-freedom directly in HOL/Isar).
- **Layer 3 (`shell` only) — Structured Concurrency & Linear Channels (Zero `async`/`await` Coloring):**
  - **Scoped tasks (`Scope`, linear):**
    - `Task.scope : (Scope -> (Scope, linear a)) -> linear a` *(joins all spawned workers before returning and before dropping outer borrows)*
    - `Task.spawn : Scope -> linear b -> (linear b -> Unit) -> Scope` *(passes a linear payload explicitly into the worker body, preserving the single `->` function arrow with no linear closure capture)*
    - **Scoped borrow safety:** ownership checking enforces a `Task.scope` barrier forbidding spawned closures (and calls passing `Scope` into helpers) from capturing borrows of locals declared inside `Task.scope` or of owned locals/by-value parameters inside a `Scope`-receiving helper, while allowing borrows of values living strictly outside `Task.scope` (and `&'a` parameters) with zero `Arc`.
  - **Split linear MPSC channels (`Sender a`, `Receiver a`):**
    - `Channel.new : Unit -> (Sender a, Receiver a)`
    - `Channel.cloneSender : &Sender a -> Sender a`
    - `Channel.send : Sender a -> a -> (Sender a, Bool)` *(moves `a` zero-copy; returns `False` and drops `a` cleanly if receiver already closed)*
    - `Channel.closeSender : Sender a -> Unit`
    - `Channel.recv : Receiver a -> (Receiver a, Maybe a)` *(blocks until an item arrives or all senders close)*
    - `Channel.tryRecv : Receiver a -> (Receiver a, Maybe a)` *(non-blocking poll)*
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
    - `ReqChannel.closeReceiver : ReqReceiver req resp -> Unit`

---

## 5. 4-Layer Architecture, Totality, & Safety Semantics

### 5.1 Compiler-Enforced Module Layers

| Layer | Header | Allowed Imports | Purity / Totality | Runtime Traps | Linear IO / `partial` | `foreign` FFI | Verification / Audit |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1. `core`** | `core module` | `core` | Pure, total | **Forbidden** (upgraded to HOL VCs) | No | No | Separate Isar-HOL proofs (behavioral + trap-freedom) |
| **2. `pure`** | `pure module` | `core`, `pure` | Pure, total | Allowed (immediate trap) | No | No | Optional lightweight Isar-HOL safety proofs + code review + differential/snapshot tests |
| **3. `shell`** | `shell module` | `core`, `pure`, `shell`, `ffi` | Effectful via linear tokens; `partial` allowed | Allowed (immediate trap) | Yes | No | Line-by-line IO/TOCTOU/domain-leak audit |
| **4. `ffi`** | `ffi module` | *(none — strict leaf)* | Unsafe C/OS boundary | Trapping / validated at boundary | No | **Yes** | Adversarial line-by-line audit + sanitizers + diff tests |

- Cycles in the module import graph are rejected at compile time.
- **FFI boundary contract (`ffi` layer):**
  - Only primitive C-safe types (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Bool`, `Char`, `Float`, `Float32`, and `&String`) cross `foreign` declarations; returned `Float`/`Float32` values are checked finite and returned `Char` values are checked as valid Unicode scalars at the boundary.
  - External bytes decoded into `String` (including `File.readAll` and `Console.readLine : Console -> (Console, Result Int String)`, where `Err 0` signals clean EOF, `Err errno > 0` signals OS I/O error, and `Err -(bad + 1) < 0` reports the invalid UTF-8 byte offset) are validated as strict RFC 3629 UTF-8 and return `Result` on malformed input — never silently substituting `U+FFFD`.

### 5.2 Totality (Layers 1 & 2)
- Every recursive function in `core` and `pure` must terminate:
  - Direct structural recursion on a strictly smaller ADT subterm is accepted automatically.
  - Non-structural recursion (and mutual recursion) requires an explicit well-founded `decreases` measure.
- Functions marked `partial` bypass totality checking and are legal only in `shell`.

### 5.3 Trap Catalog & Layer 1 Verification Conditions
The following operations **never** produce undefined behavior or silent sentinel values:
1. Signed/unsigned integer overflow or underflow (`+`, `-`, `*`, signed unary `-`, `Int.min / -1`, `Int.min % -1`, `Int32.min / -1`, `Int32.min % -1`)
2. Integer division or modulo by zero
3. Invalid bit shifts (negative or `>= bitWidth`)
4. Out-of-bounds `Array` / slice indexing or invalid/stale/wrong-arena handle access (`Arena.get`, `SecondaryMap.set`, `GcArena.get`, `GcArena.set`)
5. `Float`, `Float32`, or `Vec2`/`Vec3`/`Vec4` operations producing `NaN` or `±Inf`
6. Failed explicit assertions (`assert : Bool -> Unit` — traps `.assertionFailed` in Layers 2 & 3; emits a mandatory `[assertion]` HOL VC in Layer 1 `core`)
7. Stack or heap exhaustion *(runtime-only resource limit)*

- **In `pure` and `shell` (Layers 2 & 3):** conditions 1–6 trap immediately at runtime (abort cleanly).
- **In `core` (Layer 1):** conditions 1–6 automatically emit formal proof obligations (VCs) that must be discharged against function preconditions in the module's HOL spec file. There is no escape hatch in `core` — unproved pure functions that may trap belong in `pure`.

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
  ▼
8. Desugaring & Lifetime Erasure → Typed Core IR (ANF)
  ├──► (Layer 1 core modules) HOL Exporter + VC Generator → Built-in HOL/Isar Verifier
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
- **`Xylem/Pure/` (Layer 2):** Pure, total formatting and textual LLVM IR emission (`Diag`, `LlvmEmit`). Same purity/totality bans.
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

## 7. Formal Verification (Layer 1 HOL & Isar)

- **Separate proof files:** Layer 1 (`core`) specifications and proofs live in sibling Isar-style HOL files alongside `core` modules (mandatory trap-freedom VCs + behavioral proofs). Layer 2 (`pure`) modules may optionally have sibling proof files for lightweight structural/safety theorems (no mandatory trap-freedom VCs). Executable Xylem stays strictly Hindley–Milner.
- **Built-in LCF-style HOL kernel:** implemented directly in Lean 4 (no external Isabelle bridge) so HOL semantics match Xylem natively:
  - Exact bounded `Int` with explicit trap preconditions (no silent `1 div 0 = 0`).
  - Finite-only `Float` axioms matching runtime finiteness checks.
  - Native valid-UTF-8 `String` model (no `char list` mismatch).
- **Proof obligations:** every `core` function exports its pure functional translation (with lifetimes erased) plus automatic VCs for every potentially trapping operation and `decreases` termination measure.
- **Automation roadmap:** manual/structured Isar proofs in Milestone 4; Sledgehammer-style SMT/ATP proof search and reconstruction as a post-v1 milestone.

---

## 8. Staged Lean 4 Compiler Milestones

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
    - `HolKernel` soundness & VC-implies-trap-freedom theorem, plus optional Layer 2 (`Pure`) structural invariants (`Diag`, `LlvmEmit`).
- **Staged Roadmap (Post-Milestone 5):**
  - **Stage 1 (Implemented — v1 Type Inference & Strict Contracts):** Global HM principal inference across all layers (including `core` and public exports, automatic `Eq` and `Affine`/`Linear` inference on unannotated functions, plus bidirectional lambda parameter type propagation), explicit `Eq a =>` / `(Eq a, Eq b) =>` built-in constraint syntax on written signatures, and strict written-signature checking with zero hidden inferred constraints.
  - **Stage 2 (Implemented — Pay-as-You-Go Container Heaps & Handle Safety):** Runtime-UID-tagged `Arena a` / `ArenaId a` (`.invalidHandle` trap on `Arena.get`, `Maybe` on `Arena.tryGet`), linear-capable generational `SlotMap (linear a)` / opaque `SlotId (linear a)` (with `SlotId.compare`, `deriving (Ord)`, `SlotMap.drain` for linear resource pools, ABA-safe generational `SecondaryMap (linear a) b` side tables, and verified `Eval` freelist `Nodup` + unoccupied-slot invariants and `DropReuse` preservation), and localized `GcArena a` / `GcId a` (explicit-root Cheney BFS copying compaction with zero LLVM stack maps or compiler taint, proven under `Eval` and `DropReuse` semantic preservation & heap-balance theorems). Optional stdlib immutable `Rc a` remains deferred unless real workloads demand it.
  - **Stage 3 (Implemented — Layered Parallelism & Structured Concurrency):**
    - Layers 1 & 2 (`core`/`pure`): deterministic scoped fork-join (`Par.join`, `Par.map`) sharing read-only `&'a T` across worker threads with zero `Arc`, atomic runtime alloc/FD/sync counters in `runtime/xylem_rt.c`, and unchanged sequential `Eval`/`HolExport` semantics (verified end-to-end in HOL/Isar and Lean `DropReuse` proofs).
    - Layer 3 (`shell`): structured concurrency (`Task.scope`, `Task.spawn` with compile-time scoped borrow barrier) + split linear channels (`Channel`, `Oneshot`, `ReqChannel`) with **zero `async`/`await` function coloring**, single-owner actors as a library pattern on top of pthreads (with optional future stackful green threads (`kqueue`/`epoll`) under the same API), and zero alloc/sync leaks verified under `-O3`, `ASan+UBSan`, and `XYLEM_CHECK_LEAKS=1`.
