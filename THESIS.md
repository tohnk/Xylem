# Xylem — Thesis

What Xylem is meant to be: its high-level design philosophy and defining architectural pillars.
When a pillar changes, its line here is replaced rather than annotated. Concrete syntax, typing
rules, Core IR, and implementation milestones live in [SPEC.md](SPEC.md).

Xylem is a fresh, lean rewrite succeeding Ruskell (archived separately). It keeps Ruskell's core
ambition—a strict, pure functional systems language with predictable memory and cost—while cutting
Haskell complexity, dropping Perceus reference counting and algebraic effects, and aligning the
language from day one around **agent-first formal verification** and a strict **no-silent-failures**
safety hierarchy.

---

## Safety Hierarchy

Every failure mode belongs to the highest tier it can statically inhabit:

1. **Guaranteed at compile time (default goal):** type safety, memory safety, use-after-free
   freedom, linear resource discharge, pattern and guard exhaustiveness, 4-layer purity/FFI
   boundaries, totality in pure layers, and—in Layer 1 (`core`)—modular behavioral proofs plus
   opt-in project-wide formal trap-freedom proofs for high-assurance codebases.
2. **Explicit structured values for expected external failures:** operations that can fail due to
   external data or the environment (malformed UTF-8 from C, missing files, EOF, user-input
   parsing, untrusted lookups) return explicit sum types rather than sentinel values, magic error
   codes, or silent aborts.
3. **State-preserving runtime traps for unproved invariant violations:** integer overflow/underflow,
   division by zero, invalid bit shifts, out-of-bounds indexing, non-finite floating-point results,
   invalid handles, stack/heap exhaustion, and failed assertions trap immediately and loudly rather
   than silently corrupting state—and **preventing data loss on a trap is a first-class requirement**,
   not an afterthought. Rather than adding exceptions or stack unwinding (which break linear
   resource soundness and expose half-mutated state), Layer 3 (`shell`) protects user state through
   a 3-tier recovery stack:
   - **Fault-isolated pure boundaries:** `shell` can invoke pure `core`/`format` steps across an
     isolated trap boundary that reclaims temporary heap allocations on trap and returns an explicit
     error while leaving the caller's immutable state 100% intact for saving or recovery.
   - **Crash-consistent atomic checkpoints:** durable disk writes (`write` → `sync` → atomic
     `rename`) protect against all unrecoverable failures—including `shell`/`ffi` traps, OOM, stack
     overflow, `SIGKILL`, and power loss.
   - **Opt-in emergency crash snapshots:** for high-frequency workloads where writing to disk on
     every state change is impractical, an opt-in linear snapshot handle lets `shell` commit
     serialized bytes into a lock-free double buffer (zero overhead when unused) that a fatal trap
     atomically flushes to disk without heap allocation before aborting.
4. **No silent failures:** no silent integer wrapping, no silent narrowing truncation, no silent
   handle generation wraparound, no silent `U+FFFD` replacement at FFI boundaries, no silent data
   corruption, and no undefined behavior in safe code. (Explicit wrapping or lossy conversions exist
   only as named operations.)

---

## Defining Pillars

- **Purpose.** An agent-first, formally verifiable, pure functional systems language with
  predictable ownership, flat unboxed data layout, zero tracing GC, and native performance.
- **Evaluation.** Strict, with immutable values. Mutation exists only under the hood when the
  compiler updates uniquely owned (affine) storage in place.
- **Lean surface language.** A minimal ML/Elm-inspired expression language with lightweight
  indentation, algebraic data types, immutable record updates, syntactic data-first pipelines, and
  explicit lambdas without implicit partial application.
  - **No type classes or user-defined operator overloading.** No instance resolution, superclasses,
    coherence rules, or numeric defaulting. Standard arithmetic and comparison operators are
    compiler-defined exclusively on built-in primitive numbers and SIMD vectors—following
    Zig/Odin—and strictly forbidden on user-defined types. Numeric literals are explicitly typed
    with compile-time range checks. Only a tiny closed set of structural compiler constraints
    (equality, ordering, hashing) exists for generic collections, paired with plain higher-order
    escape hatches for custom ordering or hashing. Floating-point and vector types are strictly
    **finite-only** so equality and ordering stay total.
  - **Exhaustive conditionals only.** Structural pattern matching is statically exhaustive with no
    fall-through; guards must be self-contained and syntactically exhaustive. Use `case` and `|`
    for both, sharing guard expression syntax with HOL while keeping proof steps distinct.
  - **Local iteration.** Express the next immutable state with named `recur` updates,
    not mutable locals. Native continuations use constant stack space. A loop label gives its
    external invariant a stable name. Keep general recursive functions available for non-tail algorithms.
  - **Explicit, ergonomic error propagation & cleanup.** Early error propagation is purely
    syntactic with explicit error mapping (no hidden conversions), paired with lexical
    scope/error-exit cleanup for live linear resources in the IO layer.
- **Types & compilation.** Global Hindley–Milner type inference (simple types + rank-1 value
  polymorphism, no dependent types in the executable language) with **whole-program
  monomorphization** (no polymorphic recursion). Higher-ranked read-only lifetimes support
  scoped callback views while erasing completely before monomorphization and formal verification.
  Inference applies globally—including top-level exports and `core` functions—whenever a single
  principal type exists; explicit annotations are required only where no unique answer can be
  inferred. Whenever a signature *is* written, it is enforced strictly with no hidden inferred
  constraints.
- **Unboxed data layout, affine ownership, & read-only lifetimes.**
  - **Unboxed by default:** tuples, records, and non-recursive algebraic data types live inline by
    value with zero hidden heap allocation (making arrays of flat records contiguous, cache-friendly,
    and directly C/GPU-compatible). Recursive heap structures opt into indirection explicitly
    rather than boxing ordinary data behind the scenes.
  - **Affine ownership by default:** single owner, move semantics, deterministic scope drops, and
    zero-check in-place reuse.
  - **First-class read-only borrows & zero-copy slices:** covariant, conflict-free, returnable, and
    storable read-only views and slices—with no mutable-borrow aliasing complexity.
  - **Explicit cost of copying:** primitive values, handles, borrows, and slices copy implicitly;
    heap-owning data and compound records require an explicit copy so allocations and bulk copies
    are never hidden.
  - **Centralized ownership & pay-as-you-go stdlib heaps over global GC/RC:** no compiler-wide
    Perceus runtime and no global tracing GC (avoiding LLVM stack maps, safepoints, and cross-heap
    taint). Specialized graphs, dynamic pools, and cyclic data structures live in isolated
    pay-as-you-go container heaps on top of the affine core, using compiler-managed bit-packed
    handles with runtime container-identity and generation tracking (plus deterministic overflow
    safety—retiring exhausted slots rather than silently wrapping).
- **Layered parallelism & structured concurrency:**
  - **Pure layers (`core` & `format`):** deterministic scoped fork-join sharing read-only borrows
    across cores with zero reference counting and unchanged sequential verification semantics.
  - **IO layer (`shell`):** structured scoped tasks and split linear channel endpoints with **no
    function coloring**—moving affine values zero-copy across tasks, sharing outer borrows safely,
    preventing protocol misuse (double-close, send-after-close, forgotten replies) at compile time,
    and supporting single-owner actors as a library pattern.
- **Linear resources & no algebraic effects.**
  - OS/IO resources and capabilities are **linear types** that cannot be implicitly dropped and
    must be explicitly discharged on every path.
  - Side-effect permission and sequencing use linear capability tokens in Layer 3 rather than
    algebraic effects, avoiding effect rows, evidence tables, and unwinding-past-linear-handle
    hazards.
  - **Single function arrow:** closures may accept linear parameters but cannot capture linear
    values from an enclosing scope.
- **Compiler-enforced 4-layer audit architecture & totality.** Every module declares its layer, and
  the compiler enforces both allowed constructs and a strict import DAG. Layers 1 and 2 share the
  exact same pure, total executable language; their separation reflects the audit surface:
  1. **`core` (Layer 1 — Verified Domain Logic):** Pure, total, zero IO/FFI. Imports only `core`.
     Holds domain logic where non-tautological behavioral theorems are valuable (parsers, roundtrips,
     state machines, game rules, compiler passes).
  2. **`format` (Layer 2 — Pure Presentation & Boundary Logic):** Pure, total, zero IO/FFI. Imports
     `core` and `format`. Holds tautological / "definition-is-the-spec" boundary logic closer to
     IO/UI (text/JSON formatting, help text, wire-contract tables, display adapters) audited via
     review, snapshot/differential tests, and optional lightweight structural proofs.
  3. **`shell` (Layer 3 — Thin IO Orchestration):** Allows explicit non-termination (`partial`) and
     linear IO/concurrency capabilities; forbids foreign C declarations. Imports `core`, `format`,
     `shell`, and `ffi`.
  4. **`ffi` (Layer 4 — Minimal C/OS FFI):** Strict leaf layer (imports nothing; importable only
     by `shell`). Only layer allowed foreign declarations and tiny C/OS shims; passes buffers via
     decoupled zero-copy views without exposing runtime internals and validates external data at
     the boundary.
- **Modular formal verification & decoupled workflow.** Specifications and proofs live in **separate
  Isar-style HOL files** beside `core` (and optionally `format`) modules, checked by Xylem's own
  small LCF-style HOL kernel (avoiding Isabelle's silent partiality and UTF-8 warts, with SMT/ATP
  automation planned later). Modules compose bottom-up via **verified interfaces** exporting proved
  theorems, preconditions, and definitions. Authors choose contextually which behavioral theorems
  to prove, with compiler-generated trap-freedom verification conditions available as an **opt-in**
  project-wide setting—keeping regular development builds fast while enforcing verification at an
  explicit verification gate.
- **Verified compiler core & backend.** Implemented and **formally verified in Lean 4**, targeting
  CompCert-style extrinsic soundness and semantic-preservation theorems across the full compiler
  core once the language surface stabilizes:
  - **Extrinsic proofs by default:** executable ASTs, IRs, and passes remain plain, non-indexed
    data structures to avoid dependent-type transport complexity, using intrinsic invariants only
    situationally where they cleanly eliminate invalid states (such as LCF-style opaque theorem
    constructors and Lean's termination obligations).
  - **Separate proof modules (dogfooding):** compiler theorems live in dedicated proof modules
    separated from executable code and never imported by executable layers.
  - **Explicit TCB & LLVM backend:** emits **textual LLVM IR** validated and compiled via standard
    LLVM tooling against a minimal C/OS runtime shim—delivering native performance, hardware
    overflow traps, and alias optimization without C++ compiler-API bindings. The trusted computing
    base outside Lean proofs is continuously cross-checked via differential testing against the
    Lean Core IR reference interpreter, sanitizers, and deterministic leak checks.

---

## Status

All high-level architectural pillars are locked. Concrete grammar, typing/lifetime/layout rules,
Core IR, and staged compiler milestones (implemented vs. locked upcoming stages) live in
[SPEC.md](SPEC.md).
