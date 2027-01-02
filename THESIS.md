# Xylem — Thesis

Xylem is a strict, pure functional systems language with predictable ownership and cost.
**The path from a quick sketch to a verified program should not require a rewrite.** The
same four layers organize the first draft and the finished system. As the design settles,
authors can state the properties they rely on and have the compiler check them on every build.

Xylem succeeds Ruskell. It keeps the executable language small, drops Perceus reference
counting and algebraic effects, and puts formal verification within reach of both people and
coding agents. Its safety policy is **no silent failures**.

---

## Progressive Verification

**Proofs are optional to write, but mandatory to check.** Xylem separates three questions:

1. **What must every program satisfy?** From the first build, the compiler checks types,
   ownership, lifetimes, linear resource use, exhaustiveness, layer boundaries and termination
   in the pure layers. A sketch needs no proof files and gets no exemption from these rules.
2. **Which behaviors do we want to preserve?** Add a theorem beside the module as soon as a
   rule matters. Compilation checks the declared proofs of every module it loads, including
   imports. If a proof stops checking, the build fails. A declared `requires` contract also
   binds callers that have no proof file of their own.
3. **Must the entire domain layer be trap-free?** Strict mode is a separate, opt-in project
   policy. Every modeled trap check in project `core` code must pass, including checks in
   private helpers and at library calls. The compiler proves routine obligations automatically.
   Authors can preview outstanding checks before making them a build requirement. Runtime
   checks remain in place in either mode.

**Strict mode does not require a theorem per function, and a theorem does not require strict
mode.** Consider the [job broker](examples/job_broker/src/Core/Protocol.xy). Changing the
high-priority bonus from four to three preserves the proved bounds of one to four. But the
[theorem `priorityBonus_high`](examples/job_broker/src/Core/Protocol.hol) requires exactly
four, so even a default build rejects the change. Removing the theorem removes that guarantee.
Changes to specifications deserve the same review as changes to code.

A verification report must distinguish **unconditional**, **conditional** and **unproved**
claims. `Int.max` is trap-free for every pair of integers. A strict `core` caller of `Int.abs`
must first rule out `Int.minValue`. An unproved check is an open question, not evidence of a
bug. Complete trap coverage alone cannot tell us whether the broker awards the right bonus.

---

## Safety Hierarchy

Every failure mode belongs to the highest tier it can statically inhabit:

1. **Prevent errors at compile time wherever possible.** Use types, ownership and lifetimes
   to prevent use-after-free and other resource errors. Use proofs for properties the type
   system cannot express, without putting proof machinery into executable code.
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
  1. **`core` (Layer 1 — Domain Logic):** Pure, total, zero IO/FFI. Imports only `core`.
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
- **Separate proof files, one build.** Isar-style HOL proofs live in `.hol` files beside
  `core` or `format` modules. Xylem's LCF-style HOL kernel checks them. Verified interfaces
  carry proved theorems, preconditions and exposed definitions across module boundaries.
  Adding a proof does not change the executable language, data layout or runtime behavior.
- **Compiler verification in Lean 4.** Proving a property of a Xylem program and proving that
  the compiler preserves it are distinct tasks. Individual compiler passes have Lean proofs;
  end-to-end soundness and semantic preservation remain goals.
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

The architectural pillars are settled. This document states the current design rather than
tracking its history. See [Verification as you go](README.md#verification-as-you-go) for a
worked example and [SPEC.md](SPEC.md) for language rules, Core IR and compiler milestones.
