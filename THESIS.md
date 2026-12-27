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
   boundaries, totality in Layers 1 & 2, and—in Layer 1 (`core`)—proofs that arithmetic overflow,
   division by zero, and array indexing cannot trap.
2. **Explicit values for expected external failures:** operations that can fail due to external
   data or the environment (malformed UTF-8 from C, missing files, user-input parsing, untrusted
   lookups) return `Result` or `Maybe` rather than substituting sentinel values or aborting.
3. **Immediate runtime trap for unproved invariant violations:** in code without formal no-trap
   proofs (Layers 2 & 3), integer overflow, division by zero, invalid shifts, out-of-bounds
   indexing, `Float` `NaN`/`±Inf`, stack/heap exhaustion, and failed assertions trap immediately.
4. **No silent failures:** no silent integer wrapping, no silent narrowing truncation, no silent
   `U+FFFD` replacement at FFI boundaries, and no undefined behavior in safe code. (Explicit
   wrapping or lossy conversions exist only as named functions.)

---

## Defining Pillars

- **Purpose.** An agent-first, formally verifiable, pure functional systems language with
  predictable ownership, zero tracing GC, and native performance.
- **Evaluation.** Strict, with immutable values. Mutation exists only under the hood when the
  compiler updates uniquely owned (affine) storage in place.
- **Lean surface syntax.** A minimal ML/Elm-inspired syntax using lightweight Elm-style
  indentation (`let`/`in`, `case`, and guards—no `where`), algebraic data types, immutable record
  updates, syntactic data-first `|>` pipelines, and explicit lambdas without implicit partial
  application.
  - **No type classes or user-defined operator overloading.** No instance resolution, superclasses,
    coherence rules, or numeric defaulting. Standard arithmetic and comparison operators (`+`, `-`,
    `*`, `/`, `%`, `<`, `<=`, `>`, `>=`) are compiler-defined exclusively on built-in primitive
    numbers (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`) and SIMD vectors
    (`Vec2`, `Vec3`, `Vec4`)—following Zig/Odin—and strictly forbidden on user structs/ADTs.
    Equality (`==`) is opt-in (`deriving (Eq)`), ordering is explicit (`deriving (Ord)`), and
    `Float`/`Float32`/`Vec*` are strictly **finite-only** (no `NaN`, no `±Inf`) so equality and
    ordering stay clean and total.
  - **Exhaustive conditionals only.** Structural pattern matching is statically exhaustive with no
    fall-through; guards must be self-contained and syntactically exhaustive.
- **Types & compilation.** Global Hindley–Milner type inference (simple types + rank-1
  polymorphism, no dependent types in the executable language) with **whole-program
  monomorphization** (no polymorphic recursion). Read-only lifetimes erase completely before
  monomorphization and before formal verification. Inference applies globally—including top-level
  exports and `core` functions—whenever a single principal type exists (ordinary types, built-in
  `Eq`, and `Affine`/`Linear` kind usage); explicit annotations are required only where no unique
  answer can be inferred (`record`/`data` lifetimes, 2+-input return lifetime ties, and
  higher-ranked lifetimes). Whenever a signature *is* written, it is enforced strictly with no
  hidden inferred constraints.
- **Affine ownership & read-only lifetimes.**
  - Ordinary values are **affine by default** (single owner, move semantics, deterministic scope
    drops, zero-check in-place reuse).
  - First-class **read-only borrows (`&'a T`)** are covariant, conflict-free, returnable, and
    storable in data structures—with no `&mut` aliasing complexity.
  - **Explicit cost of copying:** scalars and read-only borrows copy implicitly; heap-owning data
    requires an explicit copy so allocations are never hidden.
  - **Centralized ownership & pay-as-you-go stdlib heaps over global GC/RC:** no compiler-wide
    Perceus runtime and no global tracing GC (avoiding LLVM stack maps, safepoints, and
    cross-heap taint). Specialized graphs, pools, and cyclic data structures live in isolated
    pay-as-you-go container heaps on top of the affine core (`Arena a` / `ArenaId a` with runtime
    handle-identity verification, linear-capable generational `SlotMap a` / opaque `SlotId a` +
    `SecondaryMap a b`, and localized compacting `GcArena a` / `GcId a`) so specialized workloads
    stay isolated and easy to verify.
- **Layered parallelism & structured concurrency:**
  - **Layers 1 & 2 (`core`/`pure`):** deterministic scoped fork-join (`Par.join`, `Par.map`)
    sharing read-only `&'a T` across cores with zero `Arc` and unchanged HOL semantics.
  - **Layer 3 (`shell`):** structured concurrency (`Task.scope`, `Task.spawn`) + split linear
    channel endpoints (`Channel`, `Oneshot`, `ReqChannel`) with **no `async`/`await` function
    coloring**—moving affine values zero-copy across tasks, sharing outer `&'a T` without `Arc`,
    preventing double-close/send-after-close/forgotten-reply at compile time, and supporting
    single-owner actors as a library pattern on top of OS threads (with optional stackful green
    threads later).
- **Linear resources & no algebraic effects.**
  - OS/IO resources and capabilities are **linear types** that cannot be implicitly dropped and
    must be explicitly discharged on every path.
  - Side-effect permission and sequencing use linear capability tokens in Layer 3 rather than
    algebraic effects, avoiding effect rows, evidence tables, and unwinding-past-linear-handle
    hazards.
  - **Single function arrow (`->`):** closures may accept linear parameters but cannot capture
    linear values from an enclosing scope.
- **Compiler-enforced 4-layer architecture & totality.** Every module declares its layer, and the
  compiler enforces both allowed constructs and a strict import DAG:
  1. **`core` (Layer 1 — Verified Pure Logic):** Pure, total, zero IO/FFI, and **strictly
     trap-free** via formal proofs. Imports only `core`. Holds domain logic where theorems are
     simpler than or independent of the implementation.
  2. **`pure` (Layer 2 — Spec-Light Pure Logic):** Pure, total, zero IO/FFI, with immediate runtime
     traps for unproved ops. Imports `core` and `pure`. Holds pure formatting, help text, and
     wire-contract tables where full behavioral specs would be tautological; may optionally carry
     separate lightweight structural/safety proofs (e.g., display safety, unique keys, encoder
     infallibility) without mandatory trap-freedom VCs.
  3. **`shell` (Layer 3 — Thin IO Orchestration):** Allows `partial` recursion and linear IO
     capabilities; forbids `foreign` declarations. Imports `core`, `pure`, `shell`, and `ffi`.
  4. **`ffi` (Layer 4 — Minimal C/OS FFI):** Strict leaf layer (imports nothing; importable only
     by `shell`). Only layer allowed `foreign` declarations and tiny C/OS shims; validates
     external data at the boundary.
- **Formal verification & trap upgrading.** Specifications and proofs live in **separate Isar-style
  HOL files** beside Layer 1 `core` modules (mandatory trap-freedom VCs and behavioral proofs) and
  optionally beside Layer 2 `pure` modules (lightweight structural/safety properties only),
  verified by Xylem's own small LCF-style HOL kernel (avoiding Isabelle's silent partiality and
  UTF-8 warts, with SMT/ATP automation planned later). Potentially trapping operations in `core`
  automatically generate proof obligations checked against preconditions—upgrading runtime traps
  into compile-time guarantees with no escape hatch.
- **Verified compiler core & backend.** Implemented and **formally verified in Lean 4**
  (CompCert-style extrinsic soundness and semantic-preservation theorems across the compiler's
  Core pipeline up to Core IR and the built-in LCF HOL kernel):
  - **Extrinsic proofs by default:** executable ASTs, IRs, and passes remain plain, non-indexed
    data structures to avoid dependent-type transport complexity, using intrinsic invariants only
    situationally where they cleanly eliminate invalid states (such as LCF-style opaque `Thm`
    constructors in the HOL kernel and Lean's required termination obligations).
  - **Separate proof modules (dogfooding):** compiler theorems live in dedicated `Xylem/Proofs/`
    files separated from executable `Xylem/Core/` and `Xylem/Pure/` code and are never imported by
    executable layers.
  - **Explicit TCB & LLVM backend:** emits **textual LLVM IR (`.ll`)** validated and compiled via
    `opt`/`clang` against a minimal C/OS runtime shim—delivering native performance, hardware
    overflow traps, and `noalias` optimization without C++ `libLLVM` bindings. The trusted
    computing base outside Lean proofs (`LlvmEmit` → `opt`/`clang` and `runtime/xylem_rt.c`) is
    continuously cross-checked via differential testing against the Lean Core IR reference
    interpreter, `ASan+UBSan`, and leak checks.

---

## Status

High-level design pillars are locked. Concrete v1 grammar, typing/lifetime rules, Core IR, and
staged compiler milestones are locked in [SPEC.md](SPEC.md).
