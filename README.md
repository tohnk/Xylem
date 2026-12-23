# Xylem

A lean, agent-first, formally verifiable pure functional systems language.

Xylem is a fresh rewrite succeeding Ruskell: Hindley–Milner types without type classes, affine
ownership with first-class read-only lifetimes (`&'a T`), linear capability/resource types (no
algebraic effects, no Perceus GC/RC), compiler-enforced 4-layer architecture (`core` / `pure` /
`shell` / `ffi`), direct LLVM IR codegen, and separate Isar-style HOL specifications and proofs.

See [THESIS.md](THESIS.md) for the high-level design philosophy and [SPEC.md](SPEC.md) for the
concrete v1 language and compiler specification.
