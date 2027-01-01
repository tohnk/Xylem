# Xylem

A lean, agent-first, formally verifiable pure functional systems language.

Xylem is a fresh rewrite succeeding Ruskell: Hindley–Milner types without type classes, affine
ownership with first-class read-only lifetimes (`&'a T`), linear capability/resource types (no
algebraic effects, no Perceus GC/RC), compiler-enforced 4-layer architecture (`core` / `format` /
`shell` / `ffi`), direct LLVM IR codegen, and separate Isar-style HOL specifications and proofs.

See [THESIS.md](THESIS.md) for the high-level design philosophy and [SPEC.md](SPEC.md) for the
concrete v1 language and compiler specification.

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

Use `xylem verify --coverage` to preview strict checks. When ready, add to `xylem.toml`:

```toml
[verify]
no_traps_in_core = true
```

Now `divide` must guard or prove its inputs safe, even though no theorem mentions it.
Strict mode adds trap-freedom checks for all project `core` functions, including private
helpers. It does not require a hand-written theorem per function or prove the whole program
meets its intended specification.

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
  `Std.Int.abs` is conditional: its caller must rule out `Int.minValue`. The `std` target
  measures the whole standard library on this basis, not just the modules a project uses.
- **Blockers** include source locations and check kinds. Each unproven public function is
  attributed to its first blocker, so one check can account for several functions.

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
