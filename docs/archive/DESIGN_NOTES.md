> **Archived (2026-12-28):** All design decisions in this working document have been finalized and locked into [SPEC.md](../../SPEC.md) (Stages 4–9) and [THESIS.md](../../THESIS.md). Kept here as historical design rationale only.

# Xylem — Exploratory Design Notes

Working notes for candidate design directions discussed in conversation before locking them into [SPEC.md](SPEC.md) or implementing them.

---

## 1. Generation-Tracked + Bit-Packed Handles (`ArenaId`, `SlotId`, `GcId`)

**Status:** Probable direction — adopting **both** ideas together (user-facing Xylem API stays unchanged because handles are abstract and `SlotId` is opaque):
- **Generation tracking (*what* safety data is stored):** Already implemented in `SlotMap` and `SecondaryMap` (paired with container `uid`s) — keep this safety model.
- **Compiler-managed bit packing (*how* that data is stored):** Pack the handle fields (`uid`, `idx`, `gen`) into smaller bit widths inside the compiler/runtime to cut memory footprint and improve CPU cache density without exposing manual bit manipulation to user code.

### Two Distinct Safety Checks
Handle safety combines two independent runtime checks (on top of compile-time element typing `a`):
1. **Unique ID (`uid`):** Identifies *which* container instance owns the handle. Prevents silently mixing handles between two containers of the same type (e.g., two `SlotMap Enemy` or `Arena Node` instances), validates `SecondaryMap` ownership (`xylem_rt.c`), and invalidates pre-compaction `GcId`s after `GcArena.compact`.
2. **Generation counter (`gen`):** Tracks how many times an individual `SlotMap` slot has been deleted and reused. Catches stale/ABA handles deterministically after slot reuse.

### Current Baseline (Verified in `Xylem/Pure/LlvmEmit.lean` & `runtime/xylem_rt.c`)
- `ArenaId a`, `GcId a`: `{ i64 uid, i64 idx }` — **16 bytes**
- `SlotId a`: `{ i64 uid, i64 idx, i64 gen }` — **24 bytes** (`SlotMap.gens` stores `int64_t` per slot)

**Motivation:** The runtime comparison itself is negligible on modern CPUs (branch-predicted ~100% on valid code), but at game/ECS scale (e.g., 1M handles stored in arrays/structs), 24-byte `SlotId`s use 24 MB (~2.6 handles per 64-byte cache line) vs. 8 MB (8 per cache line) at 8 bytes.

### Ruled-Out Alternative
- **Rank-2 lifetime branding (`forall 'id.` / `Arena.with`):** Eliminates the runtime `uid`, but forces callback-scoped inversion of control (arenas cannot be freely returned or stored in structs like `GameWorld`), breaks rank-1 HM inference, complicates Lean proofs, and *still* requires runtime generation/epoch checks for `SlotMap` deletion and `GcArena` compaction.

### Chosen Direction: Compiler-Managed Bit-Packed Handles (Keeping `uid` + `gen`)
All bit layout and shift/mask unpacking stay completely internal to the compiler and C runtime—user code never touches raw bits.

- **`ArenaId a` & `GcId a` (default) → 8 bytes (`u64`, 1 register):**
  ```text
  [ 32 bits: uid (4.29B arenas/compactions) | 32 bits: idx (4.29B items) ]
  ```
- **`SlotMap a` / `SlotId a` (default) → 16 bytes (`{ u64 uid, u32 gen, u32 idx }`):**
  ```text
  [ 64 bits: uid (never exhausts) ] [ 32 bits: gen (4.29B) | 32 bits: idx (4.29B) ]
  ```
  - 33% smaller than today's 24-byte `SlotId`, halves `SlotMap.gens` from 8 B to 4 B per slot, requires zero bit-shifting, and never hits a surprise map-creation trap in long-running processes (matches Xylem's `Int` = `i64` default, `Int32` opt-in philosophy).
- **`CompactSlotMap a` / `CompactSlotId a` (opt-in) → 8 bytes (`u64`, 1 register):**
  ```text
  [ 16 bits: uid (65,535 maps) | 24 bits: gen (16.7M reuses/slot) | 24 bits: idx (16.7M slots) ]
  ```
  - Explicit opt-in for hot, long-lived game/ECS tables where 8-byte cache density matters and total map creations stay well below 65,535 (can optionally expose `tryNew : Unit -> Maybe (CompactSlotMap a)` or trap loudly on overflow).
  - Keeps full `uid` + `gen` safety with single-instruction `==` and `compare`.

### Overflow Guarantee (No Silent Wraparound Anywhere)
Every packed width limit is checked deterministically—neither the 16-byte default nor the 8-byte opt-in can ever silently wrap and alias stale data:
- **UID cap exceeded** (`CompactSlotMap` past `16-bit` max, `Arena`/`GcArena` past `32-bit` max): **trap immediately**.
- **Slot index cap exceeded** (`24-bit` or `32-bit` max): **trap immediately** on `insert`/`alloc`.
- **Per-slot generation cap exceeded on `remove`** (`24-bit` or `32-bit` max): **retire that slot** (move out and drop the element immediately, mark `occupied = 0`, and do not push `idx` back onto the freelist; the cell's backing storage is freed when the `SlotMap` itself is dropped/drained). This avoids crashing a game when one hot slot hits 16.7M reuses under a LIFO freelist.
- **Freelist improvement:** Prefer a **FIFO ring queue** over the current LIFO `free_stack` (`runtime/xylem_rt.c`) so high-churn insert/remove loops spread generation increments evenly across free slots rather than hammering slot `0`.

### Alternative Kept for Comparison (If 8-Byte `SlotId` + Unlimited Maps Is Prioritized)
- **Drop-UID generation-tracked `SlotId` (`{ u32 idx, u32 gen }`, 8 bytes — Rust `slotmap` style):**
  - 8 bytes, 4.29B slots, 4.29B generations/slot (retire slot on overflow instead of wrapping), unlimited `SlotMap` creations.
  - Tradeoff: drops runtime wrong-map protection when two `SlotMap`s store the *exact same* element type (and weakens `SecondaryMap` cross-map checks), relying instead on zero-cost single-field `data` wrappers to distinguish same-type pools at compile time. Note that `GcId` would still need a `u32` compaction epoch regardless.

---

## 2. Zero-Copy Decoupled FFI Buffer Views (`&Array T` & Owned `Array T` Across Layer 4 `ffi`)

**Status:** Probable direction — symmetric decoupled `(ptr, len)` views for **both** directions (Xylem → C read-only, and C → Xylem zero-copy affine fill).

### Symmetric Decoupled Design (Never Exposes `XyArray *`)
Applies only to flat C-safe primitive elements (`Byte`, `Int`, `Int32`, `UInt32`, `UInt64`, `Float`, `Float32`, `Vec2`, `Vec4`, and future C-layout POD records — never Xylem heap types like `String` or `Maybe`):

1. **Xylem → C (read-only `&Array T`):**
   - Compiler lowers `&Array T` to a decoupled read-only view (`const T *ptr, int64_t len` — or a public 2-field C struct `{ const T *ptr; int64_t len; }`).
   - Zero copy, completely decoupled from Xylem's internal `XyArray` header (`len`, `cap`, `elem_size`, `data`), and unifies cleanly with future zero-copy slices (`Slice 'a T`).
   - **Audit rule:** C may read `ptr[0..len]` only synchronously during the `foreign` call and must never stash `ptr` past return.

2. **C → Xylem (zero-copy owned affine `Array T` fill):**
   - Xylem moves a uniquely **owned** affine `Array T` into the `foreign` call (works cleanly with `!buf` threading sugar, and Xylem's ownership checker statically guarantees zero active borrows during the call).
   - Compiler lowers it to a decoupled writable view (`T *ptr, int64_t len` / `{ T *ptr; int64_t len; }`) — C fills `ptr[0..len]` in place and never sees or touches the `XyArray` header, then ownership of `Array T` returns directly to Xylem (paired with any C scalar return like bytes written or errno).
   - **Safety boundary check:** For `Array Float` / `Array Float32` written by C, Xylem validates every element for finiteness (`no NaN/±Inf`) on return; for dynamic-size C outputs (e.g., decoding an image), callers either query size → allocate → fill, or use a copy-in runtime helper when needed.

### Implementation Guardrails Noted
- **Empty-array `NULL` safety:** `XyArray` currently sets `data = NULL` when `cap == 0` (`runtime/xylem_rt.c`). Lowering must substitute a non-null aligned static dummy pointer when `len == 0` so C11 `memcpy`/`memcmp` with `len == 0` is never UB.
- **2-field struct (`XyView`) vs. 2 separate C args:** Sub-detail to finalize at implementation time (a 2-field struct preserves 1-to-1 parameter counts and still passes in 2 registers on x86-64/ARM64).
- **`Vec3` stride note:** LLVM `<3 x float>` is 16-byte padded (not tightly packed 12-byte `float[3]`); GPU vertex buffers expecting 12-byte stride should pass `Array Float32` or explicit C-layout vertex structs.

---

## 3. Zero-Copy Slices (`Slice 'a a` & `StrSlice 'a`)

**Status:** Probable direction — Option 2: dedicated built-in lifetime-parameterized types (no automatic coercion magic).

### Design
- **Built-in types:** `Slice 'a a` (borrowed read-only window into an `Array a`) and `StrSlice 'a` (borrowed valid-UTF-8 read-only window into a `String`).
- **Representation:** 16-byte fat view `{ ptr, len }` pointing directly to `data + start`, **implicitly `Copy`** (matching `&'a T`), zero heap allocation, zero double indirection.
- **Clean HM inference & FFI unification:** Explicit conversion (`Array.asSlice &arr`, `Array.slice &arr start end`, `Slice.sub s start end`) avoids hidden coercions that would clash with global HM principal inference, and shares the exact same `(ptr, len)` ABI as Section 2's decoupled FFI buffer views (so sub-slices pass directly to C/GPU functions).
- **Both `trySlice` (`Maybe`) and trapping/`core`-VC `slice` (mirroring `Arena.tryGet` / `Arena.get`):**
  - `Array.trySlice` / `String.trySlice` / `Slice.trySub` / `StrSlice.trySub` → return `Maybe` (Tier 2: recoverable for untrusted/external offsets, no HOL VC needed).
  - `Array.slice` / `String.slice` / `Slice.sub` / `StrSlice.sub` → trap on OOB (or non-UTF-8 character boundary for strings) in Layers 2 & 3 (`pure`/`shell`), and emit mandatory bounds (+ UTF-8 boundary) HOL VCs in Layer 1 (`core`).
  - Always-safe string helpers (`String.trim`, `String.split`, etc.) construct valid `StrSlice 'a`s directly without failing.
  - *(Note: `StrSlice 'a` is not NUL-terminated at `ptr[len]`, reinforcing decoupled `(ptr, len)` FFI views.)*

---

## 4. Bit-Shift Semantics & Bit-Manipulation Companion Ops

**Status:** Probable direction — named module functions across all 5 integer types (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`), no `<<`/`>>` infix operators.

### Decisions
1. **Shift count type:** Always `Int` (`T -> Int -> T`, e.g. `UInt32.shl x 4`) so ordinary integer literals work without boilerplate conversions.
2. **Invalid shift count (`n < 0 || n >= bitWidth`):** Traps deterministically (`.invalidShift`) in Layers 2 & 3 (`pure`/`shell`) and emits a mandatory HOL VC (`0 <= n && n < bitWidth`) in Layer 1 (`core`) — matching [SPEC.md](SPEC.md) §5.3 (never C UB, never silent masking).
3. **Left shift (`shl`):** Pure bitwise shift (drops bits shifted off the top; traps *only* on invalid shift count `n`), matching `bitAnd`/`bitOr`/`bitXor`/`bitNot` and supporting bitmasks, hashes, PRNGs, and color packing.
4. **Right shift — uniform explicit naming across all integer types:**
   - Unsigned (`Byte`, `UInt32`, `UInt64`): `lshr` only (logical zero-fill; `ashr` does not exist on unsigned types).
   - Signed (`Int`, `Int32`): both `ashr` (arithmetic / sign-extending) and `lshr` (logical / zero-filling) — no ambiguous `shr` anywhere.
5. **Companion bit operations (single-instruction LLVM intrinsics):**
   - **Total bit counts (never trap, zero VCs):** `countOnes` (`ctpop`), `leadingZeros` (`ctlz`), `trailingZeros` (`cttz`) returning `Int`.
   - **Rotates:** `rotl`, `rotr` (`T -> Int -> T`, using `llvm.fshl`/`llvm.fshr`, with the same `0 <= n < bitWidth` check/VC).

---

## 5. Higher-Ranked Lifetimes (`forall 'a.` + Elision)

**Status:** Probable direction — Option 3: keep lifetime elision for simple callbacks, add explicit `forall 'a.` on function types when needed (lifetimes only, keeping HM type inference strictly rank-1).

### Design
- **Common cases stay elided:** `(&String -> Int) -> Int` (and optionally elided `(StrSlice -> Int) -> Int` / `(Slice a -> Int) -> Int` in parameter positions) continues to desugar cleanly as higher-ranked with zero boilerplate.
- **Explicit `forall 'a.` (or `forall 'a 'b.`) on function types in written signatures** unlocks:
  1. Callbacks accepting local lifetime-parameterized views (`(forall 'a. Slice 'a Byte -> Int) -> Int`).
  2. Callbacks returning a sub-borrow tied to their own local input (`(forall 'a. StrSlice 'a -> Maybe (StrSlice 'a)) -> Int`).
  3. Mixing outer caller lifetimes with fresh inner callback lifetimes (`&'cfg Config -> (forall 'line. &'cfg Config -> StrSlice 'line -> Int) -> Int`).
- **Scope of compiler impact:** Because lifetimes erase completely before monomorphization, Core IR, and HOL export (`SPEC.md` §4.2), this stays localized to `Parser.lean`, `TypeCheck.lean`, and `Ownership.lean` (no changes to `CoreIr`, `Eval`, `DropReuse`, `HolExport`, `HolKernel`, `LlvmEmit`, or `runtime/xylem_rt.c`).

---

## 6. Built-In Structural Constraints (`Eq`, `Ord`, `Hash`) & Stdlib Collections

**Status:** Probable direction — Approach 2 (tiny closed set of built-in unmodifiable constraints, still zero user-defined type classes) paired with ordinary `By` higher-order functions for custom orders/hashes.

### Design
- **Three fixed, unmodifiable compiler constraints:** `Eq`, `Ord`, `Hash` (strictly structural via `deriving (Eq, Ord, Hash)` — no custom `instance` blocks, no superclasses, no coherence/orphan issues).
  - Unannotated functions infer `Eq`/`Ord`/`Hash` globally wherever a unique principal type exists; written signatures state them explicitly (`Ord k =>`, `(Hash k, Eq k) =>`) obeying the zero-hidden-constraints rule.
  - Because Xylem performs whole-program monomorphization, generic collection ops inline directly to concrete hash/compare calls with zero function-pointer overhead.
- **Standard library collections & utilities written in Xylem (`.xy` modules on top of `Array`):**
  - `HashMap k v` / `HashSet k` *(requiring `(Hash k, Eq k) =>`)*
  - `BTreeMap k v` / `BTreeSet k` *(requiring `Ord k =>`)*
  - `Array.sort` *(requiring `Ord a =>`)*
- **Ordinary `By` escape hatches (no constraint customization):**
  - `Array.sortBy : Array a -> (&a -> &a -> Ordering) -> Array a` (and optional custom-hasher map constructor) take plain lambdas whenever a caller wants a non-default order or hash (e.g., sorting `Player`s by `score` instead of `name`, or case-insensitive string keys).
  - *Cleanup note:* Unify or reconcile the `Copy` (`T -> T -> Ordering`) vs. non-`Copy` (`&T -> &T -> Ordering`) signature mismatch in `T.compare` (`TypeCheck.lean`) so generic `Ord` / `sortBy` call sites stay uniform.
- **Formatting / `Show`:** Skip a `Show` constraint; use explicit named formatting functions (`Int.toString`, `MyType.format`) and optionally a compiler-generated `deriving (Debug)` strictly for diagnostic printing.

---

## 7. 4-Layer Audit Architecture (`core` / `format` / `shell` / `ffi`), Verification Workflow, & Multi-Module HOL Composition

**Status:** Probable direction — returning to the original `AuditLedger` (`Port WhyML Tool To Lean4`) audit-surface meaning of the 4 layers, renaming Layer 2 from `pure` to `format`, making auto-generated trap VCs opt-in rather than mandatory, and adding modular multi-module verification.

### 4 Layers as Audit-Surface Guidelines (Same Pure Total Language in Layers 1 & 2)
Layers 1 and 2 share the **exact same pure, total executable language** (no IO, no `partial`, no `ffi`). The distinction between them is the **audit surface and kind of logic**, not a different type system:

| Layer | Proposed Name | Allowed Imports | Role & Proof Profile |
| :--- | :--- | :--- | :--- |
| **Layer 1** | `core` | `core` | Pure, total domain logic where **non-tautological behavioral theorems** are valuable (parsers, roundtrips, state-machine invariants, game rules, compiler passes). |
| **Layer 2** | `format` *(renamed from `pure`)* | `core`, `format` | Pure, total **tautological / "definition-is-the-spec"** boundary logic closer to IO/UI (text/JSON formatting templates, help text, wire-contract tables, display/presentation adapters) where full behavioral specs would mostly restate the code; audited via review + snapshot/diff tests + optional lightweight structural proofs. |
| **Layer 3** | `shell` | `core`, `format`, `shell`, `ffi` | Thin imperative linear IO + `partial` orchestration. |
| **Layer 4** | `ffi` | *(none — strict leaf)* | Minimal C/OS FFI boundary (`foreign` declarations). |

### Verification & Precondition Policy
- **No mandatory auto-generated trap VCs on every operation:** "No silent failures" is already enforced at runtime via immediate loud traps (overflow, `/ 0`, OOB, `NaN`/`±Inf`, invalid handles) and explicit `Result`/`Maybe` for external failures. Authors/agents choose which behavioral `theorem`s to prove in `.hol` files across `core` (and optionally `format`), while retaining the existing VC generator in `HolExport.lean` as an **opt-in** directive (e.g., `check_no_traps <fn>` / `check_no_traps_module`) for high-assurance critical functions.
- **CLI workflow (Option A2 + `--verify` gate):** Keep `xylem build` / `xylem run` fast during development (keeping defensive runtime traps in `LlvmEmit.lean`), and run `xylem verify` (plus an optional `xylem build --verify` for CI/releases) as the verification gate.
- **Multi-module HOL composition (Option B1):** Verify modules bottom-up in topological DAG order via **Verified Interfaces** exporting proved `theorem`s, `requires` preconditions, and exported definitions (modular, cacheable, respects opaque exports).
- **`requires` enforcement (Option C3):** Any call to a `requires`-guarded function must prove the precondition in HOL; unverified `format`/`shell` callers can only call precondition-free `core` entry points (enforced by `xylem verify`).

---

## 8. Error-Handling Ergonomics (Prefix `try`, `defer`/`errdefer`, & Structured `IoError`)

**Status:** Probable direction — low-precedence prefix `try` (adopted from Alder's Elm-style design) + lexical `defer`/`errdefer` for linear resources in `shell` + structured `IoError` ADT.

### Decisions
1. **Low-precedence prefix `try` (instead of postfix `?`):**
   - Binds looser than function application and `|>` so pipelines stay flat with zero extra parentheses (`let raw = try Fs.readText path |> Result.mapError Io`).
   - Explicit error mapping via `|> Result.mapError Ctor` (no hidden `From` type-class conversions).
   - Purely syntactic desugaring inside `let` blocks into `case ... of Err e -> ... | Ok pat -> ...` (supporting `Result`, and optionally `Maybe` when returning `Maybe`).
2. **Lexical `defer` / `errdefer` in `shell` (for live linear resources):**
   - `errdefer <cleanup>` runs **only** on `Err` exits triggered by `try` while the linear resource is still live, disarming automatically once the normal path consumes the resource (e.g., `Db.commit tx`, `File.close f`, or returning the handle).
   - `defer <cleanup>` runs on every exit (both `Ok` and `Err`) while the resource is still live.
   - Because Xylem `let` blocks are strictly lexical (no arbitrary `return`/`goto`), `try` + `defer`/`errdefer` lowers cleanly into nested `case` branches verified by Xylem's existing linearity checker (no leaks, no double-close, zero silent failures).
   - *(Works seamlessly with `!token` threading when a `try` call returns `(tok, Result e a)` by extracting `tok` for active `errdefer` cleanup before returning `Err e`.)*
3. **Structured `IoError` ADT (replacing packed `Result Int ...`):**
   - Replace magic integer error encodings (`Err 0` = EOF, `Err > 0` = errno, `Err -(offset + 1)` = bad UTF-8 offset in `SPEC.md` §5.1) with an explicit ADT (e.g., `data IoError = Eof | InvalidUtf8 Int | NotFound | PermissionDenied | OsError Int`) for exhaustive, self-documenting `case` matching.

---

## Post-v1 Open Architectural Topics (Remaining)

4. **Compiler proof coverage (`Xylem/Proofs/`)** — auditing deep end-to-end proofs (`ModuleGraph`, `Maranget`, `Totality`, `DropReuse`) vs. helper-level gaps (`TypeCheck`, `Ownership` Region-Flow solver, `Lower`, `HolExport`).
5. **Project workflow & developer tooling** — project manifest, automatic module/stdlib resolution, `.xy` test runner, formatter, and LSP.
