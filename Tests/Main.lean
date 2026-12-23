import Xylem.Core.Span
import Xylem.Core.Layer
import Xylem.Core.Int64
import Xylem.Core.Compile
import Xylem.Pure.Diag
import Xylem.Pure.LlvmSmoke
import Xylem.Pure.LlvmEmit
import Xylem.Shell.Toolchain

open Xylem.Core
open Xylem.Pure
open Xylem.Shell

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL: {label}"

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def testUnitCore : IO Unit := do
  -- Span & Layer
  let p1 : Pos := { offset := 0, line := 1, col := 1 }
  let p2 : Pos := { offset := 10, line := 1, col := 11 }
  let merged := Span.merge (Span.point p1) (Span.point p2)
  expect "span merge start" (merged.startPos == p1)
  expect "span merge end" (merged.endPos == p2)
  expect "core imports core" (Layer.canImport .core .core)
  expect "core forbids pure" (!(Layer.canImport .core .pure))
  expect "pure imports core" (Layer.canImport .pure .core)
  expect "pure forbids shell" (!(Layer.canImport .pure .shell))
  expect "shell imports ffi" (Layer.canImport .shell .ffi)
  expect "ffi forbids core" (!(Layer.canImport .ffi .core))
  expect "ffi forbids ffi" (!(Layer.canImport .ffi .ffi))
  let d : Diag := { severity := .error, file := "demo.xy", span := merged, message := "boom" }
  expect "diag format" (d.format == "demo.xy:1:1: error: boom")

  -- Int64 Euclidean & overflow boundaries
  expect "ediv -7 / 2 == -4" (i64EDiv (-7) 2 == .ok (-4))
  expect "emod -7 % 2 == 1" (i64EMod (-7) 2 == .ok 1)
  expect "ediv -7 / -2 == 4" (i64EDiv (-7) (-2) == .ok 4)
  expect "emod -7 % -2 == 1" (i64EMod (-7) (-2) == .ok 1)
  expect "emod -1 % 10 == 9" (i64EMod (-1) 10 == .ok 9)
  expect "ediv -1 / i64Min == 1" (i64EDiv (-1) i64Min == .ok 1)
  expect "emod -1 % i64Min == i64Max" (i64EMod (-1) i64Min == .ok i64Max)
  expect "ediv i64Min / -1 traps" (i64EDiv i64Min (-1) == .trap .intOverflow)
  expect "emod i64Min % -1 traps" (i64EMod i64Min (-1) == .trap .intOverflow)
  expect "ediv 1 / 0 traps" (i64EDiv 1 0 == .trap .divByZero)
  expect "add i64Max + 1 traps" (i64Add i64Max 1 == .trap .intOverflow)
  expect "neg i64Min traps" (i64Neg i64Min == .trap .intOverflow)

private def assertReject (name : String) (src : String) (expectedSubstr : String) : IO Unit := do
  match compileToCore src with
  | .ok _ =>
    throw <| IO.userError s!"FAIL [{name}]: expected compile error containing `{expectedSubstr}`, but succeeded"
  | .error e =>
    if !containsSubstr e.message expectedSubstr then
      throw <| IO.userError s!"FAIL [{name}]: expected error containing `{expectedSubstr}`, got:\n  {e.message}"

private def runDifferentialCase (tc : Toolchain) (name : String) (src : String)
    (expectedEval : EvalResult) : IO Unit := do
  let prog <-
    match compileToCore src with
    | .ok p => pure p
    | .error e =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected compile error at {e.span.startPos.line}:{e.span.startPos.col}: {e.message}"

  let evalRes := evalMain prog
  if evalRes != expectedEval then
    throw <| IO.userError s!"FAIL [{name}]: Core Eval returned {repr evalRes}, expected {repr expectedEval}"

  let outDir : System.FilePath := "out/m1_diff"
  IO.FS.createDirAll outDir
  let llPath := outDir / s!"{name}.ll"
  let rtPath : System.FilePath := "runtime/xylem_rt.c"
  IO.FS.writeFile llPath (emitLlvmModule prog true)

  match <- verifyLlvmIr tc llPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [{name}]: opt verify failed:\n{err}"

  let modes : List (String × Array String) :=
    [ ("O3", #["-O3"])
    , ("asan", #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    ]

  for (modeName, flags) in modes do
    let binPath := outDir / s!"{name}_{modeName}"
    match <- compileLlvmIr tc llPath [rtPath] binPath flags with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [{name}/{modeName}]: clang failed:\n{err}"

    let runOut <- IO.Process.output { cmd := binPath.toString, args := #[] }
    match evalRes with
    | .ok val =>
      let expectedStdout := s!"{val.render}\n"
      if runOut.exitCode != 0 then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: expected exit 0, got {runOut.exitCode}\nstderr: {runOut.stderr}"
      if runOut.stdout != expectedStdout then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: stdout mismatch: got `{runOut.stdout}`, expected `{expectedStdout}`"
    | .trap reason =>
      if runOut.exitCode == 0 then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: expected non-zero trap exit, got 0 (stdout: `{runOut.stdout}`)"
      let expectedTrap := s!"xylem trap: {reason.message}"
      if !containsSubstr runOut.stderr expectedTrap then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: stderr mismatch: expected `{expectedTrap}`, got `{runOut.stderr}`"
    | other =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected eval outcome {repr other}"

private def testRejections : IO Unit := do
  assertReject "tab_rejected"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n\t1\n"
    "tab characters are not allowed"

  assertReject "int_lit_overflow"
    "pure module M exposing (main)\n\nmain : Int\nmain = 9223372036854775808\n"
    "exceeds signed 64-bit range"

  assertReject "non_assoc_eq"
    "pure module M exposing (main)\n\nmain : Bool\nmain = 1 == 1 == True\n"
    "non-associative"

  assertReject "non_assoc_lt"
    "pure module M exposing (main)\n\nmain : Bool\nmain = 1 < 2 < 3\n"
    "non-associative"

  assertReject "core_requires_sig_private"
    "core module M exposing (main)\n\nhelper x = x + 1\n\nmain : Int\nmain = helper 1\n"
    "explicit type signature required"

  assertReject "export_requires_sig"
    "pure module M exposing (main)\n\nmain = 42\n"
    "explicit type signature required on exported function"

  assertReject "unused_let"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  let x = 1\n  in 2\n"
    "unused binding `x`"

  assertReject "unused_param"
    "pure module M exposing (main)\n\nf : Int -> Int\nf x = 42\n\nmain : Int\nmain = f 1\n"
    "unused binding `x`"

  assertReject "refutable_let"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  let True = True\n  in 1\n"
    "refutable boolean pattern"

  assertReject "refutable_param"
    "pure module M exposing (main)\n\nf : Int -> Int\nf 0 = 1\n\nmain : Int\nmain = f 0\n"
    "refutable integer pattern"

  assertReject "non_exhaustive_bool"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case True of\n    True -> 1\n"
    "missing `False`"

  assertReject "non_exhaustive_int"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case 1 of\n    0 -> 10\n    1 -> 20\n"
    "catch-all arm is required"

  assertReject "guard_missing_otherwise"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case\n    | 1 < 2 -> 10\n"
    "final branch must be `| otherwise -> ...`"

  assertReject "guard_early_otherwise"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case\n    | otherwise -> 10\n    | 1 < 2 -> 20\n"
    "`otherwise` must be the final guard branch"

  assertReject "no_partial_application"
    "pure module M exposing (main)\n\nadd : Int -> Int -> Int\nadd a b = a + b\n\nmain : Int\nmain = add 1\n"
    "expects 2 argument(s), got 1"

  assertReject "typed_hole_reports_type"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  let n = 7\n  in n + _?gap\n"
    "expected type: Int"

  assertReject "ffi_rejects_fn"
    "ffi module Native exposing (main)\n\nmain : Int\nmain = 1\n"
    "`ffi` modules may only contain `foreign`"

  assertReject "type_mismatch"
    "pure module M exposing (main)\n\nmain : Int\nmain = True + 1\n"
    "type mismatch"

private def testDifferentialSuite (tc : Toolchain) : IO Unit := do
  -- 1. Arithmetic, comments, hex/underscore literals, negative arg parens
  runDifferentialCase tc "arith_basic"
    "core module Arith exposing (main)\n\n-- line comment\n{- nested {- block -} comment -}\nsub : Int -> Int -> Int\nsub a b = a - b\n\nmain : Int\nmain = 0xFF + 1_000 - 2 * 3 + sub 10 (-5)\n"
    (.ok (.int (255 + 1000 - 6 + 15)))

  -- 2. Euclidean div & mod across negative dividend, negative divisor, and i64Min corner cases
  runDifferentialCase tc "euclid_neg_div_pos"
    "core module Euclid1 exposing (main)\n\nmain : Int\nmain = ((-7) / 2) * 100 + ((-7) % 2) * 10 + ((-1) % 10)\n"
    (.ok (.int (-400 + 10 + 9)))

  runDifferentialCase tc "euclid_neg_div_neg"
    "core module Euclid2 exposing (main)\n\nmain : Int\nmain = ((-7) / (-2)) * 10 + ((-7) % (-2))\n"
    (.ok (.int 41))

  runDifferentialCase tc "euclid_i64min_divisor_neg1"
    "core module EuclidMin1 exposing (main)\n\nmain : Int\nmain =\n  let m = -9223372036854775808\n      q = (-1) / m\n      r = (-1) % m\n  in case q == 1 && r == 9223372036854775807 of\n    True -> 1\n    False -> 0\n"
    (.ok (.int 1))

  runDifferentialCase tc "euclid_i64min_self_and_plus1"
    "core module EuclidMin2 exposing (main)\n\nmain : Int\nmain =\n  let m = -9223372036854775808\n      ok1 = (m / m == 1) && (m % m == 0)\n      ok2 = ((m + 1) / m == 1) && ((m + 1) % m == 1)\n      ok3 = (9223372036854775807 / m == 0) && (9223372036854775807 % m == 9223372036854775807)\n  in case ok1 && ok2 && ok3 of\n    True -> 7\n    False -> 0\n"
    (.ok (.int 7))

  -- 3. Short-circuiting && and || must NOT evaluate trapping RHS
  runDifferentialCase tc "short_circuit"
    "pure module Sc exposing (main)\n\nmain : Bool\nmain =\n  let a = False && (1 / 0 == 0)\n      b = True || (1 / 0 == 0)\n      c = not a && b\n  in c\n"
    (.ok (.bool true))

  -- 4. Nested let, shadowing, ignored _name, HM-inferred private helper in `pure module`
  runDifferentialCase tc "nested_let_and_hm_helper"
    "pure module Nested exposing (main)\n\nscale x k = x * k\n\nmain : Int\nmain =\n  let _unused = 999\n      _ = 123\n      a =\n        let b = 3\n            b = b + 4\n        in scale b 2\n      c = a + 6\n  in c\n"
    (.ok (.int 20))

  -- 5. Syntactic data-first |> and tighter-than-== precedence (including `|> not`)
  runDifferentialCase tc "pipe_data_first"
    "core module Pipe exposing (main)\n\nsub : Int -> Int -> Int\nsub a b = a - b\n\nmul : Int -> Int -> Int\nmul a b = a * b\n\nmain : Bool\nmain = (10 |> sub 3 |> mul 4) == 28 && (10 |> sub 3 == 7) && (False |> not)\n"
    (.ok (.bool true))

  -- 5b. Case with i64Min literal pattern and non-taken trapping branch
  runDifferentialCase tc "case_i64min_and_nontaken_trap"
    "pure module CaseEdge exposing (main)\n\ncheck : Int -> Int\ncheck x =\n  case x of\n    -9223372036854775808 -> 42\n    0 -> 1 / 0\n    _ -> 99\n\nmain : Int\nmain = check (-9223372036854775808)\n"
    (.ok (.int 42))

  -- 6. Case on Int + guarded arm + nested scrutinee-less case + Unit return
  runDifferentialCase tc "case_and_guards"
    "core module Guards exposing (main)\n\nclassify : Int -> Int\nclassify x =\n  let d = x - 10\n  in case\n    | d < 0     -> -1\n    | d == 0    -> 0\n    | otherwise -> 1\n\nscore : Int -> Int\nscore n =\n  case n of\n    -1 -> 100\n    0  -> 200\n    k\n      | k > 10    -> k * 2 + classify k\n      | otherwise -> k + classify k\n\nmain : Int\nmain = score (-1) + score 0 + score 5 + score 15\n"
    (.ok (.int (100 + 200 + (5 + (-1)) + (30 + 1))))

  runDifferentialCase tc "unit_main"
    "pure module UnitMod exposing (main)\n\nmain : Unit\nmain =\n  case () == () of\n    True -> ()\n    False -> ()\n"
    (.ok .unit)

  -- 7. Recursion, mutual recursion, and tail recursion
  runDifferentialCase tc "recursion_and_mutual"
    "core module Rec exposing (main)\n\nfib : Int -> Int\nfib n =\n  case n of\n    0 -> 0\n    1 -> 1\n    k -> fib (k - 1) + fib (k - 2)\n\nisEven : Int -> Bool\nisEven n =\n  case n of\n    0 -> True\n    k -> isOdd (k - 1)\n\nisOdd : Int -> Bool\nisOdd n =\n  case n of\n    0 -> False\n    k -> isEven (k - 1)\n\nsumTo : Int -> Int -> Int\nsumTo n acc =\n  case n == 0 of\n    True  -> acc\n    False -> sumTo (n - 1) (acc + n)\n\nmain : Int\nmain =\n  let f = fib 15\n      s = sumTo 100 0\n  in case isEven 20 && not (isOdd 20) of\n    True  -> f + s\n    False -> 0\n"
    (.ok (.int (610 + 5050)))

  -- 8. All runtime traps must match identically between Core Eval and -O3 / ASan+UBSan binaries
  runDifferentialCase tc "trap_add_overflow"
    "pure module T1 exposing (main)\n\nmain : Int\nmain = 9223372036854775807 + 1\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_sub_overflow"
    "pure module T2 exposing (main)\n\nmain : Int\nmain = (-9223372036854775808) - 1\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_mul_overflow"
    "pure module T3 exposing (main)\n\nmain : Int\nmain = 3037000500 * 3037000500\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_neg_i64min"
    "pure module T4 exposing (main)\n\nmain : Int\nmain =\n  let m = -9223372036854775808\n  in -m\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_div_zero"
    "pure module T5 exposing (main)\n\nmain : Int\nmain = 10 / 0\n"
    (.trap .divByZero)

  runDifferentialCase tc "trap_mod_zero"
    "pure module T6 exposing (main)\n\nmain : Int\nmain = 10 % 0\n"
    (.trap .divByZero)

  runDifferentialCase tc "trap_div_i64min_neg1"
    "pure module T7 exposing (main)\n\nmain : Int\nmain = (-9223372036854775808) / (-1)\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_mod_i64min_neg1"
    "pure module T8 exposing (main)\n\nmain : Int\nmain = (-9223372036854775808) % (-1)\n"
    (.trap .intOverflow)

def main : IO UInt32 := do
  testUnitCore
  testRejections
  let tc <- match <- discoverToolchain with
    | .ok tc => pure tc
    | .error err => throw <| IO.userError s!"toolchain discovery failed: {err}"
  testDifferentialSuite tc
  IO.println "All Milestone 1 tests passed (unit + 18 rejection + 20 differential x [-O3, ASan+UBSan])."
  return 0
