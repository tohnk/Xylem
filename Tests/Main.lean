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

private def leakEnv : Array (String × Option String) :=
  #[("XYLEM_CHECK_LEAKS", some "1")]

private def testUnitCore : IO Unit := do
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

private def assertRejectModules (name : String) (files : List (String × String))
    (expectedSubstr : String) : IO Unit := do
  match compileModulesToCore files with
  | .ok _ =>
    throw <| IO.userError s!"FAIL [{name}]: expected compile error containing `{expectedSubstr}`, but succeeded"
  | .error e =>
    if !containsSubstr e.message expectedSubstr then
      throw <| IO.userError s!"FAIL [{name}]: expected error containing `{expectedSubstr}`, got:\n  {e.message}"

private def runDifferentialModules (tc : Toolchain) (name : String)
    (files : List (String × String)) (expectedEval : EvalResult) : IO Unit := do
  let prog <-
    match compileModulesToCore files with
    | .ok p => pure p
    | .error e =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected compile error at {e.file}:{e.span.startPos.line}:{e.span.startPos.col}: {e.message}"

  let evalRes := evalMain prog
  if evalRes != expectedEval then
    throw <| IO.userError s!"FAIL [{name}]: Core Eval returned {repr evalRes}, expected {repr expectedEval}"

  let outDir : System.FilePath := "out/m3_diff"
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

    let runOut <- IO.Process.output { cmd := binPath.toString, args := #[], env := leakEnv }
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

private def runDifferentialCase (tc : Toolchain) (name : String) (src : String)
    (expectedEval : EvalResult) : IO Unit :=
  runDifferentialModules tc name [("<input>", src)] expectedEval

private def runNativeCase (tc : Toolchain) (name : String) (files : List (String × String))
    (cShims : List System.FilePath) (expectedStdout : String) : IO Unit := do
  let prog <-
    match compileModulesToCore files with
    | .ok p => pure p
    | .error e =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected compile error at {e.file}:{e.span.startPos.line}:{e.span.startPos.col}: {e.message}"

  let outDir : System.FilePath := "out/m3_native"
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
    match <- compileLlvmIr tc llPath (rtPath :: cShims) binPath flags with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [{name}/{modeName}]: clang failed:\n{err}"

    let runOut <- IO.Process.output { cmd := binPath.toString, args := #[], env := leakEnv }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"FAIL [{name}/{modeName}]: expected exit 0, got {runOut.exitCode}\nstderr: {runOut.stderr}"
    if runOut.stdout != expectedStdout then
      throw <| IO.userError s!"FAIL [{name}/{modeName}]: stdout mismatch: got `{runOut.stdout}`, expected `{expectedStdout}`"

private def testZeroCostRepresentations : IO Unit := do
  -- 1. Single-constructor single-field non-linear ADT -> bare `i64`, zero `xylem_alloc`
  let srcNodeId :=
    "core module Unboxed exposing (main)\n\n" ++
    "data NodeId = NodeId Int deriving (Eq, Ord)\n\n" ++
    "addId : NodeId -> NodeId -> NodeId\n" ++
    "addId (NodeId a) (NodeId b) = NodeId (a + b)\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let NodeId res = addId (NodeId 19) (NodeId 23)\n" ++
    "  in res\n"
  let prog <-
    match compileToCore srcNodeId with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [unboxed_check]: {e.message}"
  let ll := emitLlvmModule prog true
  expect "NodeId unboxed signature uses bare i64" (containsSubstr ll "define i64 @xy_fn_Unboxed_M_addId(i64 ")
  expect "NodeId program emits zero xylem_alloc calls" (!(containsSubstr ll "call ptr @xylem_alloc"))

  -- 2. Fieldless enum -> bare `i32`, zero `xylem_alloc`
  let srcEnum :=
    "core module EnumMod exposing (main)\n\n" ++
    "data Color = Red | Green | Blue deriving (Eq, Ord)\n\n" ++
    "toCode : Color -> Int\n" ++
    "toCode c =\n" ++
    "  case c of\n" ++
    "    Red -> 1\n" ++
    "    Green -> 2\n" ++
    "    Blue -> 3\n\n" ++
    "main : Int\n" ++
    "main = toCode Green\n"
  let progE <-
    match compileToCore srcEnum with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [enum_check]: {e.message}"
  let llE := emitLlvmModule progE true
  expect "Color fieldless enum uses bare i32" (containsSubstr llE "define i64 @xy_fn_EnumMod_M_toCode(i32 ")
  expect "Color program emits zero xylem_alloc calls" (!(containsSubstr llE "call ptr @xylem_alloc"))

  -- 3. Zero-check in-place record update emits `noalias` & zero `xylem_alloc` inside updater!
  let srcInPlace :=
    "core module InPlace exposing (main)\n\n" ++
    "record Point = { x : Int, y : Int }\n\n" ++
    "bumpX : Point -> Point\n" ++
    "bumpX p = { p | x = p.x + 1 }\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let p = bumpX (Point { x = 41, y = 9 })\n" ++
    "  in p.x\n"
  let progIp <-
    match compileToCore srcInPlace with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [inplace_check]: {e.message}"
  let llIp := emitLlvmModule progIp true
  expect "bumpX carries noalias on uniquely owned Point" (containsSubstr llIp "define ptr @xy_fn_InPlace_M_bumpX(ptr noalias ")
  let bumpBody := (llIp.splitOn "define ptr @xy_fn_InPlace_M_bumpX").getD 1 ""
  let bumpOnly := (bumpBody.splitOn "\n}").headD bumpBody
  expect "bumpX performs zero-check in-place update with zero xylem_alloc" (!(containsSubstr bumpOnly "call ptr @xylem_alloc"))

private def testRejections : IO Unit := do
  -- === Milestone 1 rejections ===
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

  assertReject "refutable_let_bool"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  let True = True\n  in 1\n"
    "refutable boolean pattern"

  assertReject "refutable_param_int"
    "pure module M exposing (main)\n\nf : Int -> Int\nf 0 = 1\n\nmain : Int\nmain = f 0\n"
    "refutable integer pattern"

  assertReject "non_exhaustive_bool"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case True of\n    True -> 1\n"
    "missing pattern `False`"

  assertReject "non_exhaustive_int"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case 1 of\n    0 -> 10\n    1 -> 20\n"
    "missing pattern `_`"

  assertReject "guard_missing_otherwise"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case\n    | 1 < 2 -> 10\n"
    "final branch must be `| otherwise -> ...`"

  assertReject "guard_early_otherwise"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  case\n    | otherwise -> 10\n    | 1 < 2 -> 20\n"
    "`otherwise` must be the final guard branch"

  assertReject "no_partial_application"
    "pure module M exposing (main)\n\nadd : Int -> Int -> Int\nadd a b = a + b\n\nmain : Int\nmain = add 1\n"
    "no implicit partial application"

  assertReject "typed_hole_reports_type"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  let n = 7\n  in n + _?gap\n"
    "expected type: Int"

  assertReject "ffi_rejects_fn"
    "ffi module Native exposing (main)\n\nmain : Int\nmain = 1\n"
    "may only contain `foreign`"

  assertReject "type_mismatch"
    "pure module M exposing (main)\n\nmain : Int\nmain = True + 1\n"
    "type mismatch"

  -- === Milestone 2 rejections ===
  assertReject "maranget_nested_maybe_missing"
    "core module M exposing (main)\n\nf : Maybe (Maybe Int) -> Int\nf x =\n  case x of\n    Nothing -> 0\n    Just (Just n) -> n\n\nmain : Int\nmain = f Nothing\n"
    "missing pattern `Just Nothing`"

  assertReject "maranget_tuple_missing"
    "core module M exposing (main)\n\ndata Color = Red | Blue\n\nf : (Bool, Color) -> Int\nf p =\n  case p of\n    (True, _) -> 1\n    (False, Red) -> 2\n\nmain : Int\nmain = f (True, Red)\n"
    "missing pattern `(False, Blue)`"

  assertReject "maranget_redundant_arm"
    "core module M exposing (main)\n\nf : Maybe Int -> Int\nf m =\n  case m of\n    Nothing -> 0\n    _ -> 1\n    Just n -> n\n\nmain : Int\nmain = f Nothing\n"
    "unreachable / redundant"

  assertReject "refutable_adt_let"
    "pure module M exposing (main)\n\nmain : Int\nmain =\n  let Just x = Just 1\n  in x\n"
    "refutable constructor pattern `Just`"

  assertReject "refutable_adt_lambda"
    "pure module M exposing (main)\n\napply : (Maybe Int -> Int) -> Maybe Int -> Int\napply f x = f x\n\nmain : Int\nmain = apply (\\(Just n) -> n) (Just 5)\n"
    "refutable constructor pattern `Just`"

  assertReject "eq_without_deriving"
    "core module M exposing (main)\n\ndata Secret = Secret Int\n\nmain : Bool\nmain = Secret 1 == Secret 1\n"
    "does not opt in to `Eq`"

  assertReject "eq_on_function_direct"
    "pure module M exposing (main)\n\nmain : Bool\nmain = (\\x -> x + 1) == (\\y -> y + 1)\n"
    "function types do not satisfy `Eq`"

  assertReject "eq_on_function_via_generic"
    "core module M exposing (main)\n\nsame : a -> a -> Bool\nsame x y = x == y\n\nmain : Bool\nmain = same (\\x -> x + 1) (\\y -> y + 1)\n"
    "do not satisfy `Eq`"

  assertReject "ord_without_deriving"
    "core module M exposing (main)\n\ndata Secret = Secret Int\n\nmain : Ordering\nmain = Secret.compare (Secret 1) (Secret 2)\n"
    "does not derive `Ord`"

  assertReject "polymorphic_recursion_rejected"
    "core module PolyRec exposing (main)\n\nbad : a -> Int\nbad x = bad (Just x)\n\nmain : Int\nmain = bad 1\n"
    "polymorphic recursion detected on `bad`"

  assertReject "no_partial_app_via_hof"
    "core module Hof exposing (main)\n\nadd : Int -> Int -> Int\nadd a b = a + b\n\napply : (a -> b) -> a -> b\napply f x = f x\n\nmain : Int\nmain = apply add 1\n"
    "no implicit partial application"

  assertReject "non_finite_float_literal"
    "pure module M exposing (main)\n\nmain : Float\nmain = 1.0e500\n"
    "not finite"

  assertReject "record_missing_field_lit"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let p = Point { x = 1 }\n  in p.x\n"
    "missing field `y`"

  assertReject "record_missing_field_pat_without_rest"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let Point { x } = Point { x = 1, y = 2 }\n  in x\n"
    "missing field `y`"

  assertReject "record_duplicate_update_path"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let p = Point { x = 1, y = 2 }\n      q = { p | x = 3, x = 4 }\n  in q.x\n"
    "duplicate field update path `x`"

  assertReject "rigid_type_param_to_concrete"
    "core module M exposing (main)\n\nbad : a -> Int\nbad x = x + 1\n\nmain : Int\nmain = bad 1\n"
    "rigid type parameter"

  assertReject "rigid_distinct_type_params"
    "core module M exposing (main)\n\nbad : a -> b\nbad x = x\n\nmain : Int\nmain = bad 1\n"
    "distinct rigid type parameters"

  -- === Milestone 3 rejections: Ownership, Lifetimes, Linearity, 4 Layers ===
  assertReject "m3_use_after_move_string"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hello\"\n      t = String.append s \"!\"\n  in String.length &s + String.length &t\n"
    "cannot borrow moved value `s`"

  assertReject "m3_use_after_move_record"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let p = Point { x = 1, y = 2 }\n      q = { p | x = 3 }\n  in p.x + q.x\n"
    "cannot borrow moved value `p`"

  assertReject "m3_use_after_move_array"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let a = [1, 2, 3]\n      b = Array.push a 4\n      c = Array.push a 5\n  in Array.length &b + Array.length &c\n"
    "use of moved value `a`"

  assertReject "m3_move_while_borrowed"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hello\"\n      r = &s\n      t = String.append s \"!\"\n  in String.length r + String.length &t\n"
    "while borrow `r` is still live"

  assertReject "m3_move_while_borrowed_same_expr"
    "core module M exposing (main)\n\ntakeBoth : &String -> String -> Int\ntakeBoth r s = String.length r + String.length &s\n\nmain : Int\nmain =\n  let s = \"hi\"\n  in takeBoth &s s\n"
    "borrowed in the same expression"

  assertReject "m3_dangling_borrow_let"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let r =\n        let s = \"temp\"\n        in &s\n  in String.length r\n"
    "would dangle after scope exit"

  assertReject "m3_dangling_borrow_return_local"
    "core module M exposing (main)\n\nbad : Int -> &String\nbad _n =\n  let s = \"temp\"\n  in &s\n\nmain : Int\nmain = String.length (bad 0)\n"
    "cannot elide returned borrow lifetime"

  assertReject "m3_dangling_borrow_return_explicit_lt"
    "core module M exposing (main)\n\nbad : &'a String -> &'a String\nbad _x =\n  let local = \"temp\"\n  in &local\n\nmain : Int\nmain =\n  let s = \"ok\"\n  in String.length (bad &s)\n"
    "would dangle"

  assertReject "m3_dangling_borrow_owned_param"
    "core module M exposing (main)\n\nbad : &'a String -> String -> &'a String\nbad _x owned = &owned\n\nmain : Int\nmain =\n  let s = \"ok\"\n  in String.length (bad &s \"owned\")\n"
    "would dangle after return"

  assertReject "m3_dangling_borrow_field_of_local"
    "core module M exposing (main)\n\nrecord User = { name : String }\n\nbad : &'a String -> &'a String\nbad _x =\n  let u = User { name = \"local\" }\n  in (&u).name\n\nmain : Int\nmain =\n  let s = \"ok\"\n  in String.length (bad &s)\n"
    "would dangle"

  assertReject "m3_wrong_return_lifetime"
    "core module M exposing (main)\n\nbad : &'a String -> &'b String -> &'a String\nbad _x y = y\n\nmain : Int\nmain =\n  let a = \"a\"\n      b = \"b\"\n  in String.length (bad &a &b)\n"
    "does not match declared return lifetime"

  assertReject "m3_ambiguous_elided_return_lifetime"
    "core module M exposing (main)\n\nbad : &String -> &String -> &String\nbad x _y = x\n\nmain : Int\nmain = 0\n"
    "cannot elide returned borrow lifetime"

  assertReject "m3_borrow_in_data_without_lifetime"
    "core module M exposing (main)\n\ndata View = View (&String)\n\nmain : Int\nmain = 0\n"
    "must name an explicit lifetime"

  assertReject "m3_update_borrowed_record"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nbad : &Point -> Point\nbad p = { p | x = 1 }\n\nmain : Int\nmain = 0\n"
    "cannot update a borrowed record"

  assertReject "m3_linear_not_discharged"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let tx = Tx 1\n  in 42\n"
    "unused binding `tx`"

  assertReject "m3_linear_not_discharged_borrowed"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\npeek : &Tx -> Int\npeek tx =\n  case tx of\n    Tx n -> n\n\nmain : Int\nmain =\n  let tx = Tx 7\n  in peek &tx\n"
    "linear value `tx` must be explicitly discharged"

  assertReject "m3_linear_branch_mismatch"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain =\n  let tx = Tx 7\n  in case True of\n    True -> commit tx\n    False -> 0\n"
    "linear value `tx` is discharged in some branches"

  assertReject "m3_linear_ignored_wild"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let _ = Tx 1\n  in 0\n"
    "cannot ignore a `linear` value with `_`"

  assertReject "m3_linear_ignored_underscore_name"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let _tx = Tx 1\n  in 0\n"
    "cannot ignore linear binding `_tx`"

  assertReject "m3_linear_record_rest_omit"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\nlinear record LBox = { id : Int, tx : Tx }\n\nmain : Int\nmain =\n  let LBox { id, .. } = LBox { id = 1, tx = Tx 2 }\n  in id\n"
    "cannot ignore linear field `tx` with `..`"

  assertReject "m3_linear_closure_capture"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain =\n  let tx = Tx 1\n      f = \\_n -> commit tx\n  in f 0\n"
    "closures may not capture linear value `tx`"

  assertReject "m3_linear_copy_rejected"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain =\n  let tx = Tx 1\n      tx2 = copy tx\n  in commit tx + commit tx2\n"
    "cannot `copy` linear type"

  assertReject "m3_linear_passed_to_affine_generic"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nidVal : a -> a\nidVal x = x\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain = commit (idVal (Tx 5))\n"
    "cannot pass linear type"

  assertReject "m3_closure_move_captured_affine"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hi\"\n      f = \\_n -> String.length &(String.append s \"!\")\n  in f 0\n"
    "cannot move captured variable `s` out of closure"

  assertReject "m3_console_in_core_rejected"
    "core module M exposing (main)\n\nmain : Console -> Console\nmain c = Console.print c \"hi\"\n"
    "only permitted in `shell` modules"

  assertReject "m3_console_in_pure_rejected"
    "pure module M exposing (main)\n\nf c = Console.print c \"hi\"\n\nmain : Int\nmain = 0\n"
    "only permitted in a `shell` module"

  assertReject "m3_partial_in_core_rejected"
    "core module M exposing (main)\n\nloop : Int -> Int\npartial loop n = loop n\n\nmain : Int\nmain = 0\n"
    "`partial` function `loop` is only allowed in a `shell` module"

  assertReject "m3_partial_in_pure_rejected"
    "pure module M exposing (main)\n\nloop : Int -> Int\npartial loop n = loop n\n\nmain : Int\nmain = 0\n"
    "`partial` function `loop` is only allowed in a `shell` module"

  assertReject "m3_foreign_in_shell_rejected"
    "shell module M exposing (main)\n\nforeign cPuts \"puts\" : &String -> Int\n\nmain : Int\nmain = 0\n"
    "`foreign` declaration `cPuts` is only allowed in an `ffi` module"

  assertRejectModules "m3_ffi_import_rejected"
    [ ("Core.xy", "core module Core.Base exposing (one)\n\none : Int\none = 1\n")
    , ("Native.xy", "ffi module Native exposing (cAdd)\nimport Core.Base\nforeign cAdd \"xy_add\" : Int -> Int -> Int\n")
    ]
    "strict leaf layer"

  assertReject "m3_ffi_bad_type_rejected"
    "ffi module Native exposing (bad)\n\nforeign bad \"bad_fn\" : Array Int -> Int\n"
    "primitive C-safe type"

  assertRejectModules "m3_layer_core_imports_pure"
    [ ("Pure.xy", "pure module Pure.Util exposing (one)\n\none : Int\none = 1\n")
    , ("Core.xy", "core module Core.App exposing (main)\nimport Pure.Util\nmain : Int\nmain = Util.one\n")
    ]
    "layer violation: `core` module `Core.App` cannot import `pure`"

  assertRejectModules "m3_layer_pure_imports_shell"
    [ ("Shell.xy", "shell module Shell.Io exposing (one)\n\none : Int\none = 1\n")
    , ("Pure.xy", "pure module Pure.App exposing (main)\nimport Shell.Io\nmain : Int\nmain = Io.one\n")
    ]
    "layer violation: `pure` module `Pure.App` cannot import `shell`"

  assertRejectModules "m3_layer_pure_imports_ffi"
    [ ("Ffi.xy", "ffi module Ffi.Native exposing (cAdd)\nforeign cAdd \"xy_add\" : Int -> Int -> Int\n")
    , ("Pure.xy", "pure module Pure.App exposing (main)\nimport Ffi.Native\nmain : Int\nmain = Native.cAdd 1 2\n")
    ]
    "layer violation: `pure` module `Pure.App` cannot import `ffi`"

  assertRejectModules "m3_module_cycle_rejected"
    [ ("A.xy", "core module A exposing (fa)\nimport B\nfa : Int -> Int\nfa x = B.fb x\n")
    , ("B.xy", "core module B exposing (fb)\nimport A\nfb : Int -> Int\nfb x = A.fa x\n")
    ]
    "cyclic module import"

  assertRejectModules "m3_opaque_ctor_rejected"
    [ ("Secret.xy", "core module Core.Secret exposing (Secret, make)\ndata Secret = Secret Int\nmake : Int -> Secret\nmake n = Secret n\n")
    , ("App.xy", "core module App exposing (main)\nimport Core.Secret exposing (Secret)\nmain : Int\nmain =\n  let Secret n = Secret.make 5\n  in n\n")
    ]
    "unknown constructor `Secret`"

  assertRejectModules "m3_opaque_field_rejected"
    [ ("Secret.xy", "core module Core.Secret exposing (Secret, make)\nrecord Secret = { val : Int }\nmake : Int -> Secret\nmake n = Secret { val = n }\n")
    , ("App.xy", "core module App exposing (main)\nimport Core.Secret\nmain : Int\nmain = (Secret.make 5).val\n")
    ]
    "cannot access field `.val` on opaque record `Secret`"

  assertRejectModules "m3_unused_import_rejected"
    [ ("Helper.xy", "core module Core.Helper exposing (one)\none : Int\none = 1\n")
    , ("App.xy", "core module App exposing (main)\nimport Core.Helper\nmain : Int\nmain = 42\n")
    ]
    "unused import `Core.Helper`"

private def testDifferentialSuite (tc : Toolchain) : IO Unit := do
  -- === Milestone 1 differential suite (now also leak-checked!) ===
  runDifferentialCase tc "arith_basic"
    "core module Arith exposing (main)\n\n-- line comment\n{- nested {- block -} comment -}\nsub : Int -> Int -> Int\nsub a b = a - b\n\nmain : Int\nmain = 0xFF + 1_000 - 2 * 3 + sub 10 (-5)\n"
    (.ok (.int (255 + 1000 - 6 + 15)))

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

  runDifferentialCase tc "short_circuit"
    "pure module Sc exposing (main)\n\nmain : Bool\nmain =\n  let a = False && (1 / 0 == 0)\n      b = True || (1 / 0 == 0)\n      c = not a && b\n  in c\n"
    (.ok (.bool true))

  runDifferentialCase tc "nested_let_and_hm_helper"
    "pure module Nested exposing (main)\n\nscale x k = x * k\n\nmain : Int\nmain =\n  let _unused = 999\n      _ = 123\n      a =\n        let b = 3\n            b = b + 4\n        in scale b 2\n      c = a + 6\n  in c\n"
    (.ok (.int 20))

  runDifferentialCase tc "pipe_data_first"
    "core module Pipe exposing (main)\n\nsub : Int -> Int -> Int\nsub a b = a - b\n\nmul : Int -> Int -> Int\nmul a b = a * b\n\nmain : Bool\nmain = (10 |> sub 3 |> mul 4) == 28 && (10 |> sub 3 == 7) && (False |> not)\n"
    (.ok (.bool true))

  runDifferentialCase tc "case_i64min_and_nontaken_trap"
    "pure module CaseEdge exposing (main)\n\ncheck : Int -> Int\ncheck x =\n  case x of\n    -9223372036854775808 -> 42\n    0 -> 1 / 0\n    _ -> 99\n\nmain : Int\nmain = check (-9223372036854775808)\n"
    (.ok (.int 42))

  runDifferentialCase tc "case_and_guards"
    "core module Guards exposing (main)\n\nclassify : Int -> Int\nclassify x =\n  let d = x - 10\n  in case\n    | d < 0     -> -1\n    | d == 0    -> 0\n    | otherwise -> 1\n\nscore : Int -> Int\nscore n =\n  case n of\n    -1 -> 100\n    0  -> 200\n    k\n      | k > 10    -> k * 2 + classify k\n      | otherwise -> k + classify k\n\nmain : Int\nmain = score (-1) + score 0 + score 5 + score 15\n"
    (.ok (.int (100 + 200 + (5 + (-1)) + (30 + 1))))

  runDifferentialCase tc "unit_main"
    "pure module UnitMod exposing (main)\n\nmain : Unit\nmain =\n  case () == () of\n    True -> ()\n    False -> ()\n"
    (.ok .unit)

  runDifferentialCase tc "recursion_and_mutual"
    "core module Rec exposing (main)\n\nfib : Int -> Int\nfib n =\n  case n of\n    0 -> 0\n    1 -> 1\n    k -> fib (k - 1) + fib (k - 2)\n\nisEven : Int -> Bool\nisEven n =\n  case n of\n    0 -> True\n    k -> isOdd (k - 1)\n\nisOdd : Int -> Bool\nisOdd n =\n  case n of\n    0 -> False\n    k -> isEven (k - 1)\n\nsumTo : Int -> Int -> Int\nsumTo n acc =\n  case n == 0 of\n    True  -> acc\n    False -> sumTo (n - 1) (acc + n)\n\nmain : Int\nmain =\n  let f = fib 15\n      s = sumTo 100 0\n  in case isEven 20 && not (isOdd 20) of\n    True  -> f + s\n    False -> 0\n"
    (.ok (.int (610 + 5050)))

  -- === Milestone 2 differential suite (updated for M3 affine ownership & 0-leak verified!) ===
  runDifferentialCase tc "m2_generic_tree_and_eq"
    ("core module Trees exposing (main)\n\n" ++
     "data Tree a\n" ++
     "  = Leaf\n" ++
     "  | Node (Tree a) a (Tree a)\n" ++
     "  deriving (Eq)\n\n" ++
     "mapTree : Tree a -> &(a -> b) -> Tree b\n" ++
     "mapTree t f =\n" ++
     "  case t of\n" ++
     "    Leaf -> Leaf\n" ++
     "    Node l v r -> Node (mapTree l f) (f v) (mapTree r f)\n\n" ++
     "sumTree : Tree Int -> Int\n" ++
     "sumTree t =\n" ++
     "  case t of\n" ++
     "    Leaf -> 0\n" ++
     "    Node l v r -> sumTree l + v + sumTree r\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let t1 = Node (Node Leaf 1 Leaf) 2 (Node Leaf 3 Leaf)\n" ++
     "      f10 = \\x -> x * 10\n" ++
     "      fgt = \\x -> x > 1\n" ++
     "      t2 = copy t1 |> mapTree &f10\n" ++
     "      t3 = Node (Node Leaf 10 Leaf) 20 (Node Leaf 30 Leaf)\n" ++
     "      t4 = copy t1 |> mapTree &fgt\n" ++
     "      eqOk = (t2 == t3) && (t1 != t2) && (t4 == Node (Node Leaf False Leaf) True (Node Leaf True Leaf))\n" ++
     "  in case eqOk of\n" ++
     "    True -> sumTree t2\n" ++
     "    False -> -1\n")
    (.ok (.int 60))

  runDifferentialCase tc "m2_records_nested_updates"
    ("core module Records exposing (main)\n\n" ++
     "record Point =\n" ++
     "  { x : Int\n" ++
     "  , y : Int\n" ++
     "  } deriving (Eq, Ord)\n\n" ++
     "record Player =\n" ++
     "  { pos : Point\n" ++
     "  , score : Int\n" ++
     "  } deriving (Eq)\n\n" ++
     "record GameState =\n" ++
     "  { player : Player\n" ++
     "  , level : Int\n" ++
     "  } deriving (Eq)\n\n" ++
     "record Entry k v =\n" ++
     "  { key : k\n" ++
     "  , val : v\n" ++
     "  } deriving (Eq)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let x = 3\n" ++
     "      y = 4\n" ++
     "      p0 = Point { x, y }\n" ++
     "      st0 = GameState { player = Player { pos = p0, score = 10 }, level = 1 }\n" ++
     "      st1 = { st0 | player.pos.x = st0.player.pos.x + 7, player.score = st0.player.score + 90 }\n" ++
     "      okMeta = st1.player.pos.y == 4 && st1.level == 1\n" ++
     "      Player { pos = Point { x = nx, .. }, score } = st1.player\n" ++
     "      e1 = Entry { key = 1, val = True }\n" ++
     "      e2 = { copy e1 | val = False }\n" ++
     "  in case e1 != e2 && okMeta of\n" ++
     "    True -> nx + score\n" ++
     "    False -> -1\n")
    (.ok (.int 110))

  runDifferentialCase tc "m2_unboxed_and_deriving_ord"
    ("core module OrdTest exposing (main)\n\n" ++
     "data NodeId = NodeId Int deriving (Eq, Ord)\n" ++
     "data Color = Red | Green | Blue deriving (Eq, Ord)\n" ++
     "record Tag = { color : Color, id : NodeId } deriving (Eq, Ord)\n\n" ++
     "ordCode : Ordering -> Int\n" ++
     "ordCode o =\n" ++
     "  case o of\n" ++
     "    LT -> -1\n" ++
     "    EQ -> 0\n" ++
     "    GT -> 1\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let t1 = Tag { color = Red, id = NodeId 5 }\n" ++
     "      t2 = Tag { color = Red, id = NodeId 9 }\n" ++
     "      t3 = Tag { color = Green, id = NodeId 1 }\n" ++
     "      c1 = ordCode (Tag.compare &t1 &t2)\n" ++
     "      c2 = ordCode (Tag.compare &t2 &t2)\n" ++
     "      c3 = ordCode (Tag.compare &t3 &t2)\n" ++
     "      c4 = ordCode (Color.compare Blue Red)\n" ++
     "  in c1 * 1000 + c2 * 100 + c3 * 10 + c4\n")
    (.ok (.int (-1000 + 0 + 10 + 1)))

  runDifferentialCase tc "m2_closures_hof_tuples"
    ("core module Closures exposing (main)\n\n" ++
     "makeAffine : Int -> Int -> (Int -> Int)\n" ++
     "makeAffine m b = \\x -> m * x + b\n\n" ++
     "applyTwice : (a -> a) -> a -> a\n" ++
     "applyTwice f x = f (f x)\n\n" ++
     "inc : Int -> Int\n" ++
     "inc n = n + 1\n\n" ++
     "swap : (a, b) -> (b, a)\n" ++
     "swap (a, b) = (b, a)\n\n" ++
     "mapMaybe : Maybe a -> (a -> b) -> Maybe b\n" ++
     "mapMaybe m f =\n" ++
     "  case m of\n" ++
     "    Nothing -> Nothing\n" ++
     "    Just v -> Just (f v)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let f = makeAffine 3 2\n" ++
     "      a = applyTwice f 4\n" ++
     "      b = applyTwice inc 10\n" ++
     "      (flag, n) = swap (b, True)\n" ++
     "      m = Just 5 |> mapMaybe (\\v -> v + n)\n" ++
     "  in case (flag, m) of\n" ++
     "    (True, Just k) -> a + k\n" ++
     "    _ -> -1\n")
    (.ok (.int (44 + 17)))

  runDifferentialCase tc "m2_nested_patterns_result"
    ("core module NestedPats exposing (main)\n\n" ++
     "record Box = { tag : Int, inner : Maybe Int }\n\n" ++
     "evalRes : Result Int Box -> Int\n" ++
     "evalRes r =\n" ++
     "  case r of\n" ++
     "    Err code -> -code\n" ++
     "    Ok (Box { tag = 0, inner = Nothing }) -> 100\n" ++
     "    Ok (Box { tag = 0, inner = Just v }) -> 200 + v\n" ++
     "    Ok (Box { tag, inner = Just v }) -> tag * 10 + v\n" ++
     "    Ok (Box { tag, inner = Nothing }) -> tag * 10\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  evalRes (Err 5)\n" ++
     "    + evalRes (Ok (Box { tag = 0, inner = Nothing }))\n" ++
     "    + evalRes (Ok (Box { tag = 0, inner = Just 7 }))\n" ++
     "    + evalRes (Ok (Box { tag = 3, inner = Just 4 }))\n" ++
     "    + evalRes (Ok (Box { tag = 2, inner = Nothing }))\n")
    (.ok (.int (-5 + 100 + 207 + 34 + 20)))

  runDifferentialCase tc "m2_polymorphic_eq"
    ("core module PolyEq exposing (main)\n\n" ++
     "record Pair = { a : Int, b : Bool } deriving (Eq)\n\n" ++
     "same : a -> a -> Bool\n" ++
     "same x y = x == y\n\n" ++
     "main : Bool\n" ++
     "main =\n" ++
     "  same 5 5\n" ++
     "    && not (same 5 6)\n" ++
     "    && same (Just (Pair { a = 1, b = True })) (Just (Pair { a = 1, b = True }))\n" ++
     "    && not (same (Just 1) Nothing)\n")
    (.ok (.bool true))

  runDifferentialCase tc "m2_float_and_int_quot"
    ("core module FloatOps exposing (main)\n\n" ++
     "main : Bool\n" ++
     "main =\n" ++
     "  let a = Float.add 1.5 2.5\n" ++
     "      b = Float.mul a (Float.fromInt 4)\n" ++
     "      c = Float.sqrt b\n" ++
     "      d = Float.div (Float.sub c 1.0) 3.0\n" ++
     "      negZ = Float.neg 0.0\n" ++
     "      qOk = (Int.quot (-7) 2 == -3) && (Int.rem (-7) 2 == -1)\n" ++
     "  in (c == 4.0)\n" ++
     "    && (d == 1.0)\n" ++
     "    && (negZ == 0.0)\n" ++
     "    && Float.lt (-2.5) 1.0\n" ++
     "    && (Float.compare 2.0 3.0 == LT)\n" ++
     "    && (Float.abs (-3.25) == 3.25)\n" ++
     "    && qOk\n")
    (.ok (.bool true))

  runDifferentialCase tc "m2_byte_and_char"
    ("core module ByteChar exposing (main)\n\n" ++
     "unwrapByte : Maybe Byte -> Int\n" ++
     "unwrapByte mb =\n" ++
     "  case mb of\n" ++
     "    Nothing -> -1\n" ++
     "    Just b -> Byte.toInt b\n\n" ++
     "charScore : Maybe Char -> Int\n" ++
     "charScore mc =\n" ++
     "  case mc of\n" ++
     "    Nothing -> -1\n" ++
     "    Just 'A' -> 100\n" ++
     "    Just c -> Char.toInt c\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let bSum =\n" ++
     "        case (Byte.fromInt 200, Byte.fromInt 50) of\n" ++
     "          (Just x, Just y) -> Byte.toInt (Byte.sub (Byte.add x y) x)\n" ++
     "          _ -> 0\n" ++
     "      bOob = unwrapByte (Byte.fromInt 256) + unwrapByte (Byte.fromInt (-1))\n" ++
     "      cOk = charScore (Char.fromInt 65)\n" ++
     "      cSurrogate = charScore (Char.fromInt 55296)\n" ++
     "      cLit = Char.toInt '\\n'\n" ++
     "  in bSum + bOob + cOk + cSurrogate + cLit\n")
    (.ok (.int (50 + (-2) + 100 + (-1) + 10)))

  -- === Milestone 3 differential suite (all verified with XYLEM_CHECK_LEAKS=1!) ===

  -- M3.1: `String` ops + strict RFC 3629 `String.fromUtf8` (valid + invalid UTF-8 never U+FFFD!)
  runDifferentialCase tc "m3_string_ops_and_utf8"
    ("pure module StrTest exposing (main)\n\n" ++
     "mkByte : Int -> Byte\n" ++
     "mkByte n =\n" ++
     "  case Byte.fromInt n of\n" ++
     "    Just b -> b\n" ++
     "    Nothing -> mkByte 0\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = \"hello \"\n" ++
     "      b = String.fromInt 42\n" ++
     "      c = String.append a b\n" ++
     "      okEq = (c == \"hello 42\") && (c != \"world\")\n" ++
     "      okCmp = (String.compare &\"abc\" &\"abd\" == LT) && (String.compare &c &c == EQ)\n" ++
     "      b0 = Byte.toInt (String.byteAt &c 0)\n" ++
     "      validUtf8 = [mkByte 72, mkByte 105, mkByte 33]\n" ++
     "      badUtf8 = [mkByte 65, mkByte 255, mkByte 254]\n" ++
     "      surrogateUtf8 = [mkByte 237, mkByte 160, mkByte 128]\n" ++
     "      r1 =\n" ++
     "        case String.fromUtf8 validUtf8 of\n" ++
     "          Ok s -> ifOk s\n" ++
     "          Err _ -> -100\n" ++
     "      r2 =\n" ++
     "        case String.fromUtf8 badUtf8 of\n" ++
     "          Ok _ -> -200\n" ++
     "          Err idx -> idx\n" ++
     "      r3 =\n" ++
     "        case String.fromUtf8 surrogateUtf8 of\n" ++
     "          Ok _ -> -300\n" ++
     "          Err idx -> idx + 10\n" ++
     "  in case okEq && okCmp of\n" ++
     "    True -> String.length &c + b0 + r1 + r2 + r3\n" ++
     "    False -> -1\n\n" ++
     "ifOk s =\n" ++
     "  case s == \"Hi!\" of\n" ++
     "    True -> 100\n" ++
     "    False -> -50\n")
    (.ok (.int (8 + 104 + 100 + 1 + 10)))

  -- M3.2: Contiguous owned `Array a` (Int & String elements), in-place `set`/`push`/`swap`/`append`, `copy`, `==`
  runDifferentialCase tc "m3_array_ops_and_strings"
    ("pure module ArrTest exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let xs = [10, 20, 30]\n" ++
     "      xs2 = xs |> Array.push 40 |> Array.set 1 25 |> Array.swap 0 3\n" ++
     "      ys = copy xs2\n" ++
     "      xs3 = Array.set xs2 0 99\n" ++
     "      okEq = (ys == [40, 25, 30, 10]) && (xs3 != ys)\n" ++
     "      merged = Array.append xs3 [1, 2]\n" ++
     "      ss = [\"alpha\", \"beta\"]\n" ++
     "      ss2 = ss |> Array.set 0 \"gamma\" |> Array.push \"delta\"\n" ++
     "      ssCopy = copy ss2\n" ++
     "      okStrArr = (ss2 == ssCopy) && (String.length (Array.get &ss2 0) == 5)\n" ++
     "  in case okEq && okStrArr of\n" ++
     "    True -> Array.length &merged * 100 + copy (Array.get &merged 0) + copy (Array.get &ys 0)\n" ++
     "    False -> -1\n")
    (.ok (.int (600 + 99 + 40)))

  -- M3.3: Slab-backed `Arena a` (crossing 64-element slab boundary!) with `&'a` borrows & heap-owning nodes
  runDifferentialCase tc "m3_arena_dag_borrows"
    ("pure module ArenaTest exposing (main)\n\n" ++
     "record Node = { label : String, weight : Int, next : Int }\n\n" ++
     "fillArena : Arena Node -> Int -> Int -> Arena Node\n" ++
     "fillArena arn n prev =\n" ++
     "  case n == 0 of\n" ++
     "    True -> arn\n" ++
     "    False ->\n" ++
     "      let node = Node { label = String.fromInt n, weight = n, next = prev }\n" ++
     "          (arn2, id) = Arena.alloc arn node\n" ++
     "      in fillArena arn2 (n - 1) id\n\n" ++
     "walkSum : &'a (Arena Node) -> Int -> Int -> Int\n" ++
     "walkSum arn id acc =\n" ++
     "  case id < 0 of\n" ++
     "    True -> acc\n" ++
     "    False ->\n" ++
     "      let n = Arena.get arn id\n" ++
     "      in walkSum arn n.next (acc + n.weight + String.length n.label)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a0 = Arena.new ()\n" ++
     "      a1 = fillArena a0 70 (-1)\n" ++
     "      total = walkSum &a1 (Arena.len &a1 - 1) 0\n" ++
     "  in total + Arena.len &a1\n")
    -- sum(1..70) = 2485; digits len(1..9)=9, len(10..70)=61*2=122 => 131; total = 2616; + 70 = 2686
    (.ok (.int 2686))

  -- M3.4: First-class read-only lifetimes (`&'a T`, structs holding `&'a T`, NLL release, `case &x`)
  runDifferentialCase tc "m3_lifetimes_and_nll"
    ("core module Lifetimes exposing (main)\n\n" ++
     "record View 'a = { text : &'a String, tag : Int }\n\n" ++
     "pickFirst : &'a String -> &'b String -> &'a String\n" ++
     "pickFirst a _b = a\n\n" ++
     "identityRef : &String -> &String\n" ++
     "identityRef r = r\n\n" ++
     "viewLen : View 'a -> Int\n" ++
     "viewLen v = String.length v.text + v.tag\n\n" ++
     "maybeRefLen : &(Maybe String) -> Int\n" ++
     "maybeRefLen m =\n" ++
     "  case m of\n" ++
     "    Nothing -> 0\n" ++
     "    Just s -> String.length s\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let s = \"hello\"\n" ++
     "      r = &s\n" ++
     "      v = View { text = identityRef r, tag = 10 }\n" ++
     "      n1 = viewLen v\n" ++
     "      -- NLL: `r` and `v` are no longer used below, so `s` can now be moved!\n" ++
     "      s2 = String.append s \" world\"\n" ++
     "      n2 =\n" ++
     "        let local = \"ignored\"\n" ++
     "        in String.length (pickFirst &s2 &local)\n" ++
     "      ms = Just (copy s2)\n" ++
     "      n3 = maybeRefLen &ms\n" ++
     "  in n1 + n2 + n3\n")
    (.ok (.int (15 + 11 + 11)))

  -- M3.5: Explicit `copy`, in-place String record replacement, partial field move & `..` drop (0 leaks!)
  runDifferentialCase tc "m3_copy_and_inplace_record_drops"
    ("core module Drops exposing (main)\n\n" ++
     "record User = { name : String, bio : String, age : Int } deriving (Eq)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let u0 = User { name = \"Ada\", bio = \"Mathematician\", age = 36 }\n" ++
     "      u1 = { copy u0 | name = \"Grace\", age = 85 }\n" ++
     "      u2 = { u1 | bio = String.append \"Admiral \" (copy u1.name) }\n" ++
     "      -- Destructure with `..` omitting heap-owning `bio` (must be dropped!)\n" ++
     "      User { name = n0, .. } = u0\n" ++
     "      -- Owned non-Copy field extraction (must drop sibling `bio` & shallow-free `u2`!)\n" ++
     "      n2 = u2.name\n" ++
     "      -- Closure capturing affine `String`, called twice, then dropped with 0 leaks!\n" ++
     "      prefix = \"Hi \"\n" ++
     "      greet = \\who -> String.append (copy prefix) who\n" ++
     "      g1 = greet n0\n" ++
     "      g2 = greet n2\n" ++
     "  in String.length &g1 + String.length &g2\n")
    (.ok (.int (6 + 8)))

  -- M3.6: User-defined `linear data`, `linear a` kinding (`Affine <: Linear`), lambda taking `linear` param
  runDifferentialCase tc "m3_linear_resources_and_kinding"
    ("core module LinearMod exposing (main)\n\n" ++
     "linear data Tx = Tx Int String\n\n" ++
     "passThrough : linear a -> linear a\n" ++
     "passThrough x = x\n\n" ++
     "applyLin : (Tx -> Int) -> Tx -> Int\n" ++
     "applyLin f tx = f tx\n\n" ++
     "finishTx : Bool -> Tx -> Int\n" ++
     "finishTx ok tx =\n" ++
     "  case ok of\n" ++
     "    True ->\n" ++
     "      let Tx id label = tx\n" ++
     "      in id + String.length &label\n" ++
     "    False ->\n" ++
     "      let Tx id _ = tx\n" ++
     "      in -id\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let s = passThrough \"affine-ok\"\n" ++
     "      tx1 = passThrough (Tx 40 \"commit\")\n" ++
     "      tx2 = Tx 10 \"rollback\"\n" ++
     "      a = finishTx True tx1\n" ++
     "      b = applyLin (\\(Tx id lbl) -> id + String.length &lbl) tx2\n" ++
     "  in a + b + String.length &s\n")
    (.ok (.int (46 + 18 + 9)))

  -- M3.7: Multi-module 4-layer project (`core` opaque + open types -> `pure` -> `pure` entry)
  runDifferentialModules tc "m3_multi_module_layers"
    [ ("CoreAccount.xy",
       "core module Core.Account exposing (Account, Money(..), openAcc, deposit, balance)\n\n" ++
       "data Money = Money Int deriving (Eq, Ord)\n" ++
       "record Account = { owner : String, cents : Money }\n\n" ++
       "openAcc : String -> Int -> Account\n" ++
       "openAcc owner initial = Account { owner, cents = Money initial }\n\n" ++
       "deposit : Account -> Money -> Account\n" ++
       "deposit acc (Money delta) =\n" ++
       "  let Money cur = acc.cents\n" ++
       "  in { acc | cents = Money (cur + delta) }\n\n" ++
       "balance : &Account -> Int\n" ++
       "balance acc =\n" ++
       "  let Money c = acc.cents\n" ++
       "  in c + String.length acc.owner\n")
    , ("PureLedger.xy",
       "pure module Pure.Ledger exposing (runLedger)\n" ++
       "import Core.Account as Acc exposing (Money(..))\n\n" ++
       "runLedger : String -> Int -> Int\n" ++
       "runLedger who bonus =\n" ++
       "  let a0 = Acc.openAcc who 100\n" ++
       "      a1 = Acc.deposit a0 (Money bonus)\n" ++
       "  in Acc.balance &a1\n")
    , ("App.xy",
       "pure module App exposing (main)\n" ++
       "import Pure.Ledger\n\n" ++
       "main : Int\n" ++
       "main = Ledger.runLedger \"Ada\" 250\n")
    ]
    (.ok (.int (100 + 250 + 3)))

  -- M3.8: Return `String` directly from `main` (verifies `xylem_print_str` + `xylem_str_free` + 0 leaks)
  runDifferentialCase tc "m3_main_returns_string"
    "core module HelloStr exposing (main)\n\nmain : String\nmain = String.append \"Xylem \" (String.fromInt 3)\n"
    (.ok (.string "Xylem 3"))

  -- === Runtime Trap Differential Suite (Int + Float + Byte + Array/Arena/String OOB) ===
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

  runDifferentialCase tc "trap_float_nan_div"
    "pure module F1 exposing (main)\n\nmain : Float\nmain = Float.div 0.0 0.0\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_float_inf_div"
    "pure module F2 exposing (main)\n\nmain : Float\nmain = Float.div 1.0 0.0\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_float_sqrt_neg"
    "pure module F3 exposing (main)\n\nmain : Float\nmain = Float.sqrt (-1.0)\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_float_mul_overflow"
    "pure module F4 exposing (main)\n\nmain : Float\nmain = Float.mul 1.0e308 10.0\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_byte_add_overflow"
    "pure module B1 exposing (main)\n\nmain : Int\nmain =\n  case (Byte.fromInt 200, Byte.fromInt 100) of\n    (Just a, Just b) -> Byte.toInt (Byte.add a b)\n    _ -> 0\n"
    (.trap .byteOverflow)

  runDifferentialCase tc "trap_byte_sub_underflow"
    "pure module B2 exposing (main)\n\nmain : Int\nmain =\n  case (Byte.fromInt 10, Byte.fromInt 20) of\n    (Just a, Just b) -> Byte.toInt (Byte.sub a b)\n    _ -> 0\n"
    (.trap .byteOverflow)

  runDifferentialCase tc "trap_array_oob"
    "pure module O1 exposing (main)\n\nmain : Int\nmain =\n  let xs = [1, 2, 3]\n  in copy (Array.get &xs 5)\n"
    (.trap .indexOutOfBounds)

  runDifferentialCase tc "trap_arena_oob"
    "pure module O2 exposing (main)\n\nmain : Int\nmain =\n  let a0 = Arena.new ()\n      (a1, _id) = Arena.alloc a0 7\n  in copy (Arena.get &a1 (-1))\n"
    (.trap .indexOutOfBounds)

  runDifferentialCase tc "trap_str_byte_oob"
    "pure module O3 exposing (main)\n\nmain : Int\nmain = Byte.toInt (String.byteAt &\"hi\" 2)\n"
    (.trap .indexOutOfBounds)

private def testNativeShellAndFfiSuite (tc : Toolchain) : IO Unit := do
  -- 1. Layer 3 `shell` linear IO (`Console` + `File` write/close/readAll/close + 0 alloc & 0 FD leaks!)
  IO.FS.createDirAll "out"
  let ioSrc :=
    "shell module ShellIo exposing (main)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let path = \"out/m3_io_test.txt\"\n" ++
    "      c = Console.print c &\"writing file\"\n" ++
    "      c =\n" ++
    "        case File.openWrite &path of\n" ++
    "          Err code -> Console.printInt c code\n" ++
    "          Ok f ->\n" ++
    "            let (f, wRes) = File.write f &\"hello from xylem\"\n" ++
    "                _ = wRes\n" ++
    "                _ = File.close f\n" ++
    "            in Console.print c &\"write ok\"\n" ++
    "      c =\n" ++
    "        case File.openRead &path of\n" ++
    "          Err code -> Console.printInt c code\n" ++
    "          Ok f ->\n" ++
    "            let (f, rRes) = File.readAll f\n" ++
    "                _ = File.close f\n" ++
    "            in case rRes of\n" ++
    "              Err code -> Console.printInt c code\n" ++
    "              Ok text -> Console.print c &text\n" ++
    "  in c\n"
  runNativeCase tc "m3_shell_console_and_file_io" [("ShellIo.xy", ioSrc)] []
    "writing file\nwrite ok\nhello from xylem\n"

  -- 2. Layer 3 `shell` (`partial`) + Layer 1 `core` + Layer 4 `ffi` calling a real C shim!
  let cShimPath : System.FilePath := "out/m3_ffi_shim.c"
  let cShimSrc :=
    "#include <stdbool.h>\n" ++
    "#include <stdint.h>\n" ++
    "typedef struct XyString { int64_t len; uint8_t *data; } XyString;\n" ++
    "int64_t xy_c_add_mul(int64_t a, int64_t b, int64_t c) { return (a + b) * c; }\n" ++
    "bool xy_c_is_even(int64_t n) { return (n % 2) == 0; }\n" ++
    "int64_t xy_c_str_first_byte(const XyString *s) { return (s->len > 0) ? (int64_t)s->data[0] : -1; }\n"
  IO.FS.writeFile cShimPath cShimSrc

  let ffiMod :=
    "ffi module Ffi.Math exposing (addMul, isEven, firstByte)\n\n" ++
    "foreign addMul \"xy_c_add_mul\" : Int -> Int -> Int -> Int\n" ++
    "foreign isEven \"xy_c_is_even\" : Int -> Bool\n" ++
    "foreign firstByte \"xy_c_str_first_byte\" : &String -> Int\n"
  let coreMod :=
    "core module Core.Logic exposing (bonus)\n\n" ++
    "bonus : Bool -> Int\n" ++
    "bonus b =\n" ++
    "  case b of\n" ++
    "    True -> 100\n" ++
    "    False -> 0\n"
  let shellMod :=
    "shell module Main exposing (main)\n" ++
    "import Ffi.Math\n" ++
    "import Core.Logic\n\n" ++
    "countDown : Int -> Int -> Int\n" ++
    "partial countDown n acc =\n" ++
    "  case n <= 0 of\n" ++
    "    True -> acc\n" ++
    "    False -> countDown (n - 1) (acc + n)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let v = Math.addMul 3 4 5\n" ++
    "      b = Logic.bonus (Math.isEven 42)\n" ++
    "      fb = Math.firstByte &\"Zebra\"\n" ++
    "      s = countDown 5 0\n" ++
    "  in Console.printInt c (v + b + fb + s)\n"
  runNativeCase tc "m3_shell_partial_and_ffi"
    [("FfiMath.xy", ffiMod), ("CoreLogic.xy", coreMod), ("Main.xy", shellMod)]
    [cShimPath]
    s!"{35 + 100 + 90 + 15}\n"

def main : IO UInt32 := do
  testUnitCore
  testZeroCostRepresentations
  testRejections
  let tc <- match <- discoverToolchain with
    | .ok tc => pure tc
    | .error err => throw <| IO.userError s!"toolchain discovery failed: {err}"
  testDifferentialSuite tc
  testNativeShellAndFfiSuite tc
  IO.println "All Milestone 3 tests passed (unit + zero-cost/in-place IR checks + 73 rejection + 45 differential + 2 native shell/FFI x [-O3, ASan+UBSan, XYLEM_CHECK_LEAKS=1])."
  return 0
