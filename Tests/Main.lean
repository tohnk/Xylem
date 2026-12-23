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

  let outDir : System.FilePath := "out/m2_diff"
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

private def testZeroCostRepresentations : IO Unit := do
  -- Verify single-constructor single-field `data NodeId = NodeId Int` compiles to bare `i64` with zero `xylem_alloc`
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
  expect "NodeId unboxed signature uses bare i64" (containsSubstr ll "define i64 @xy_fn_addId(i64 ")
  expect "NodeId program emits zero xylem_alloc calls" (!(containsSubstr ll "call ptr @xylem_alloc"))

  -- Verify fieldless enum `data Color = Red | Green | Blue` uses bare `i32` with zero `xylem_alloc`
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
  expect "Color fieldless enum uses bare i32" (containsSubstr llE "define i64 @xy_fn_toCode(i32 ")
  expect "Color program emits zero xylem_alloc calls" (!(containsSubstr llE "call ptr @xylem_alloc"))

private def testRejections : IO Unit := do
  -- Milestone 1 rejections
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
    "`ffi` modules may only contain `foreign`"

  assertReject "type_mismatch"
    "pure module M exposing (main)\n\nmain : Int\nmain = True + 1\n"
    "type mismatch"

  -- Milestone 2 rejections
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

private def testDifferentialSuite (tc : Toolchain) : IO Unit := do
  -- === Milestone 1 differential suite ===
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

  -- === Milestone 2 differential suite ===

  -- M2.1: Generic recursive ADT (`Tree a`), monomorphized `mapTree`, `sumTree`, and structural `deriving (Eq)`
  runDifferentialCase tc "m2_generic_tree_and_eq"
    ("core module Trees exposing (main)\n\n" ++
     "data Tree a\n" ++
     "  = Leaf\n" ++
     "  | Node (Tree a) a (Tree a)\n" ++
     "  deriving (Eq)\n\n" ++
     "mapTree : Tree a -> (a -> b) -> Tree b\n" ++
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
     "      t2 = t1 |> mapTree (\\x -> x * 10)\n" ++
     "      t3 = Node (Node Leaf 10 Leaf) 20 (Node Leaf 30 Leaf)\n" ++
     "      t4 = t1 |> mapTree (\\x -> x > 1)\n" ++
     "      eqOk = (t2 == t3) && (t1 != t2) && (t4 == Node (Node Leaf False Leaf) True (Node Leaf True Leaf))\n" ++
     "  in case eqOk of\n" ++
     "    True -> sumTree t2\n" ++
     "    False -> -1\n")
    (.ok (.int 60))

  -- M2.2: Nominal records, field punning, sibling nested Elm-style updates, `..` destructuring, generic record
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
     "      Player { pos = Point { x = nx, .. }, score } = st1.player\n" ++
     "      e1 = Entry { key = 1, val = True }\n" ++
     "      e2 = { e1 | val = False }\n" ++
     "  in case e1 != e2 && st1.player.pos.y == 4 && st1.level == 1 of\n" ++
     "    True -> nx + score\n" ++
     "    False -> -1\n")
    (.ok (.int 110))

  -- M2.3: Zero-cost unboxed `NodeId` + fieldless `Color` + `deriving (Ord)` lexicographic `compare`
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
     "      c1 = ordCode (Tag.compare t1 t2)\n" ++
     "      c2 = ordCode (Tag.compare t2 t2)\n" ++
     "      c3 = ordCode (Tag.compare t3 t2)\n" ++
     "      c4 = ordCode (Color.compare Blue Red)\n" ++
     "  in c1 * 1000 + c2 * 100 + c3 * 10 + c4\n")
    (.ok (.int (-1000 + 0 + 10 + 1)))

  -- M2.4: Capturing closures returned from functions, nested captures, first-class top-level functions, tuples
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

  -- M2.5: Deep nested Maranget pattern matching on tuples + ADTs + records + Result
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

  -- M2.6: Polymorphic `same` with `Eq` instantiated at multiple concrete types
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

  -- M2.7: Finite-only `Float` operations, comparisons, `-0.0 == 0.0`, `Float.sqrt`, `Float.fromInt`, `Int.quot`/`rem`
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

  -- M2.8: `Byte` and `Char` checked conversions, arithmetic, pattern matching, and `compare`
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

  -- === Runtime Trap Differential Suite (Int + Float + Byte) ===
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

def main : IO UInt32 := do
  testUnitCore
  testZeroCostRepresentations
  testRejections
  let tc <- match <- discoverToolchain with
    | .ok tc => pure tc
    | .error err => throw <| IO.userError s!"toolchain discovery failed: {err}"
  testDifferentialSuite tc
  IO.println "All Milestone 2 tests passed (unit + zero-cost IR checks + 33 rejection + 34 differential x [-O3, ASan+UBSan])."
  return 0
