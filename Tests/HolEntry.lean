import Xylem.Core.Compile

namespace Xylem.Tests.HolEntry
open Xylem.Core

private def check (src : String) (script := "") (reject := "") : IO Unit := do
  let proofs := if script.isEmpty then [] else [("Main.xy", "Main.hol", "proof Main\n\n" ++ script ++ "\n")]
  match verifyProjectModules [("Main.xy", src)] proofs true ["Main.xy"] with
  | .error e => unless !reject.isEmpty && e.contains reject do throw <| IO.userError s!"{src}\n{script}\n{e}"
  | .ok _ => unless reject.isEmpty do throw <| IO.userError s!"expected {reject} for:\n{src}\n{script}"

private def state := r#"core module Main exposing (f)

record Item a = { x : a, f : Float32, b : Byte, d : Float }
record State = { other : Int, item : Item Int }

"#

private def records : IO Unit := do
  let guarded := "case\n    | s.item.x == Int.maxValue -> s.item.x\n    | otherwise -> s.item.x + 1"
  let fn (ty body : String) := state ++ "f : &State -> " ++ ty ++ "\nf s =\n  " ++ body ++ "\n"
  check (fn "Int" guarded)
  check (fn "Float32" "Float32.abs s.item.f")
  check (fn "Float" "Float.abs s.item.d")
  check (fn "Byte" "s.item.b + 0u8")
  check (fn "Int" "let s = s.item.x\n  in s + 0")
  check (fn "Int" (guarded.replace "s.item.x ==" "s.other ==")) "" "f_int_overflow_1"
  check (fn "Int" "(s.item.x + 1) - 1") "" "f_int_overflow_1"
  check (fn "Float32" "s.item.f * s.item.f") "" "f_float_finite_1"
  check (fn "Byte" "s.item.b + 1u8") "" "f_byte_overflow_1"
  -- Neither a logically quantified record nor a calculated result is a runtime input.
  check (fn "Int" guarded) "theorem bad : forall (s : State). inI64 s.item.x\n  by grind" "theorem `bad`"
  let lam := state ++ r#"apply : (State -> Int) -> State -> Int
apply fn s = fn s
f : State -> Int
f s = apply (\s -> s.item.x + 0) s
"#
  check lam
  check (lam.replace "+ 0" "+ 1") "" "f_int_overflow_1"
  check r#"core module Main exposing (f)
record State = { x : Int }
f : &State -> Int
f s =
  let x = s.x
      s = State { x = Int.maxValue }
  in case
    | x == 0 -> s.x + 1
    | otherwise -> x
"# "" "f_int_overflow_1"
  check r#"core module Main exposing (f)
record Item = { amount : Int }
record State = { item : Box Item }
f : &State -> Int
f s =
  let it = Box.get &s.item
  in it.amount + 0
"#
  let boxed := r#"core module Main exposing (pack, read)
data Tree = Leaf Int | Join (Box Tree) (Box Tree)
record R a = { b : Box a }
pack : a -> R a
pack n = R { b = Box.new n }
read : R a -> a
read (R { b }) = Box.unbox b
"#
  check boxed r#"theorem int : forall (b : Box Int). read (R b) = Box.get b
  by grind [read]
theorem tree : forall (b : Box Tree). read (pack (Box.get b)) = Box.unbox b
  by grind [pack, read]
theorem law : forall (x : Tree). Box.get (Box.new x) = x
  by grind"#
  check boxed "theorem bad : forall (b : Box Int). read (R b) = Box.get b + 1\n  by grind [read]" "theorem `bad`"

private def bytes : IO Unit := do
  let fn (body : String) := "core module Main exposing (f)\n\nf : Byte -> Byte\nf x =\n  " ++ body ++ "\n"
  for op in ["+ 0", "- 0", "* 1", "/ 1", "% 1"] do
    let rhs := if op == "% 1" then "0u8" else "x"
    check (fn s!"x {op}u8") s!"theorem law : forall (x : Byte). f x = {rhs}\n  by grind [f]"
  for op in ["+ 1", "- 1", "* 2", "/ 0", "% 0"] do
    check (fn s!"x {op}u8") "" (if op.endsWith "0" then "f_div_by_zero_1" else "f_byte_overflow_1")
  let inc := "case\n    | x == 255u8 -> x\n    | otherwise -> x + 1u8"
  check (fn inc)
  check (fn (inc.replace "255" "254")) "" "f_byte_overflow_1"
  for claim in ["Byte.toInt 0u8 = 0", "Byte.toInt 255u8 = 255", "Byte.fromInt 255 = Just 255u8",
      "Byte.fromInt 256 = (Nothing : Maybe Byte)", "forall (x : Byte). Byte.fromInt (Byte.toInt x) = Just x",
      "forall (x : Byte). Byte.toInt x < 255 -> Byte.toInt (x + 1u8) = Byte.toInt x + 1",
      "forall (x : Byte). Byte.add x 0u8 = Byte.sub x 0u8"] do
    check (fn "x") s!"theorem law : {claim}\n  by grind"
  for claim in ["Byte.toInt 255u8 = 254", "Byte.fromInt 256 = Just 0u8",
      "forall (x : Byte). Byte.toInt (x + 1u8) = Byte.toInt x + 1",
      "forall (x : Byte). Byte.toInt (x - 1u8) = Byte.toInt x - 1",
      "forall (x : Byte). Byte.toInt (x * 2u8) = Byte.toInt x * 2"] do
    check (fn "x") s!"theorem bad : {claim}\n  by grind" "theorem `bad`"

/-- Reaching the first matching body ends the search. Trap sites inside a
    test, its right operand, later tests and nested bodies have different paths. -/
private def guards : IO (List (String × String × EvalResult)) := do
  let mut cases := []
  let program (x : Int) (arms : String) := r#"core module Main exposing (main)
record State = { x : Int }
step : &State -> Int
step s =
  case
    | "# ++ arms ++ "\nmain : Int\nmain = step &(State { x = " ++ toString x ++ " })\n"
  let inc := "s.x >= Int.maxValue -> s.x\n    | otherwise -> s.x + 1"
  let nested := r#"s.x == Int.maxValue -> 7
    | s.x + 1 <= 0 ->
      case
        | s.x == Int.minValue -> 9
        | otherwise -> s.x - 1
    | s.x >= 0 -> s.x + 1
    | otherwise -> 23"#
  let both := "s.x != Int.maxValue && s.x + 1 > 0 -> 1\n    | otherwise -> 2"
  let either := "not (s.x == Int.minValue || s.x - 1 < 0) -> 1\n    | otherwise -> 2"
  for (name, x, body, expected) in [
      ("saturate", i64Max, inc, i64Max), ("increment", i64Max - 1, inc, i64Max),
      ("first_hit", i64Max, nested, 7), ("nested_hit", i64Min, nested, 9),
      ("nested_default", -1, nested, -2), ("later_hit", 0, nested, 1),
      ("skip_and", i64Max, both, 2), ("skip_or", i64Min, either, 2)] do
    let src := program x body
    check src
    cases := ("guard_" ++ name, src, EvalResult.ok (.int expected)) :: cases
  for (name, x, body) in [
      ("right_and", i64Max, both.replace "!=" "=="), ("right_or", i64Min, either.replace "==" "!="),
      ("body", i64Max, inc.replace ">=" ">"), ("test", i64Max, inc.replace "s.x >=" "s.x + 1 >="),
      ("later_test", i64Max, nested.replace "== Int.maxValue" "== 5"),
      ("nested_body", i64Min, nested.replace "== Int.minValue" "== 5")] do
    let src := program x body
    check src "" "step_int_overflow"
    cases := ("guard_trap_" ++ name, src, EvalResult.trap .intOverflow) :: cases
  -- Wrong results that do not trap are caught by behavior proofs, not strict mode.
  let claim := "theorem maximum : main = 7\n  by grind [main, step]"
  check (program i64Max nested) claim
  let changed := program i64Max (nested.replace "-> 7" "-> 6")
  check changed
  check changed claim "theorem `maximum`"
  return cases

/-- Use Lean integers as an independent oracle for a family of programs. Check
    strict VCs and a behavior theorem (and its off-by-one mutant) on the very
    same sources that run in the interpreter and both native configurations. -/
def test : IO (List (String × String × EvalResult)) := do
  records
  bytes
  let mut cases ← guards
  for (i, (expr, expected)) in [
      ("(s.item.x - s.other) * 3", (13 - 7 : Int) * 3),
      ("(s.item.x + s.other) * (s.other - s.item.x)", (13 + 7 : Int) * (7 - 13)),
      ("s.other - (s.item.x * s.other)", 7 - 13 * 7),
      ("s.item.x * 0 + Int.maxValue", i64Max),
      ("Int.minValue + (s.item.x - s.item.x)", i64Min)].zipIdx.map Prod.swap do
    let mk (body : String) := r#"core module Main exposing (main)
record Item a = { x : a }
record State = { other : Int, item : Item Int }
main : Int
main =
  let s = State { other = 7, item = Item { x = 13 } }
  in "# ++ body ++ "\n"
    let src := mk expr
    let claim (n : Int) := s!"theorem observe : main = {n}\n  by grind [main]"
    check src (claim expected)
    check src (claim (expected - 1)) "theorem `observe`"
    cases := (s!"entry_calc_{i}", src, EvalResult.ok (.int expected)) :: cases
  let bytesSrc := r#"core module Main exposing (main)

advance : Byte -> Byte
advance x =
  case
    | x == 255u8 -> x
    | otherwise -> x + 1u8

main : Bool
main =
  loop n = 255
       decreases n
  in case
    | n < 0 -> False
    | otherwise ->
      case Byte.fromInt n
        | Nothing -> False
        | Just x ->
          case
            | Byte.toInt x != n || Byte.toInt (advance x) != (case | n >= 255 -> 255 | otherwise -> n + 1) -> False
            | Byte.toInt (x + 0u8) != n || Byte.toInt (x - 0u8) != n || Byte.toInt (x * 1u8) != n -> False
            | Byte.toInt (x / 3u8) != n / 3 || Byte.toInt (x % 3u8) != n % 3 -> False
            | n == 0 -> Byte.fromInt (-1) == Nothing && Byte.fromInt 256 == Nothing
            | otherwise -> recur { n = n - 1 }
"#
  check bytesSrc
  cases := ("entry_all_bytes", bytesSrc, .ok (.bool true)) :: cases
  let unsafeInt := state ++ "f : &State -> Int\nf s = (s.item.x + 1) - 1\n"
  let overflow := (unsafeInt.replace "exposing (f)" "exposing (main)") ++ r#"
main : Int
main = f &(State { other = 0, item = Item { x = Int.maxValue, f = 0.0f32, b = 0u8, d = 0.0 } })
"#
  check overflow "" "f_int_overflow_1"
  return ("entry_intermediate_overflow", overflow, .trap .intOverflow) :: cases

end Xylem.Tests.HolEntry
