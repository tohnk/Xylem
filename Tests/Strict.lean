/-!
`no_traps_in_core` and library code, checked by `testStrictLibrarySuite`: which library functions strict
`core` code may call, conditions on them, handing over functions that vary from call to call, and the
facts stated in the library's own proof files.
-/

namespace Xylem.Tests

/-- A stand-in library module, so these tests do not depend on what the real library has proved. -/
def strictLibrary : String :=
  r#"core module Std.Demo exposing (inc, negate, viaNegate, total, each)

inc : Int -> Int
inc x =
  case x < 100
    | True -> x + 1
    | False -> x

negate : Int -> Int
negate x = -x

viaNegate : Int -> Int
viaNegate x = inc (negate x)

loop : &Array Int -> Int -> Int -> Int -> Int
loop xs i rem acc decreases rem =
  case rem <= 0
    | True -> acc
    | False ->
      let x = copy (Array.get xs i)
      in loop xs (i + 1) (rem - 1) (inc x)

total : &Array Int -> Int
total xs = loop xs 0 (Array.length xs) 0

each : (Int -> Int) -> Int -> Int
each f n decreases n =
  case n <= 0
    | True -> 0
    | False ->
      let _ = f n
      in each f (n - 1)
"#

/-- Facts that let the prover settle `total`, and the condition under which `negate` is safe. -/
def strictLibraryProof : String :=
  "proof Std.Demo\n\n" ++
  "traps_unless negate (x : Int) : i64Min < x\n\n" ++
  "traps_unless loop (xs : Array Int) (i : Int) (rem : Int) (acc : Int) : 0 <= i /\\ i + rem <= Array.length xs\n"

/-- `(what, is the proof file there, body of the strict core module, expected error or "" for success)`. -/
def strictCalls : List (String × Bool × String × String) :=
  [ ("a proven function", false, "g : Int -> Int\ng x = Demo.inc x\n", "")
  , ("an unproven function", false, "g : Int -> Int\ng x = Demo.negate x\n",
      "does not allow `Std.Demo.negate` here, because it is not proven to be free of traps yet (int_overflow check at Std/Demo.xy:10)")
  , ("a function that calls an unproven one", false, "g : Int -> Int\ng x = Demo.viaNegate x\n",
      "does not allow `Std.Demo.viaNegate` here, because it is not proven to be free of traps yet (int_overflow check at Std/Demo.xy:10)")
  , ("a loop nothing is known about", false, "g : &Array Int -> Int\ng xs = Demo.total xs\n", "index_bounds check at Std/Demo.xy:20")
  , ("the loop, once its fact is stated", true, "g : &Array Int -> Int\ng xs = Demo.total xs\n", "")
  , ("a condition the caller proves", true, "g : Int -> Int\ng x =\n  case x > 0\n    | True -> Demo.negate x\n    | False -> 0\n", "")
  , ("a condition the caller breaks", true, "g : Int -> Int\ng x = Demo.negate x\n", "precondition_Std.Demo.negate")
  , ("a library function that breaks a condition", true, "g : Int -> Int\ng x = Demo.viaNegate x\n",
      "does not allow `Std.Demo.viaNegate`") ]

/-- `core` code with a condition of each kind, and a `shell` module that calls one of them. -/
def strictConditionKinds (called : String) : List (String × String) :=
  [ ("V.xy", "core module V exposing (soft, hard)\n\nsoft : Int -> Int\nsoft x = -x\n\nhard : Int -> Int\nhard x = -x\n")
  , ("Main.xy", "shell module Main exposing (main)\n\nimport V\n\nmain : Console -> Console\nmain c = Console.print c &(String.fromInt (V." ++ called ++ " 3))\n") ]

def strictConditionKindsProof : String :=
  "proof V\n\ntraps_unless soft (x : Int) : i64Min < x\n\nrequires hard (x : Int) : i64Min < x\n"

/-- Functions that divide by zero if two equal calls of `f` disagree: `(name, definitions)`. Each hides the
    two calls in a different way. The ordinary trap check proves all of them. -/
def fragileFunctions : List (String × String) :=
  let same (setup : String) : String := setup ++ "  in case a == b\n    | True -> 1\n    | False -> 10 / 0\n"
  [ ("direct", same "direct f =\n  let a = f 1\n      b = f 1\n")
  , ("alias", same "alias f =\n  let g = f\n      a = g 1\n      b = g 1\n")
  , ("closure", same "closure f =\n  let g = \\x -> f x\n      a = g 1\n      b = g 1\n")
  , ("helper", "call : &(Int -> SlotId Int) -> SlotId Int\ncall f = f 1\n\n" ++ same "helper f =\n  let a = call &f\n      b = call &f\n")
  , ("inRecord", same "inRecord f =\n  let r = R { run = f }\n      a = r.run 1\n      b = r.run 1\n")
  , ("recordArg", "useR : &R -> SlotId Int\nuseR r = r.run 1\n\n" ++ same "recordArg f =\n  let r = R { run = f }\n      a = useR &r\n      b = useR &r\n")
  , ("inTuple", "useT : &(Int -> SlotId Int, Int) -> SlotId Int\nuseT t =\n  case t\n    | (g, n) -> g (copy n)\n\n" ++
      same "inTuple f =\n  let t = (f, 1)\n      a = useT &t\n      b = useT &t\n")
  , ("viaBuiltin", same "viaBuiltin f =\n  let g = &f\n      a = Par.map &[1] (\\x -> g (copy x))\n      b = Par.map &[1] (\\x -> g (copy x))\n")
  , ("returned", "pick : (Int -> SlotId Int) -> (Int -> SlotId Int)\npick f = f\n\n" ++ same "returned f =\n  let g = pick f\n      a = g 1\n      b = g 1\n")
  , ("viaGeneric", "idf : a -> a\nidf x = x\n\n" ++ same "viaGeneric f =\n  let g = idf f\n      a = g 1\n      b = g 1\n") ]

/-- Functions that also call `f`, but whose checks do not depend on what it returns. -/
def sturdyFunctions : List (String × String) :=
  [ ("once", "once f =\n  let a = f 1\n  in case a == a\n    | True -> 1\n    | False -> 10 / 0\n")
  , ("collect", "gather : (Int -> SlotId Int) -> Int -> Array (SlotId Int) -> Int\ngather f n acc decreases n =\n  case n <= 0\n" ++
      "    | True -> Array.length &acc\n    | False ->\n      let acc = Array.push acc (f n)\n      in gather f (n - 1) acc\n\ncollect f = gather f 3 []\n") ]

/-- A module with `name`, and a `shell` module that hands it `argument`. -/
def handoverFiles (name definitions argument : String) : List (String × String) :=
  let uses (word : String) : Bool := (definitions.splitOn word).length > 1
  [ ("V.xy", "core module V exposing (mk, " ++ name ++ ")\n\nimport Std.SlotMap exposing (SlotId)\n" ++
      (if uses "Par." then "import Std.Par\n" else "") ++
      (if uses "R {" then "\nrecord R = { run : Int -> SlotId Int }\n" else "") ++
      "\nmk : Int -> SlotId Int\nmk v =\n  let (_, a) = SlotMap.insert (SlotMap.new ()) v\n  in a\n\n" ++
      definitions.replace (name ++ " f =") (name ++ " : (Int -> SlotId Int) -> Int\n" ++ name ++ " f ="))
  , ("Main.xy", "shell module Main exposing (main)\n\nimport V\n\nmain : Console -> Console\nmain c =\n  let k = V.mk 7\n      same = k == k\n" ++
      "      n = V." ++ name ++ " (" ++ argument ++ ")\n  in Console.print c &(String.append (String.fromInt n) (String.fromBool same))\n") ]

/-- `(what, main module, may it be verified)` against `steady`, which relies on equal calls agreeing. -/
def steadyCallers : List (String × String × Bool) :=
  let main (imports defs body : String) : String :=
    "shell module Main exposing (main)\n\nimport V\n" ++ imports ++ "\n" ++ defs ++ "main : Console -> Console\nmain c =" ++ body
  [ ("a clock", main "import Std.Time\n" "" " Console.print c &(String.fromInt (V.steady (\\_v -> Time.monotonicNs ())))\n", false)
  , ("a clock in a variable", main "import Std.Time\n" "" "\n  let f = \\_v -> Time.monotonicNs ()\n  in Console.print c &(String.fromInt (V.steady f))\n", false)
  , ("a clock through a shell helper", main "import Std.Time\n" "pass : (Int -> Int) -> Int\npass f = V.steady f\n\n"
      " Console.print c &(String.fromInt (pass (\\_v -> Time.monotonicNs ())))\n", false)
  , ("`steady` itself in a variable", main "import Std.Time\n" "" "\n  let g = V.steady\n  in Console.print c &(String.fromInt (g (\\_v -> Time.monotonicNs ())))\n", false)
  , ("a helper that reads the clock", main "import Std.Time\n" "tick : Int -> Int\ntick x = x + Time.monotonicNs ()\n\n"
      " Console.print c &(String.fromInt (V.steady tick))\n", false)
  , ("ordinary functions, and clocks used elsewhere", main "import Std.Time\n"
      "shout : Console -> (Console -> Console) -> Console\nshout c f = f c\n\ntriple : Int -> Int\ntriple x = x * 3\n\n"
      ("\n  let t = Time.monotonicNs ()\n      c = shout c (\\k -> Console.print k &\"hi\")\n" ++
       "  in Console.print c &(String.fromInt (V.steady (\\v -> v + t) + V.steady triple))\n"), true) ]

def steadyModule : String :=
  "core module V exposing (steady)\n\nsteady : (Int -> Int) -> Int\nsteady f =\n  let a = f 1\n      b = f 1\n" ++
  "  in case a == b\n    | True -> 1\n    | False -> 10 / 0\n"

/-- Strict `core` code that calls every function `std/Std/Array.hol` and `std/Std/Int.hol` settle. -/
def strictStdUses : String :=
  r#"core module V exposing (read, build, own, ints)

import Std.Array
import Std.Int

read : &Array Int -> Int -> Int
read xs n =
  let found = Array.contains xs &n && Array.any xs (\x -> copy x > n) && Array.all xs (\x -> copy x > n)
      ends = Array.isEmpty xs || Array.first xs == Array.last xs || Array.find xs (\x -> copy x > n) == Nothing
      spots = Array.findIndex xs (\x -> copy x > n) == Array.indexOf xs &n
      sums = Array.fold xs 0 (\_acc x -> copy x) == Array.foldIndexed xs 0 (\i _acc _x -> i)
      parts = Slice.len (Array.takeSlice xs n) == Slice.len (Array.dropSlice xs n)
  in case found && ends && spots && sums && parts
    | True -> 1
    | False -> 0

build : &Array Int -> Array Int
build xs =
  let mapped = Array.mapIndexed &(Array.map xs (\x -> copy x)) (\i _x -> i)
      wide = Array.extend (Array.flatMap &mapped (\x -> [copy x, 0])) xs
  in case Array.length &(Array.zipRef xs &wide) == Array.length &(Array.enumerate xs)
    | True -> wide
    | False -> mapped

own : Array Int -> Int -> Array (Int, Int)
own xs n =
  let kept = Array.filter (Array.reverse xs) (\x -> copy x > n)
  in Array.zip (Array.take (copy &kept) n) (Array.drop kept n)

ints : Int -> Int
ints x =
  case x > Int.minValue
    | True -> Int.clamp (Int.abs x) (Int.min x 0) (Int.max x 9)
    | False -> 0
"#

/-- `(what, body of a strict core module, expected error or "" for success)`, with the library's own proof files. -/
def strictStdCalls : List (String × String × String) :=
  [ ("`Int.abs` of any number", "g : Int -> Int\ng x = Int.abs x\n", "precondition_Std.Int.abs")
  , ("`Int.abs` of a negative number that may be the smallest", "g : Int -> Int\ng x =\n  case x < 0\n    | True -> Int.abs x\n    | False -> x\n",
      "precondition_Std.Int.abs")
  , ("saturating arithmetic", "g : Int -> Int -> (Int, Int)\ng x y = (Int.saturatingAdd x y, Int.saturatingSub x y)\n", "")
  , ("`Array.sort`", "g : Array Int -> Array Int\ng xs = Array.sort xs\n", "")
  , ("`Array.sortBy`", "g : Array Int -> Array Int\ng xs = Array.sortBy xs (\\x y -> Ord.compare x y)\n", "")
  , ("`Array.map` with a function that creates containers",
      "mk : Int -> SlotId Int\nmk v =\n  let (_, a) = SlotMap.insert (SlotMap.new ()) v\n  in a\n\n" ++
      "g : &Array Int -> Int\ng xs = Array.length &(Array.map xs (\\x -> mk (copy x)))\n", "") ]

/-- Wrong versions of the `anyLoop` fact in `std/Std/Array.hol`: `(what, condition)`. None may settle `Array.any`. -/
def wrongLoopFacts : List (String × String) :=
  [ ("too weak", "0 <= i")
  , ("one step too many", "0 <= i /\\ i + rem <= Array.length xs + 1")
  , ("not true at the start", "i = 5 /\\ i + rem <= Array.length xs")
  , ("not kept by the loop", "i = 0 /\\ i + rem <= Array.length xs")
  , ("impossible", "1 = 2") ]

end Xylem.Tests
