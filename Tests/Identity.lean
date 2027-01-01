/-!
Statements about container IDs, checked by `testContainerIdentitySuite`. Every new container gets its own
ID, so `p v` below is `False` when compiled; the prover used to verify each one as `True`, because it
took two calls of the same function for the same value.
-/

namespace Xylem.Tests

private def mkArena : String := r#"
mk : Int -> ArenaId Int
mk v =
  let (_, a) = Arena.alloc (Arena.new ()) v
  in a
"#

/-- `(name, exports besides p, functions to unfold, source after the module header)`. In each one
    `p : Int -> Bool` is false for every argument. -/
def falseIdentityClaims : List (String × String × List String × String) :=
  [ ("arena", "mk", ["p"], "import Std.Arena exposing (ArenaId)\n" ++ mkArena ++ "\np : Int -> Bool\np v = mk v == mk v\n")
  , ("slotmap", "mk", ["p"], r#"import Std.SlotMap exposing (SlotId)

mk : Int -> SlotId Int
mk v =
  let (_, a) = SlotMap.insert (SlotMap.new ()) v
  in a

p : Int -> Bool
p v = mk v == mk v
"#)
  , ("compact_slotmap", "mk", ["p"], r#"import Std.CompactSlotMap exposing (CompactSlotId)

mk : Int -> CompactSlotId Int
mk v =
  let (_, a) = CompactSlotMap.insert (CompactSlotMap.new ()) v
  in a

p : Int -> Bool
p v = mk v == mk v
"#)
  , ("gc_arena", "mk", ["p"], r#"import Std.GcArena exposing (GcId)

mk : Int -> GcId Int
mk v =
  let (_, a) = GcArena.alloc (GcArena.new ()) v
  in a

p : Int -> Bool
p v = mk v == mk v
"#)
  , ("gc_compact", "mk, squash", ["p"], r#"import Std.GcArena exposing (GcArena, GcId)

mk : Int -> (GcArena Int, GcId Int)
mk v = GcArena.alloc (GcArena.new ()) v

squash : GcArena Int -> GcId Int -> Array (GcId Int)
squash gc i =
  let (_, roots) = GcArena.compact gc [i] (\_ -> []) (\n _ -> n)
  in roots

p : Int -> Bool
p v =
  let (gc, i) = mk v
      again = copy gc
  in squash gc i == squash again i
"#)
  , ("compare", "mk, q", ["p", "q"], "import Std.Arena exposing (ArenaId)\n" ++ mkArena ++ r#"
q : Int -> Bool
q v =
  let a = mk v
  in ArenaId.compare &a &a == EQ

p : Int -> Bool
p v = (ArenaId.compare &(mk v) &(mk v) == EQ) == q v
"#)
  , ("hash", "mk", ["p"], "import Std.Arena exposing (ArenaId)\n" ++ mkArena ++
      "\np : Int -> Bool\np v = Hash.hash &(mk v) == Hash.hash &(mk v)\n")
  , ("through_helper", "mk, helper", ["p"], "import Std.Arena exposing (ArenaId)\n" ++ mkArena ++ r#"
helper : Int -> ArenaId Int
helper v = mk (v + 0)

p : Int -> Bool
p v = helper v == helper v
"#)
  , ("recursive", "mk, again", ["p"], "import Std.Arena exposing (ArenaId)\n" ++ mkArena ++ r#"
again : Int -> Int -> ArenaId Int
again n v decreases n =
  case n <= 0
    | True -> mk v
    | False -> again (n - 1) v

p : Int -> Bool
p v = again 2 v == again 2 v
"#)
  , ("inside_record", "B(..), mk", ["p"], r#"import Std.Arena exposing (ArenaId)

record B = { id : ArenaId Int }

mk : Int -> B
mk v =
  let (_, a) = Arena.alloc (Arena.new ()) v
  in B { id = a }

p : Int -> Bool
p v =
  let x = mk v
      y = mk v
  in x.id == y.id
"#)
  , ("wrong_container_lookup", "mk, look", ["p"], r#"import Std.Arena exposing (Arena, ArenaId)

mk : Int -> (Arena Int, ArenaId Int)
mk v = Arena.alloc (Arena.new ()) v

look : &Arena Int -> ArenaId Int -> Int
look a i =
  case Arena.tryGet a i
    | Just x -> copy x
    | Nothing -> 0

p : Int -> Bool
p v =
  let (a, i) = mk v
      (_b, j) = mk v
  in look &a i == look &a j
"#)
  , ("passed_function", "mk, twice", ["p", "twice"], "import Std.Arena exposing (ArenaId)\n" ++ mkArena ++ r#"
twice : (Int -> ArenaId Int) -> Int -> Bool
twice f v = f v == f v

p : Int -> Bool
p v = twice mk v
"#)
  , ("passed_lambda", "twice", ["p", "twice"], r#"import Std.Arena exposing (ArenaId)

twice : (Int -> ArenaId Int) -> Int -> Bool
twice f v = f v == f v

p : Int -> Bool
p v =
  twice (\n ->
    let (_, a) = Arena.alloc (Arena.new ()) n
    in a) v
"#)
  ]

/-- `(name, module)`: a function that creates containers comes back out of a call, directly or in a record.
    `p` is false when compiled, and the module cannot be verified at all. -/
def returnedMakers : List (String × String) :=
  [ ("returned", "core module V exposing (mk, same, p)\n\nimport Std.Arena exposing (ArenaId)\n" ++ mkArena ++ r#"
same : (Int -> ArenaId Int) -> (Int -> ArenaId Int)
same f = f

p : Int -> Bool
p v =
  let g = same mk
      a = g v
      b = g v
  in a == b
"#)
  , ("returned in a record", "core module V exposing (mk, H(..), hold, p)\n\nimport Std.Arena exposing (ArenaId)\n" ++ mkArena ++ r#"
record H = { run : Int -> ArenaId Int }

hold : (Int -> ArenaId Int) -> H
hold f = H { run = f }

p : Int -> Bool
p v =
  let h = hold mk
      a = h.run v
      b = h.run v
  in a == b
"#) ]

/-- One container used twice is still one container, and code that creates containers inside functions
    it passes along still verifies. -/
def soundIdentityClaims : String :=
  r#"core module Same exposing (mk, sameTwice, unused, both, build, parallel, mapped, pureTwice)

import Std.Arena exposing (ArenaId)
import Std.SlotMap exposing (SlotMap)
import Std.Par

mk : Int -> ArenaId Int
mk v =
  let (_, a) = Arena.alloc (Arena.new ()) v
  in a

sameTwice : Int -> Bool
sameTwice v =
  let a = mk v
  in a == a

unused : Int -> Int
unused v =
  let _ = mk v
  in v + 1

both : Int -> Int
both v = unused v + unused (v + 1)

build : Int -> SlotMap Int
build v =
  let (sm, _) = SlotMap.insert (SlotMap.new ()) v
  in sm

parallel : Int -> Int
parallel v =
  let (a, b) = Par.join (\() -> build v) (\() -> build v)
  in SlotMap.len &a + SlotMap.len &b

mapped : Int -> Int
mapped v = Array.length &(Array.map &[v, v] (\x -> build (copy x)))

pureTwice : Int -> Bool
pureTwice v = v + 1 == v + 1
"#

def soundIdentityProof : String :=
  "proof Same\n\n" ++
  "theorem same_container : forall (v : Int). sameTwice v = True by simp [sameTwice]\n\n" ++
  "theorem unused_container : forall (v : Int). unused v = v + 1 by simp [unused]\n\n" ++
  -- A fact proved about one call applies to every other call.
  "theorem reused_fact : forall (v : Int). both v = v + 1 + (v + 2) by simp [both, unused_container]\n\n" ++
  "theorem pure_calls : forall (v : Int). pureTwice v = True by simp [pureTwice]\n"

/-- Under `no_traps_in_core`: `(what, expected message, files)`. The first one used to verify, then stop
    with a division by zero. -/
def strictIdentityRejected : List (String × String × List (String × String)) :=
  [ ("a branch the prover took for unreachable", "undischarged", [("V.xy", "core module V exposing (mk, f)\n\nimport Std.Arena exposing (ArenaId)\n" ++ mkArena ++ r#"
f : Int -> Int
f v =
  case mk v == mk v
    | True -> 1
    | False -> 10 / 0
"#)])
  , ("`core` code given a container-creating function", "always return the same result", [("V.xy", r#"core module V exposing (f)

import Std.SlotMap exposing (SlotId)

f : (Int -> SlotId Int) -> Int
f g =
  let a = g 1
      b = g 1
  in case a == b
    | True -> 1
    | False -> 10 / 0
"#), ("Main.xy", r#"shell module Main exposing (main)

import V
import Std.SlotMap

main : Console -> Console
main c =
  let n = V.f (\v ->
        let (_, a) = SlotMap.insert (SlotMap.new ()) v
        in a)
  in Console.print c &(String.fromInt n)
"#)])
  ]

def identityCallbacks : String := r#"core module Main exposing (main)

import Std.Arena exposing (ArenaId)
import Std.Par

mk : Int -> ArenaId Int
mk v =
  let (_, i) = Arena.alloc (Arena.new ()) v
  in i

main : Bool
main =
  let (a, b) = Par.join (\() -> mk 1) (\() -> mk 1)
      xs = Par.map &[1, 1] (\x -> mk (copy x))
      c = copy (Array.get &xs 0)
      d = copy (Array.get &xs 1)
      e = mk 1
  in a == a && a != b && b != c && c != d && d != e
"#

def identityAfterCopy : String := r#"core module Main exposing (main)

import Std.Arena

main : UInt64
main =
  let (a, i) = Arena.alloc (Arena.new ()) 4
      b = copy a
      (_, j) = Arena.alloc (Arena.new ()) 8
  in case Arena.get &b i == Arena.get &a i
    | True -> Hash.hash &j
    | False -> Hash.hash &i
"#

def identityMapCallbacks : String := r#"core module Main exposing (main)

import Std.Arena exposing (ArenaId)
import Std.SlotMap
import Std.CompactSlotMap

mk : Int -> ArenaId Int
mk v =
  let (_, i) = Arena.alloc (Arena.new ()) v
  in i

main : Bool
main =
  let a = mk 5
      (sm, i) = SlotMap.insert (SlotMap.new ()) a
      (sm, _) = SlotMap.update sm i (\_ -> mk 5)
      b = SlotMap.drain sm a (\_ v -> v)
      (cm, j) = CompactSlotMap.insert (CompactSlotMap.new ()) b
      (cm, _) = CompactSlotMap.update cm j (\_ -> mk 5)
      (c, d) = CompactSlotMap.drain cm (a, b) (\_ v -> (v, mk 5))
      e = mk 5
  in a != b && b != c && c != d && d != e
"#

end Xylem.Tests
