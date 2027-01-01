/-!
`Arena.next` with the library loops built on it, and `GcArena.foldReachable`, checked by `testArenaLoopsSuite`.
-/

namespace Xylem.Tests

/-- Hand-written loops over an `Arena`: slab boundaries, adding items while looping, and IDs from another arena. -/
def arenaNextEdges : String :=
  r#"core module Edges exposing (main)

import Std.Arena exposing (Arena, ArenaId)

fill : Arena Int -> Int -> Int -> Arena Int
fill arn v rem decreases rem =
  case rem <= 0
    | True -> arn
    | False ->
      let (arn, _) = Arena.alloc arn v
      in fill arn (v + 1) (rem - 1)

-- Every step moves on by exactly one position, and the items come in the order they were added.
inOrder : &Arena Int -> Maybe (ArenaId Int) -> Int -> Int -> Int
inOrder arn prev i rem decreases rem =
  case rem <= 0
    | True -> -1
    | False ->
      case Arena.next arn prev
        | Nothing -> i
        | Just id ->
          case ArenaId.index id == i && copy (Arena.get arn id) == i
            | True -> inOrder arn (Just id) (i + 1) (rem - 1)
            | False -> -2

-- Adds a copy of each item it visits, so the loop also reaches the copies.
echo : Arena Int -> Maybe (ArenaId Int) -> Int -> Arena Int
echo arn prev rem decreases rem =
  case rem <= 0
    | True -> arn
    | False ->
      case Arena.next &arn prev
        | Nothing -> arn
        | Just id ->
          let v = copy (Arena.get &arn id)
              (arn, _) = Arena.alloc arn (v * 10)
          in echo arn (Just id) (rem - 1)

main : Bool
main =
  let empty = Arena.new ()
      okEmpty = Arena.next &empty Nothing == Nothing && inOrder &empty Nothing 0 5 == 0
      arn = fill (Arena.new ()) 0 200
      okOrder = inOrder &arn Nothing 0 500 == 200
      okIds = Array.length &(Arena.ids &arn) == 200 && Arena.fold &arn 0 (\acc id v -> acc + ArenaId.index id - copy v) == 0
      last = Arena.findId &arn (\v -> copy v == 199)
      okLast = Maybe.isJust &last && Arena.next &arn (copy last) == Nothing
      (other, o) = Arena.alloc (Arena.new ()) 9
      okForeign = Arena.next &arn (Just o) == Nothing && Arena.next &other (copy last) == Nothing
      (arn, new) = Arena.alloc arn 200
      okGrown = Arena.next &arn last == Just new
      grown = echo other Nothing 3
      okEcho = Arena.fold &grown 0 (\acc _ v -> acc + copy v) == 9999
  in okEmpty && okOrder && okIds && okLast && okForeign && okGrown && okEcho
"#

/-- 40 pseudo-random graphs with cycles, repeated edges, and unreachable nodes. `foldReachable` must give the
    same result before and after `compact`, and afterwards visit every node in index order. The result hashes
    the visits, and `gcWalkExpected` is from a separate model. -/
def gcWalk : String :=
  r#"core module Walk exposing (main)

import Std.GcArena exposing (GcArena, GcId)

record Node = { value : Int, edges : Array (GcId Node) }

edgesOf : &Node -> Array (GcId Node)
edgesOf n = copy n.edges

remap : Node -> (GcId Node -> GcId Node) -> Node
remap (Node { value, edges }) move = Node { value = value, edges = Array.map &edges (\e -> move (copy e)) }

step : Int -> Int
step seed = Int.rem (seed * 1103515245 + 12345) 2147483648

pick : &Array (GcId Node) -> Int -> GcId Node
pick ids seed = copy (Array.get ids (Int.rem (seed / 65536) (Array.length ids)))

plant : GcArena Node -> Array (GcId Node) -> Int -> (GcArena Node, Array (GcId Node))
plant gc ids rem decreases rem =
  case rem <= 0
    | True -> (gc, ids)
    | False ->
      let (gc, id) = GcArena.alloc gc (Node { value = 0, edges = [] })
      in plant gc (Array.push ids id) (rem - 1)

link : GcArena Node -> &Array (GcId Node) -> Int -> Int -> GcArena Node
link gc ids seed rem decreases rem =
  case rem <= 0
    | True -> gc
    | False ->
      let s1 = step seed
          s2 = step s1
          s3 = step s2
          edges =
            case Int.rem (s1 / 65536) 5
              | 0 -> []
              | 1 -> [pick ids s2]
              | 2 -> [pick ids s2, pick ids s2, pick ids s3]
              | _ -> [pick ids s2, pick ids s3]
          gc = GcArena.set gc (copy (Array.get ids (rem - 1))) (Node { value = rem, edges = edges })
      in link gc ids s3 (rem - 1)

-- `(hash of the visits, how many, was the index always the visit number)`
walk : &GcArena Node -> &Array (GcId Node) -> (Int, Int, Bool)
walk gc roots =
  GcArena.foldReachable gc roots edgesOf (7, 0, True) (\acc id n ->
    case acc
      | (h, k, inOrder) -> (Int.rem (h * 31 + n.value) 1000003, k + 1, inOrder && GcId.index id == k))

graph : Int -> Int
graph seed =
  let (gc, ids) = plant (GcArena.new ()) [] 30
      gc = link gc &ids seed 30
      roots = [pick &ids (step (seed + 1)), pick &ids (step (seed + 2))]
      (h, k, _) = walk &gc &roots
      (gc, roots) = GcArena.compact gc roots edgesOf remap
      (h2, k2, inOrder) = walk &gc &roots
  in case h == h2 && k == k2 && k == GcArena.len &gc && inOrder
    | True -> h * 31 + k
    | False -> -1

graphs : Int -> Int -> Int
graphs acc rem decreases rem =
  case rem <= 0
    | True -> acc
    | False ->
      let g = graph (rem * 7919)
      in case g < 0
        | True -> -rem
        | False -> graphs (Int.rem (acc * 31 + g) 1000003) (rem - 1)

main : Int
main = graphs 1 40
"#

def gcWalkExpected : Int := 742378

/-- An ID that is not in the arena stops `foldReachable`: `(what, roots, edges of the first node, should it trap)`.
    `a` and `b` are in the arena (`b` points to `a`), `x` is at the same position as `a` in another one, and `old`
    is an ID of `a` from before `compact`. -/
def gcWalkIds : List (String × String × String × Bool) :=
  [ ("valid", "b, b, a", "", false)
  , ("root_from_another_arena", "x", "", true)
  , ("root_from_another_arena_at_a_visited_position", "a, x", "", true)
  , ("edge_from_another_arena_at_a_visited_position", "a", "a, x", true)
  , ("edge_from_before_compact", "b", "old", true) ]

def gcWalkIdsProgram (roots edges : String) : String :=
  r#"core module Ids exposing (main)

import Std.GcArena exposing (GcArena, GcId)

record Node = { value : Int, edges : Array (GcId Node) }

edgesOf : &Node -> Array (GcId Node)
edgesOf n = copy n.edges

visits : GcArena Node -> Array (GcId Node) -> GcId Node -> GcId Node -> GcId Node -> GcId Node -> Int
visits gc roots a _b _x _old =
  let gc = GcArena.set gc a (Node { value = 1, edges = [EDGES] })
  in Array.length &roots + GcArena.foldReachable &gc &[ROOTS] edgesOf 0 (\acc _ _ -> acc + 1)

main : Int
main =
  let (gc, old) = GcArena.alloc (GcArena.new ()) (Node { value = 1, edges = [] })
      (gc, roots) = GcArena.compact gc [old] edgesOf (\n _ -> n)
      a = copy (Array.get &roots 0)
      (gc, b) = GcArena.alloc gc (Node { value = 2, edges = [a] })
      (_, x) = GcArena.alloc (GcArena.new ()) (Node { value = 3, edges = [] })
  in visits gc roots a b x old
"#.replace "ROOTS" roots |>.replace "EDGES" edges |> fun s =>
    -- Unused parameters keep their `_`.
    let used (v : String) : Bool := ((roots ++ ", " ++ edges).splitOn ", ").contains v
    ["b", "x", "old"].foldl (fun s v => if used v then s.replace s!" _{v}" s!" {v}" else s) s

/-- Items that own memory, and an accumulator that is itself linear. -/
def arenaOwnedItems : String :=
  r#"shell module Owned exposing (main)

import Std.Arena
import Std.GcArena exposing (GcId)

record Node = { name : String, next : Maybe (GcId Node) }

nextOf : &Node -> Array (GcId Node)
nextOf n =
  case n.next
    | Just id -> [id]
    | Nothing -> []

main : Console -> Console
main c =
  let (arn, _) = Arena.alloc (Arena.new ()) (String.append "al" "ice")
      (arn, _) = Arena.alloc arn (String.append "bo" "b")
      c = Arena.fold &arn c (\c _ s -> Console.print c s)
      hit =
        case Arena.find &arn (\s -> String.length s == 3)
          | Just s -> copy s
          | Nothing -> "none"
      (gc, tail) = GcArena.alloc (GcArena.new ()) (Node { name = String.append "ta" "il", next = Nothing })
      (gc, _) = GcArena.alloc gc (Node { name = String.append "garb" "age", next = Just tail })
      (gc, head) = GcArena.alloc gc (Node { name = String.append "he" "ad", next = Just tail })
      gc = GcArena.set gc tail (Node { name = String.append "ta" "il", next = Just head })
      c = GcArena.foldReachable &gc &[head] nextOf c (\c _ n -> Console.print c &n.name)
      names = GcArena.foldReachable &gc &[tail] nextOf [] (\acc _ n -> Array.push acc (copy n.name))
  in Console.print c &(String.concat &[hit, " ", String.concat &names])
"#

/-- Programs that must not compile, as `(what they do, expected message, source)`. -/
def arenaRejected : List (String × String × String) :=
  [ ("use a found item after adding another", "cannot move `arn` while borrow", r#"core module Bad exposing (f)

import Std.Arena exposing (Arena)

f : Arena String -> Int
f arn =
  let hit = Arena.find &arn (\s -> String.length s > 1)
      (arn, _) = Arena.alloc arn "new"
      n = Arena.len &arn
  in case hit
    | Just s -> n + String.length s
    | Nothing -> n
"#)
  , ("use a library loop without the import", "`Arena.fold` needs `import Std.Arena`", r#"core module Bad exposing (f)

f : Int -> Int
f x = Arena.fold x
"#)
  -- Unreachable items stay until `compact`, so a loop over everything would change when it runs.
  , ("loop over every item of a `GcArena`", "module `Std.GcArena` does not export `fold`", r#"core module Bad exposing (f)

import Std.GcArena exposing (GcArena)

f : &GcArena Int -> Int
f gc = GcArena.fold gc 0 (\acc _ v -> acc + copy v)
"#) ]

/-- Strict `core` code: `(what, body, expected error or "" for success)`. -/
def arenaStrictCalls : List (String × String × String) :=
  [ ("every Arena loop", r#"core module V exposing (g)

import Std.Arena exposing (Arena)

g : &Arena Int -> Int
g arn =
  let found = Arena.any arn (\v -> copy v > 3) && Arena.all arn (\v -> copy v > 3) && not (Arena.isEmpty arn)
      same = Arena.find arn (\v -> copy v > 3) == Nothing || Arena.findId arn (\v -> copy v > 3) == Nothing
  in case found && same
    | True -> Array.length &(Arena.ids arn)
    | False -> Arena.fold arn 0 (\_ _ v -> copy v)
"#, "")
  , ("`GcArena.foldReachable`", r#"core module V exposing (g)

import Std.GcArena exposing (GcArena, GcId)

g : &GcArena Int -> &Array (GcId Int) -> Int
g gc roots = GcArena.foldReachable gc roots (\_ -> []) 0 (\_ _ v -> copy v)
"#, "does not allow `Std.GcArena.foldReachable` here, because it is not proven to be free of traps yet") ]

end Xylem.Tests
