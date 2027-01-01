/-!
`SlotMap.next` and the library loops built on it, checked by `testSlotMapLoopsSuite`. The `core` programs
are written for `SlotMap`; the suite also runs them with every name switched to `CompactSlotMap`.
-/

namespace Xylem.Tests

/-- 300 pseudo-random inserts and removes. After each one, a loop must visit exactly the live elements,
    in slot order. The result hashes every visit, and `slotMapChurnExpected` is from a separate model. -/
def slotMapChurn : String :=
  r#"core module Churn exposing (main)

import Std.SlotMap exposing (SlotMap, SlotId)

ascending : &Array (SlotId Int) -> Int -> Int -> Bool
ascending ids i rem decreases rem =
  case rem <= 1
    | True -> True
    | False ->
      case SlotId.compare (Array.get ids i) (Array.get ids (i + 1)) == LT
        | True -> ascending ids (i + 1) (rem - 1)
        | False -> False

consistent : &SlotMap Int -> Int -> Bool
consistent sm total =
  let ids = SlotMap.ids sm
      n = Array.length &ids
  in n == SlotMap.len sm && ascending &ids 0 n && SlotMap.fold sm 0 (\acc _ v -> acc + copy v) == total

hashVisits : &SlotMap Int -> Int
hashVisits sm = SlotMap.fold sm 0 (\acc _ v -> Int.rem (acc * 7 + copy v) 1000003)

churn : SlotMap Int -> Int -> Int -> Int -> Int -> Int
churn sm total seed acc rem decreases rem =
  case rem <= 0
    | True -> acc
    | False ->
      let seed = Int.rem (seed * 1103515245 + 12345) 2147483648
          n = SlotMap.len &sm
          (sm, total) =
            case n > 0 && Int.rem (seed / 65536) 5 < 2
              | True ->
                let ids = SlotMap.ids &sm
                    (sm, gone) = SlotMap.remove sm (copy (Array.get &ids (Int.rem (seed / 131072) n)))
                in (sm, total - Maybe.unwrapOr gone 0)
              | False ->
                let v = Int.rem (seed / 65536) 1000
                    (sm, _) = SlotMap.insert sm v
                in (sm, total + v)
      in case consistent &sm total
        | True ->
          let acc = Int.rem (acc * 31 + hashVisits &sm) 1000003
          in churn sm total seed acc (rem - 1)
        | False -> -rem

main : Int
main = churn (SlotMap.new ()) 0 7 1 300
"#

def slotMapChurnExpected : Int := 56115

/-- Hand-written loops: removing while looping, IDs that no longer exist, and IDs from another map. -/
def slotMapNextEdges : String :=
  r#"core module Edges exposing (main)

import Std.SlotMap exposing (SlotMap, SlotId)

digits : &SlotMap Int -> Maybe (SlotId Int) -> Int
digits sm prev = digitsLoop sm prev 0 10

digitsLoop : &SlotMap Int -> Maybe (SlotId Int) -> Int -> Int -> Int
digitsLoop sm prev acc rem decreases rem =
  case rem <= 0
    | True -> -1
    | False ->
      case SlotMap.next sm prev
        | Nothing -> acc
        | Just id ->
          case SlotMap.get sm id
            | Just v -> digitsLoop sm (Just id) (acc * 10 + copy v) (rem - 1)
            | Nothing -> -2

dropOdd : SlotMap Int -> Maybe (SlotId Int) -> Int -> SlotMap Int
dropOdd sm prev rem decreases rem =
  case rem <= 0
    | True -> sm
    | False ->
      case SlotMap.next &sm prev
        | Nothing -> sm
        | Just id ->
          let odd =
                case SlotMap.get &sm id
                  | Just v -> Int.rem (copy v) 2 == 1
                  | Nothing -> False
          in case odd
            | True ->
              let (sm, _) = SlotMap.remove sm id
              in dropOdd sm (Just id) (rem - 1)
            | False -> dropOdd sm (Just id) (rem - 1)

main : Bool
main =
  let empty = SlotMap.new ()
      okEmpty = digits &empty Nothing == 0
      (sm, a) = SlotMap.insert (SlotMap.new ()) 1
      (sm, b) = SlotMap.insert sm 2
      (sm, d) = SlotMap.insert sm 3
      (sm, e) = SlotMap.insert sm 4
      okAll = digits &sm Nothing == 1234 && digits &sm (Just b) == 34 && digits &sm (Just e) == 0
      (other, o) = SlotMap.insert (SlotMap.new ()) 9
      okForeign = SlotMap.next &sm (Just o) == Nothing && SlotMap.next &other (Just a) == Nothing
      sm = dropOdd sm Nothing 10
      okDropped = digits &sm Nothing == 24
      okStale = digits &sm (Just a) == 24 && digits &sm (Just d) == 4
      (sm, a2) = SlotMap.insert sm 7
      okReused = digits &sm Nothing == 724 && SlotMap.next &sm Nothing == Just a2 && a2 != a
  in okEmpty && okAll && okForeign && okDropped && okStale && okReused
"#

/-- Elements that own memory or must be closed, and an accumulator that is itself linear. -/
def slotMapOwnedElements : String :=
  r#"shell module Owned exposing (main)

import Std.Channel exposing (Receiver)
import Std.SlotMap

record Ent = { name : String, tags : Array String }

takeOne : Receiver Int -> Int
takeOne rx =
  let (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in Maybe.unwrapOr got 0

main : Console -> Console
main c =
  let (t1, r1) = Channel.new ()
      (t2, r2) = Channel.new ()
      (pool, _) = SlotMap.insert (SlotMap.new ()) t1
      (pool, _) = SlotMap.insert pool t2
      pool = SlotMap.updateAll pool (\tx ->
        let (tx, _) = Channel.send tx 21
        in tx)
      n = Array.length &(SlotMap.ids &pool)
      () = SlotMap.drain pool () (\_u tx -> Channel.closeSender tx)
      sent = takeOne r1 + takeOne r2
      (w, a) = SlotMap.insert (SlotMap.new ()) (Ent { name = String.append "al" "ice", tags = ["x", "y"] })
      (w, b) = SlotMap.insert w (Ent { name = String.append "bo" "b", tags = [] })
      (w, _) = SlotMap.insert w (Ent { name = String.append "ca" "rol", tags = ["z"] })
      (w, _) = SlotMap.remove w b
      w = SlotMap.updateAll w (\e -> { e | name = String.append (copy e.name) "!" })
      c = SlotMap.fold &w c (\c _ e -> Console.print c &e.name)
      hit =
        case SlotMap.find &w (\e -> Array.length &e.tags == 1)
          | Just e -> copy e.name
          | Nothing -> "none"
      same =
        case SlotMap.findId &w (\e -> Array.length &e.tags == 2) == Just a
          | True -> "same"
          | False -> "different"
  in Console.print c &(String.concat &[hit, " ", same, " ", String.fromInt (n + sent)])
"#

/-- Programs that must not compile, as `(what they do, expected message, files)`. -/
def slotMapRejected : List (String × String × List (String × String)) :=
  [ ("use a found element after changing the map", "cannot move `sm` while borrow", [("Bad.xy", r#"core module Bad exposing (f)

import Std.SlotMap exposing (SlotMap)

f : SlotMap String -> Int
f sm =
  let hit = SlotMap.find &sm (\s -> String.length s > 1)
      sm = SlotMap.updateAll sm (\s -> String.append s "!")
      n = SlotMap.len &sm
  in case hit
    | Just s -> n + String.length s
    | Nothing -> n
"#)])
  , ("return an element of a local map", "borrow", [("Bad.xy", r#"core module Bad exposing (f)

import Std.SlotMap

f : &'a String -> Maybe (&'a String)
f s =
  let (sm, _) = SlotMap.insert (SlotMap.new ()) (copy s)
  in SlotMap.find &sm (\x -> String.length x > 1)
"#)])
  , ("use a library loop without the import", "`SlotMap.fold` needs `import Std.SlotMap`", [("Bad.xy", r#"core module Bad exposing (f)

f : Int -> Int
f x = SlotMap.fold x
"#)])
  , ("name a function neither half has", "module `Std.SlotMap` does not export `nope`", [("Bad.xy", r#"core module Bad exposing (f)

import Std.SlotMap

f : Int -> Int
f x = SlotMap.nope x
"#)])
  , ("reach `shell` code through a replacement library file", "`core` module `Bad` cannot import `shell` module `Std.SlotMap`",
      [("Bad.xy", r#"core module Bad exposing (f)

import Std.SlotMap

f : Unit -> Int
f () = SlotMap.now ()
"#), ("Std/SlotMap.xy", r#"shell module Std.SlotMap exposing (now)

import Std.Time

now : Unit -> Int
now () = Time.nowMs ()
"#)])
  ]

end Xylem.Tests
