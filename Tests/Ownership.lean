/-!
Ownership and lifetime programs checked by `testOwnershipSuite`. The channel programs were accepted by
the previous checker and read freed memory when run.
-/

namespace Xylem.Tests

/-- Safe programs, as `(what it shows, source)`. -/
def ownershipAccepted : List (String × String) :=
  [ ("copy a generic value out of a borrow", r#"core module TA1 exposing (f)

f : &a -> a
f x = copy x
"#)
  , ("copy a generic element", r#"core module TA2 exposing (f)

f : &Array a -> a
f xs = copy (Array.get xs 0)
"#)
  , ("copy a generic array", r#"core module TA5 exposing (f)

f : &Array a -> Array a
f xs = copy xs
"#)
  , ("generic Slice.toArray", r#"core module TA6 exposing (f)

f : Slice a -> Array a
f xs = Slice.toArray xs
"#)
  , ("copy a generic record", r#"core module TA7 exposing (f)

record P a = { v : a }

f : &P a -> P a
f p = copy p
"#)
  , ("copy a generic Maybe", r#"core module TA8 exposing (f)

f : &Maybe a -> Maybe a
f p = copy p
"#)
  , ("push a copy of a borrowed generic value", r#"core module TA9 exposing (f)

f : Array a -> &a -> Array a
f xs x = Array.push xs (copy x)
"#)
  , ("the same with a named lifetime", r#"core module TA12 exposing (f)

f : &'a b -> b
f x = copy x
"#)
  , ("element keeps only its own lifetime", r#"core module TN3 exposing (f)

f : &'x Array (StrSlice 'a) -> StrSlice 'a
f xs = copy (Array.get xs 0)
"#)
  , ("owner moves after a generic copy", r#"core module TV1 exposing (f)

dup : &a -> a
dup x = copy x

f : String -> (String, String)
f s =
  let v = dup &s
  in (s, v)
"#)
  , ("generic copy of an inner borrow", r#"core module TV2 exposing (f)

firstC : &Array a -> a
firstC xs = copy (Array.get xs 0)

f : &'x Array (StrSlice 'a) -> StrSlice 'a
f xs = firstC xs
"#)
  , ("append loop over generic elements", r#"core module TV4 exposing (f)

extendLoop : Array a -> &Array a -> Int -> Int -> Array a
extendLoop acc ys i rem decreases rem =
  case rem <= 0
    | True -> acc
    | False -> extendLoop (Array.push acc (copy (Array.get ys i))) ys (i + 1) (rem - 1)

f : Array a -> &Array a -> Array a
f xs ys = extendLoop xs ys 0 (Array.length ys)
"#)
  , ("append a generic slice", r#"core module TV5 exposing (f)

f : Array a -> &Array a -> Array a
f xs ys = Array.appendSlice xs (Array.asSlice ys)
"#)
  , ("generic helper on a local container", r#"core module TL1 exposing (f)

firstC : &Array a -> a
firstC xs = copy (Array.get xs 0)

f : StrSlice 'a -> StrSlice 'a
f a =
  let xs = [a]
  in firstC &xs
"#)
  , ("copy through a local container", r#"core module TL2 exposing (f)

f : StrSlice 'a -> StrSlice 'a
f a =
  let xs = [a]
  in copy (Array.get &xs 0)
"#)
  , ("copy through a local alias", r#"core module TL3 exposing (f)

f : StrSlice 'a -> StrSlice 'a
f a =
  let xs = [a]
      r = &xs
  in copy (Array.get r 0)
"#)
  , ("copy through a local slice", r#"core module TL4 exposing (f)

f : StrSlice 'a -> StrSlice 'a
f a =
  let xs = [a]
  in copy (Slice.get (Array.asSlice &xs) 0)
"#)
  , ("closure results are independent per call", r#"core module TY1 exposing (f)

f : Unit -> Int
f () =
  let id = \x -> x
      a = "one"
      b = "two"
      ra = id &a
      n = String.length ra
      rb = id &b
      moved = a
  in n + String.length rb + String.length &moved
"#)
  , ("closure over slices, called twice", r#"core module TY2 exposing (f)

f : Unit -> Int
f () =
  let id = \x -> StrSlice.trim x
      a = "one"
      b = "two"
      n = StrSlice.len (id (String.asSlice &a))
      moved = a
      rb = id (String.asSlice &b)
  in n + StrSlice.len rb + String.length &moved
"#)
  , ("record update replaces a borrow", r#"core module TY4 exposing (f)

record P 'a = { v : StrSlice 'a, n : Int }

f : P 'a -> StrSlice 'b -> P 'b
f p w = { p | v = w }
"#)
  , ("copy through two levels of containers", r#"core module TY5 exposing (f)

f : &'x Array (Array (StrSlice 'a)) -> StrSlice 'a
f xs =
  let inner = Array.get xs 0
      r = Array.get inner 0
  in copy r
"#)
  , ("copy out of a borrowed Maybe", r#"core module TY7 exposing (f)

f : &'a Maybe (StrSlice 'b) -> StrSlice 'b -> StrSlice 'b
f m d =
  case m
    | Just v -> copy v
    | Nothing -> d
"#)
  , ("callback parameter, called twice", r#"core module TY8 exposing (f)

f : (&String -> StrSlice) -> Int
f g =
  let a = "one"
      b = "two"
      n = StrSlice.len (g &a)
      moved = a
      v = g &b
  in n + StrSlice.len v + String.length &moved
"#)
  , ("higher-ranked callback with a named lifetime", r#"core module TY10 exposing (f)

f : (forall 'k. &'cfg String -> StrSlice 'k -> StrSlice 'k) -> &'cfg String -> StrSlice 'z -> StrSlice 'z
f g cfg z = g cfg z
"#)
  ]

/-- Unsafe programs, as `(what it shows, expected error, source)`. -/
def ownershipRejected : List (String × String × String) :=
  [ ("wrong parameter returned", "does not match declared return lifetime", r#"core module TS1 exposing (f)

f : &'a String -> &'b String -> &'a String
f x y =
  let _ = String.length x
  in y
"#)
  , ("generic copy keeps the inner lifetime", "does not match declared return lifetime", r#"core module TS4 exposing (f)

dup : &a -> a
dup x = copy x

firstC : &Array a -> a
firstC xs = copy (Array.get xs 0)

f : StrSlice 'a -> &'x String -> StrSlice 'a
f a other =
  let _ = StrSlice.len a
      v = String.asSlice other
  in dup &v
"#)
  , ("mixed lifetimes in one array", "does not match declared return lifetime", r#"core module TS5 exposing (f)

dup : &a -> a
dup x = copy x

firstC : &Array a -> a
firstC xs = copy (Array.get xs 0)

f : StrSlice 'a -> &'x String -> StrSlice 'a
f a other = firstC &[a, String.asSlice other]
"#)
  , ("local borrow through a generic helper", "`s`", r#"core module TS6 exposing (f)

dup : &a -> a
dup x = copy x

firstC : &Array a -> a
firstC xs = copy (Array.get xs 0)

f : StrSlice 'a -> StrSlice 'a
f a =
  let s = "tmp"
  in firstC &[a, String.asSlice &s]
"#)
  , ("slice of a borrowed element", "does not match declared return lifetime", r#"core module TS8 exposing (f)

dup : &a -> a
dup x = copy x

firstC : &Array a -> a
firstC xs = copy (Array.get xs 0)

f : &'x Array String -> StrSlice 'a -> StrSlice 'a
f xs a =
  let _ = StrSlice.len a
  in String.asSlice (Array.get xs 0)
"#)
  , ("slice of a borrowed field", "does not match declared return lifetime", r#"core module TS9 exposing (f)

record P 'a b = { v : b, w : StrSlice 'a }

f : &'x P 'a String -> StrSlice 'a
f p = String.asSlice &p.v
"#)
  , ("wrong half of a borrowed tuple", "does not match declared return lifetime", r#"core module TS10 exposing (f)

f : &'x (Array (StrSlice 'a), Array (StrSlice 'b)) -> StrSlice 'a
f t =
  let (p, q) = t
      _ = Array.length p
  in copy (Array.get q 0)
"#)
  , ("one arm returns the wrong lifetime", "does not match declared return lifetime", r#"core module TS11 exposing (f)

f : &'x Array (Maybe (StrSlice 'a)) -> &'y String -> Maybe (StrSlice 'a)
f xs s =
  case Array.get xs 0
    | Just v -> Just (copy v)
    | Nothing -> Just (String.asSlice s)
"#)
  , ("borrow smuggled out through a callback", "higher-ranked lifetime escapes", r#"core module TS13 exposing (f)

apply : (&a -> b) -> &a -> b
apply g x = g x

f : &'x String -> StrSlice 'a -> StrSlice 'a
f s a =
  let _ = StrSlice.len a
  in apply (\q -> String.asSlice q) s
"#)
  , ("borrow of a Copy field through a borrow", "does not match declared return lifetime", r#"core module TH1 exposing (f)

record P = { count : Int, name : String }

f : &'x P -> &'y Int -> &'y Int
f p q =
  let _ = copy q
  in &p.count
"#)
  , ("owner moved while a field is borrowed", "cannot move `p` while borrow `r` is still live", r#"core module TH3 exposing (f)

record P = { count : Int, name : String }

pick : &'x P -> &'x Int
pick p = &p.count

f : Unit -> Int
f () =
  let p = P { count = 7, name = "n" }
      r = pick &p
      moved = p
  in copy r + moved.count
"#)
  , ("owner moved while a generic copy borrows it", "cannot move `s` while borrow `v` is still live", r#"core module TR11 exposing (f)

dup : &a -> a
dup x = copy x

f : String -> (String, Int)
f s =
  let v = dup &(String.asSlice &s)
      moved = s
  in (moved, StrSlice.len v)
"#)
  , ("local passed where a caller lifetime is required", "does not live long enough", r#"core module TX1 exposing (f)

f : (&'a String -> b) -> b
f g =
  let s = String.append "x" "y"
  in g &s
"#)
  , ("local returned through a named-lifetime callback", "does not live long enough", r#"core module TX2 exposing (f)

f : (&'a String -> StrSlice 'a) -> StrSlice 'a
f g =
  let s = String.append "x" "y"
  in g &s
"#)
  , ("closure capturing a local escapes its scope", "`s`", r#"core module TX6 exposing (f)

f : Unit -> Int
f () =
  let g =
        let s = String.append "a" "b"
            v = String.asSlice &s
        in \_ -> StrSlice.len v
  in g ()
"#)
  , ("local stored by record update", "`s`", r#"core module TX7 exposing (f)

record P 'a = { v : StrSlice 'a, n : Int }

f : P 'a -> P 'a
f p =
  let s = String.append "a" "b"
  in { p | v = String.asSlice &s }
"#)
  , ("returned closure still borrows its argument", "cannot move `s` while borrow `r` is still live", r#"core module TZ1 exposing (f)

mkPicker : &'a String -> (forall 'k. &'k Int -> &'a String)
mkPicker s = \_ -> s

eat : String -> Int
eat s = String.length &s

f : Unit -> Int
f () =
  let s = String.append "a" "b"
      n = 3
      p = mkPicker &s
      r = p &n
      m = eat s
  in m + String.length r
"#)
  , ("unknown callback may return its argument", "`s`", r#"core module TZ2 exposing (f)

f : Unit -> Int
f () =
  let app = \h ->
        let s = String.append "a" "b"
        in h &s
      r = app (\x -> x)
  in String.length r
"#)
  , ("closure chosen by a case", "cannot move `s` while borrow `v` is still live", r#"core module TZ4 exposing (f)

eat : String -> Int
eat s = String.length &s

f : Bool -> Int
f b =
  let g = case b
        | True -> \x -> String.asSlice x
        | False -> \x -> StrSlice.trim (String.asSlice x)
      s = String.append "a" "b"
      v = g &s
      m = eat s
  in m + StrSlice.len v
"#)
  , ("closure read from an array", "cannot move `s` while borrow `v` is still live", r#"core module TZ5 exposing (f)

eat : String -> Int
eat s = String.length &s

f : Unit -> Int
f () =
  let fs = [\x -> String.asSlice x]
      s = String.append "a" "b"
      g = Array.get &fs 0
      v = g &s
      m = eat s
  in m + StrSlice.len v
"#)
  , ("callback parameter result", "cannot move `s` while borrow `v` is still live", r#"core module TZ6 exposing (f)

eat : String -> Int
eat s = String.length &s

f : (&String -> StrSlice) -> Int
f g =
  let s = String.append "a" "b"
      v = g &s
      m = eat s
  in m + StrSlice.len v
"#)
  , ("closure captured by another closure", "cannot move `s` while borrow `h` is still live", r#"core module TZ7 exposing (f)

eat : String -> Int
eat s = String.length &s

f : Unit -> Int
f () =
  let s = String.append "a" "b"
      v = String.asSlice &s
      g = \n -> StrSlice.len v + n
      h = \n -> g n + 1
      m = eat s
  in m + h 1
"#)
  , ("owner moved after its borrow was sent", "cannot move `s` while borrow `rx` is still live", r#"shell module Ha exposing (main)

import Std.Channel exposing (Receiver)

drainOne : Receiver (StrSlice 'a) -> String
drainOne rx =
  let (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in case got
    | Just sv -> StrSlice.toString sv
    | Nothing -> "none"

eat : String -> Int
eat s = String.length &s

main : Console -> Console
main c =
  let s = String.append "heap " "string"
      (tx, rx) = Channel.new ()
      (tx, _) = Channel.send tx (String.asSlice &s)
      () = Channel.closeSender tx
      _ = eat s
  in Console.print c &(drainOne rx)
"#)
  , ("local sent through a caller's channel", "`s` is stored in `tx`, which outlives it", r#"shell module Hb exposing (main)

import Std.Channel exposing (Sender, Receiver)

drainOne : Receiver (StrSlice 'a) -> String
drainOne rx =
  let (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in case got
    | Just sv -> StrSlice.toString sv
    | Nothing -> "none"

eat : String -> Int
eat s = String.length &s

sendLocal : Sender (StrSlice 'a) -> Unit
sendLocal tx =
  let s = String.append "heap " "string"
      (tx, _) = Channel.send tx (String.asSlice &s)
  in Channel.closeSender tx

main : Console -> Console
main c =
  let (tx, rx) = Channel.new ()
      () = sendLocal tx
  in Console.print c &(drainOne rx)
"#)
  , ("inner-scope local sent to an outer channel", "`s` is stored in `rx`, which outlives it", r#"shell module Hc exposing (main)

import Std.Channel exposing (Receiver)

drainOne : Receiver (StrSlice 'a) -> String
drainOne rx =
  let (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in case got
    | Just sv -> StrSlice.toString sv
    | Nothing -> "none"

eat : String -> Int
eat s = String.length &s

main : Console -> Console
main c =
  let (tx, rx) = Channel.new ()
      () =
        let s = String.append "heap " "string"
            (tx, _) = Channel.send tx (String.asSlice &s)
        in Channel.closeSender tx
  in Console.print c &(drainOne rx)
"#)
  , ("local sent from inside a lambda", "`s` is stored in `t`, which outlives it", r#"shell module Hd exposing (main)

import Std.Channel exposing (Receiver)

drainOne : Receiver (StrSlice 'a) -> String
drainOne rx =
  let (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in case got
    | Just sv -> StrSlice.toString sv
    | Nothing -> "none"

eat : String -> Int
eat s = String.length &s

main : Console -> Console
main c =
  let (tx, rx) = Channel.new ()
      f = \t ->
        let s = String.append "heap " "string"
            (t, _) = Channel.send t (String.asSlice &s)
        in Channel.closeSender t
      () = f tx
  in Console.print c &(drainOne rx)
"#)
  , ("local sent to an already running task", "spawned task cannot borrow local variable `s`", r#"shell module He exposing (main)

import Std.Channel exposing (Receiver)
import Std.Task

drainOne : Receiver (StrSlice 'a) -> String
drainOne rx =
  let (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in case got
    | Just sv -> StrSlice.toString sv
    | Nothing -> "none"

eat : String -> Int
eat s = String.length &s

work : Receiver (StrSlice 'a) -> Unit
work rx =
  let _ = drainOne rx
  in ()

main : Console -> Console
main c =
  let n = Task.scope (\sc ->
        let (tx, rx) = Channel.new ()
            sc = Task.spawn sc rx (\r -> work r)
            s = String.append "heap " "string"
            (tx, _) = Channel.send tx (String.asSlice &s)
            () = Channel.closeSender tx
        in (sc, 1))
  in Console.print c &(String.fromInt n)
"#)
  , ("owner moved after a one-shot send", "cannot move `s` while borrow `aw` is still live", r#"shell module Hf exposing (main)

import Std.Channel exposing (Receiver)
import Std.Oneshot

drainOne : Receiver (StrSlice 'a) -> String
drainOne rx =
  let (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in case got
    | Just sv -> StrSlice.toString sv
    | Nothing -> "none"

eat : String -> Int
eat s = String.length &s

main : Console -> Console
main c =
  let s = String.append "heap " "string"
      (rep, aw) = Oneshot.new ()
      () = Oneshot.send rep (String.asSlice &s)
      _ = eat s
  in Console.print c &(StrSlice.toString (Oneshot.recv aw))
"#)
  , ("receiver hidden inside a record", "cannot move `s` while borrow `p` is still live", r#"shell module TX3 exposing (main)

import Std.Channel exposing (Receiver)

linear record Pipe 'a = { rx : Receiver (StrSlice 'a) }

read : Pipe 'a -> String
read p =
  let (Pipe { rx }) = p
      (rx, got) = Channel.recv rx
      () = Channel.closeReceiver rx
  in case got
    | Just v -> StrSlice.toString v
    | Nothing -> ""

eat : String -> Int
eat s = String.length &s

main : Console -> Console
main c =
  let s = String.append "heap" "y"
      (tx, rx) = Channel.new ()
      p = Pipe { rx = rx }
      (tx, _) = Channel.send tx (String.asSlice &s)
      () = Channel.closeSender tx
      _ = eat s
  in Console.print c &(read p)
"#)
  ]

/-- Generic copies of heap values, run natively so a wrong answer shows up as a memory error. -/
def ownershipNative : String :=
  r#"shell module Run1 exposing (main)

record Pair a b = { l : a, r : b }

dup : &a -> a
dup x = copy x

firstC : &Array a -> a
firstC xs = copy (Array.get xs 0)

extendLoop : Array a -> &Array a -> Int -> Int -> Array a
extendLoop acc ys i rem decreases rem =
  case rem <= 0
    | True -> acc
    | False -> extendLoop (Array.push acc (copy (Array.get ys i))) ys (i + 1) (rem - 1)

extend : Array a -> &Array a -> Array a
extend xs ys = extendLoop xs ys 0 (Array.length ys)

orDefault : &Maybe a -> &a -> a
orDefault m d =
  case m
    | Just v -> copy v
    | Nothing -> copy d

main : Console -> Console
main c =
  let names = ["ada", "grace", "edsger"]
      n0 = firstC &names
      more = extend (copy &names) &names
      p = Pair { l = String.append n0 "!", r = [n0Len &names, 7] }
      p2 = dup &p
      sv = "a,b,c"
      parts = StrSlice.split (String.asSlice &sv) ','
      s0 = StrSlice.toString (firstC &parts)
      nested = firstC &[[["deep"]], [["other"]]]
      d = orDefault &Nothing &(String.append "fall" "back")
      total = Array.length &more + Array.length &names + Array.length &nested
      c = Console.print c &(String.concat &[p2.l, "|", s0, "|", d, "|", String.fromInt total, "|", copy (Array.get (Array.get &nested 0) 0)])
      c = Console.print c &(p.l)
  in c

n0Len : &Array String -> Int
n0Len xs = String.length (Array.get xs 0)
"#

/-- A lambda takes every variable it uses, which nothing in the source shows, so the error has to say it.
    `(what, expected messages, program, the same program with the suggested fix)`; the fix must compile. -/
def lambdaTakesOwnership : List (String × List String × String × String) :=
  let numbers (body : String) : String := "core module L exposing (f)\n\nf : Array Int -> String -> Int\nf xs s =\n" ++ body
  let field (body : String) : String :=
    "core module L exposing (f)\n\nrecord R = { name : String, n : Int }\n\nf : Array Int -> R -> Int\nf xs r =\n" ++ body
  let returned (body : String) : String := "core module L exposing (f)\n\nf : String -> (Int -> Int)\nf s =\n" ++ body
  let lend := "even through `&s`; bind `let sRef = &s` before the lambda and use `sRef` inside it"
  [ ("borrowed afterwards", ["cannot borrow moved value `s` (the lambda at 5:29 owns it now", lend],
      numbers "  let n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length &s)\n  in n + String.length &s\n",
      numbers "  let sRef = &s\n      n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length sRef)\n  in n + String.length &s\n")
  , ("moved afterwards", ["use of moved value `s` (the lambda at 5:29 owns it now", lend],
      numbers "  let n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length &s)\n      t = s\n  in n + String.length &t\n",
      numbers "  let sRef = &s\n      n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length sRef)\n      t = s\n  in n + String.length &t\n")
  , ("used by a second lambda", ["closure captures already-moved value `s` (the lambda at 5:29 owns it now", lend],
      numbers "  let n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length &s)\n  in Array.fold &xs n (\\acc _ -> acc + String.length &s)\n",
      numbers "  let sRef = &s\n      n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length sRef)\n  in Array.fold &xs n (\\acc _ -> acc + String.length sRef)\n")
  , ("only copied by the lambda", ["cannot borrow moved value `s` (the lambda at 5:27 owns it now", lend],
      numbers "  let ys = Array.map &xs (\\_ -> copy s)\n  in Array.length &ys + String.length &s\n",
      numbers "  let sRef = &s\n      ys = Array.map &xs (\\_ -> copy sRef)\n  in Array.length &ys + String.length &s\n")
  , ("taken in one branch", ["cannot borrow moved value `s` (the lambda at 6:37 owns it now", lend],
      numbers ("  let n = case Array.length &xs > 2\n        | True -> Array.fold &xs 0 (\\acc x -> acc + copy x + String.length &s)\n        | False -> 0\n" ++
        "  in n + String.length &s\n"),
      numbers ("  let sRef = &s\n      n = case Array.length &xs > 2\n        | True -> Array.fold &xs 0 (\\acc x -> acc + copy x + String.length sRef)\n        | False -> 0\n" ++
        "  in n + String.length &s\n"))
  , ("a record used for one field", ["cannot borrow moved value `r` (the lambda at 7:29 owns it now", "bind `let rRef = &r`"],
      field "  let k = Array.fold &xs 0 (\\acc x -> acc + copy x + r.n)\n  in k + String.length &r.name\n",
      field "  let rRef = &r\n      k = Array.fold &xs 0 (\\acc x -> acc + copy x + rRef.n)\n  in k + String.length &r.name\n")
  , ("already borrowed", ["cannot move `s` while borrow `r` is still live (a lambda takes ownership of what it uses", lend],
      numbers "  let r = &s\n      n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length &s)\n  in n + String.length r\n",
      numbers "  let r = &s\n      sRef = &s\n      n = Array.fold &xs 0 (\\acc x -> acc + copy x + String.length sRef)\n  in n + String.length r\n")
  , ("a lambda inside a lambda", ["nested closure cannot move outer captured variable `s` (bind `let sRef = &s` before the inner lambda and use `sRef` inside it"],
      numbers "  Array.fold &xs 0 (\\acc x -> acc + copy x + Array.fold &[1] 0 (\\b y -> b + copy y + String.length &(copy s)))\n",
      numbers ("  Array.fold &xs 0 (\\acc x ->\n    let sRef = &s\n    in acc + copy x + Array.fold &[1] 0 (\\b y -> b + copy y + String.length &(copy sRef)))\n"))
  , ("a returned lambda", ["cannot borrow moved value `s` (the lambda at 5:11 owns it now", "or bind a `copy s` if the lambda is returned or stored"],
      returned "  let g = \\x -> x + String.length &s\n      n = String.length &s\n  in \\y -> g y + n\n",
      returned "  let own = copy s\n      g = \\x -> x + String.length &own\n      n = String.length &s\n  in \\y -> g y + n\n")
  , ("a function used by a lambda", ["cannot borrow moved value `p` (the lambda at 5:26 owns it now", "bind `let pRef = &p`"],
      "core module L exposing (f)\n\nf : Array Int -> (Int -> Bool) -> Bool\nf xs p =\n  let a = Array.any &xs (\\x -> p (copy x))\n  in a && p 3\n",
      "core module L exposing (f)\n\nf : Array Int -> (Int -> Bool) -> Bool\nf xs p =\n  let pRef = &p\n      a = Array.any &xs (\\x -> pRef (copy x))\n  in a && p 3\n")
  -- An ordinary move keeps the short hint, which points at the move itself.
  , ("an ordinary move", ["cannot borrow moved value `s` (previously moved at 5:11; use `copy s` or `&s` there to keep it)"],
      numbers "  let t = s\n  in Array.length &xs + String.length &t + String.length &s\n",
      numbers "  let t = &s\n  in Array.length &xs + String.length t + String.length &s\n") ]

end Xylem.Tests
