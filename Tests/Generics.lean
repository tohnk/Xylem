/-!
Proofs about generic functions, checked by `testGenericProofSuite`: looking inside them, using facts
proved about them at other types, and stating conditions on them.
-/

namespace Xylem.Tests

def genericSource : String :=
  r#"core module G exposing
  ( P(..), idf, wrap, mk, unwrap, twice, first, size, use, useAt, both, dup, depth
  , Pool, new, add, find, back, orZero, empty )

record P a = { it : a }

idf : a -> a
idf x = x

wrap : a -> Maybe a
wrap x = Just x

mk : a -> P a
mk x = P { it = x }

unwrap : P a -> a
unwrap p =
  case p
    | P { it } -> it

twice : (a -> a) -> a -> a
twice f x = f (f x)

first : a -> b -> a
first x _y = x

size : &Array a -> Int
size xs = Array.length xs + 0

use : Int -> Int
use v = idf (unwrap (mk (first v True)))

useAt : Bool -> Bool
useAt b = idf b

both : &Array Int -> &Array Bool -> Int
both xs bs = size xs + size bs

dup : a -> Int -> Int
dup x n decreases n =
  case n <= 0
    | True -> 0
    | False -> dup x (n - 1)

depth : Maybe (Maybe a) -> Int
depth m =
  case m
    | Nothing -> 0
    | Just inner ->
      case inner
        | Nothing -> 1
        | Just _ -> 2

record Pool a = { items : Array a }

new : Unit -> Pool a
new () = Pool { items = [] }

add : Pool a -> a -> (Pool a, Int)
add p v =
  case p
    | Pool { items } ->
      let i = Array.length &items
      in (Pool { items = Array.push items v }, i)

find : &'a Pool a -> Int -> Maybe (&'a a)
find p i =
  case i >= 0 && i < Array.length &p.items
    | True -> Just (Array.get &p.items i)
    | False -> Nothing

back : Int -> Maybe Int
back v =
  case add (new ()) v
    | (p, i) ->
      case find &p i
        | Just x -> Just (copy x)
        | Nothing -> Nothing

orZero : Maybe Int -> Int
orZero m = Maybe.unwrapOr m 0

-- The element type of `[]` here is decided by nothing, not even this function's type.
empty : Int -> Bool
empty n = Array.length &[] == n
"#

/-- Facts later theorems build on. They are proved for arbitrary types. -/
def genericLemmas : String :=
  "theorem idf_is : forall (x : a). idf x = x by simp [idf]\n" ++
  "theorem first_is : forall (x : a) (y : b). first x y = x by simp [first]\n" ++
  "theorem unwrap_mk : forall (x : c). unwrap (mk x) = x by simp [unwrap, mk]\n" ++
  "theorem size_is : forall (xs : Array a). size xs = Array.length xs by simp [size]\n"

def genericTheorems : List (String × String) :=
  [ ("unfold at Int", "forall (v : Int). use v = v by simp [use, idf, unwrap, mk, first]")
  , ("unfold at Bool", "forall (b : Bool). useAt b = b by simp [useAt, idf]")
  , ("a generic function given a generic function", "forall (f : a -> a) (x : a). twice f x = f (f x) by simp [twice]")
  , ("one fact used at two types", "forall (xs : Array Int) (bs : Array Bool). both xs bs = Array.length xs + Array.length bs by simp [both, size_is]")
  , ("several facts used at Int", "forall (v : Int). use v = v by simp [use, idf_is, first_is, unwrap_mk]")
  , ("a type inside a type", "forall (x : a). depth (Just (Just x)) = 2 by simp [depth]")
  , ("a library function", "forall (n : Int). orZero (Just n) = n by simp [orZero, Std.Maybe.unwrapOr]")
  , ("add to a generic container, then find it", "forall (v : Int). back v = Just v by grind [back, add, new, find]")
  , ("induction", "forall (x : a) (n : Int). 0 <= n -> dup x n = 0\nproof\n  fix x : a\n  induct_int n >= 0 with ih =>\n    cases n <= 0\n      case True =>\n        by grind [dup]\n      case False =>\n        have hprev : dup x (n - 1) = 0 by grind\n        by grind [dup]\nqed") ]

/-- False statements, with the reason the prover must give. -/
def genericFalse : List (String × String × String) :=
  [ ("off by one", "failed to discharge goal", "forall (v : Int). use v = v + 1 by simp [use, idf, unwrap, mk, first]")
  , ("wrong argument", "failed to discharge goal", "forall (x : a) (y : a). first x y = y by simp [first]")
  , ("half of a sum", "failed to discharge goal", "forall (xs : Array Int) (bs : Array Bool). both xs bs = Array.length xs by simp [both, size_is]")
  , ("a function is not its own inverse", "failed to discharge goal", "forall (f : a -> a) (x : a). twice f x = x by simp [twice]")
  , ("a type that nothing determines", "its signature does not determine", "empty 0 = True by simp [empty]") ]

/-- A strict project whose generic functions carry conditions: `(file, source)`. -/
def genericConditionFiles : List (String × String) :=
  [ ("Lib.xy", r#"core module Lib exposing (at, sumWith)

at : &Array a -> Int -> Bool
at xs i =
  let _ = Array.get xs i
  in True

loop : &Array a -> (Int -> &a -> Int) -> Int -> Int -> Int -> Int
loop xs f i rem acc decreases rem =
  case rem <= 0
    | True -> acc
    | False ->
      let acc = f acc (Array.get xs i)
      in loop xs f (i + 1) (rem - 1) acc

sumWith : &Array a -> (Int -> &a -> Int) -> Int
sumWith xs f = loop xs f 0 (Array.length xs) 0
"#)
  , ("V.xy", r#"core module V exposing (total, firstOk)

import Lib

total : &Array Int -> Int
total xs = Lib.sumWith xs (\acc _x -> acc)

firstOk : &Array Bool -> Bool
firstOk bs =
  case Array.length bs > 0
    | True -> Lib.at bs 0
    | False -> False
"#) ]

def genericConditionProof (atParams : String) : String :=
  "proof Lib\n\n" ++
  s!"requires at {atParams} : 0 <= i /\\ i < Array.length xs\n\n" ++
  "requires loop (xs : Array item) (f : Int -> item -> Int) (i : Int) (rem : Int) (acc : Int) : " ++
  "0 <= i /\\ i + rem <= Array.length xs\n"

end Xylem.Tests
