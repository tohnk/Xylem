/-! Surface programs for local iteration: tested by `testLocalLoopsSuite`. -/
namespace Xylem.Tests

-- Later initializers can read earlier slots. Updates are simultaneous, but a pun reads
-- the lexical local, unlike an omitted slot (which must keep the hidden parameter).
def localLoopState := r#"core module Main exposing (main)

loop x = x + 1
recur x = x * 2

main : Int
main =
  loop a = 1
       b = loop a
       i = 3
       old = 5
       new = 0
       decreases i
  in case
    | i <= 0 -> a * 1000 + b * 100 + old * 10 + new
    | otherwise ->
      let old = 4
          new = recur old
      in recur { b = a, new, i = i - 1, a = b }
"#

def localLoopNested := r#"core module Main exposing (main)

keep : a -> Int -> a
keep x n =
  loop y = x
       k = n
       decreases k
  in case
    | k <= 0 -> y
    | otherwise -> recur { k = k - 1 }

main =
  let text = keep "abc" 5
      total =
        loop outer
          i = String.length &text
          s = 0
          decreases i
        in case
          | i <= 0 -> s
          | otherwise ->
            let sum =
                  loop inner
                    j = i
                    s = s
                    decreases j
                  in case
                    | j <= 0 -> s
                    | otherwise -> recur { s = s + i + String.length &text, j = j - 1 }
            in recur { i = i - 1, s = sum }
  in keep total 1 + String.length &text
"#

def localLoopTry := r#"core module Main exposing (main)

maybe : Int -> Maybe Int
maybe n =
  let result =
        loop i = n
             k = 0
             decreases i
        in case
          | i <= 0 -> k + 2
          | otherwise ->
            let k = try (case | i == 5 -> Nothing | otherwise -> Just 1)
            in recur { i = i - 1, k }
  in Just (result + 2)

attempt : Int -> Result Int Int
attempt n =
  let result =
        loop i = n
             v = 0
             decreases i
        in case
          | i <= 0 -> v
          | otherwise ->
            recur { i = i - 1, v = try (case | i == 5 -> Err 9 | otherwise -> Ok i) }
  in Ok (result + 2)

main = maybe 5 == Nothing && maybe 3 == Just 5 && attempt 5 == Err 9 && attempt 4 == Ok 3
"#

-- The outer file must remain live across iterations, while the inner one closes each time.
def localLoopCleanups := r#"shell module Main exposing (main)

walk : Int -> Result IoError Int
walk n =
  let outer = try File.openWrite &"out/m3_native/loop_outer.txt"
      defer File.close outer
      result =
        loop i = n
             decreases i
        in let file = try File.openWrite &"out/m3_native/loop_inner.txt"
               defer File.close file
           in case
             | i <= 0 -> 7
             | otherwise -> recur { i = i - 1 }
      try File.write !outer &"done"
  in Ok result

main : Bool
main = walk 8 == Ok 7
"#

-- A normal Err is a value. Only a propagated `try` exits via the errdefer.
-- Last writer wins at the update marker, so the file contents also test source order.
def localLoopEffects := r#"shell module Main exposing (main)

stamp : &String -> &String -> Result IoError Unit
stamp path msg =
  let f = try File.openWrite path
      defer File.close f
      try File.write !f msg
  in Ok ()

tick : String -> Int -> Int
tick label x =
  let _ = stamp &"out/m3_native/loop_order.txt" &label
  in x + 1

walk : &String -> Int -> Result Int Int
walk path n =
  let errdefer stamp path &"try"
  in loop i = n
          a = 0
          b = 0
          decreases i
     in case
       | i <= 0 -> Err 17
       | otherwise ->
         let _ = try (case | i == 1 -> Err 33 | otherwise -> Ok 1)
         in recur { b = tick "first" b, i = i - 1, a = tick "last" a }

main = walk &"out/m3_native/loop_normal.txt" 0 == Err 17 && walk &"out/m3_native/loop_try.txt" 3 == Err 33
"#

def localLoopLoans := r#"core module Main exposing (main)

get : &String -> Maybe (&String)
get original =
  let local = copy original
  in loop i = String.length &local decreases i
     in case
       | i <= 0 -> Just original
       | otherwise -> recur { i = i - 1 }

view : &String -> StrSlice
view s =
  loop i = 3 decreases i
  in case
    | i <= 0 -> String.asSlice s
    | otherwise -> recur { i = i - 1 }

size arr =
  loop i = 0 decreases Array.length &arr - i
  in case
    | i >= Array.length &arr -> i
    | otherwise -> recur { i = i + 1 }

main =
  let text = "example"
  in case get &text
    | Nothing -> 0
    | Just s -> StrSlice.len (view s) + size [1, 2, 3]
"#

def localLoopStack := r#"shell module Main exposing (main)

main : Console -> Console
main c =
  loop million
    i = 1000000
    c = c
    decreases i
  in case
    | i <= 0 -> Console.print c &"done"
    | otherwise -> recur { i = i - 1 }
"#

def localLoopProof := r#"core module Scan exposing (countPositive)

countPositive : &Array Int -> Int
countPositive xs =
  loop scan
    i = 0
    count = 0
    decreases Array.length xs - i
  in case
    | i >= Array.length xs -> count
    | copy (Array.get xs i) > 0 -> recur { i = i + 1, count = count + 1 }
    | otherwise -> recur { i = i + 1 }
"#

def localLoopRejected : List (String × String × String) :=
  let core (body : String) := "core module Main exposing (main)\n\nmain = " ++ body ++ "\n"
  let countdown (tail : String) := core ("loop i = 3 decreases i in case | i <= 0 -> 1 | otherwise -> " ++ tail)
  [ ("outside", core "recur {}", "tail position")
  , ("not_tail", countdown "1 + recur { i = i - 1 }", "tail position")
  , ("in_lambda", countdown "(\\x -> recur { i = x }) (i - 1)", "tail position")
  , ("in_update", countdown "recur { i = recur {} }", "tail position")
  , ("unknown_field", countdown "recur { j = i - 1 }", "unknown loop binding")
  , ("duplicate_update", countdown "recur { i, i = 1 }", "duplicate `recur` update")
  , ("duplicate_state", core "loop i = 2\n            i = 1\n       in i", "duplicate loop binding")
  , ("duplicate_label", core "(loop a i = 1 in i) + (loop a j = 2 in j)", "duplicate loop name")
  , ("wrong_type", countdown "recur { i = False }", "type mismatch")
  , ("no_decrease", countdown "recur {}", "does not strictly decrease")
  , ("no_measure", core "loop i = 3 in case | i <= 0 -> 1 | otherwise -> recur { i = i - 1 }", "requires an explicit")
  , ("linear_capture", r#"shell module Main exposing (main)
main : Console -> Console
main c = loop i = 3 decreases i in case | i <= 0 -> c | otherwise -> recur { i = i - 1 }
"#, "explicit loop binding")
  , ("moved_carry", r#"shell module Main exposing (main)
main : Console -> Console
main c =
  loop i = 3
       c = c
       decreases i
  in case
    | i <= 0 -> c
    | otherwise ->
      let c = Console.print c &"!"
          _ = &c
      in recur { i = i - 1 }
"#, "use of moved value")
  , ("escaping_capture", localLoopLoans.replace "Just original" "Just &local", "would dangle")
  , ("iteration_borrow", r#"core module Main exposing (main)
f : &String -> Int
f s =
  loop past = s
       i = 3
       decreases i
  in case
    | i <= 0 -> String.length past
    | otherwise ->
      let local = String.fromInt i
      in recur { past = &local, i = i - 1 }
main = f &"start"
"#, "constant-stack back edge") ]

end Xylem.Tests
