import Xylem.Core.Compile
import Xylem.Pure.Fmt

namespace Xylem.Tests

open Xylem.Core Xylem.Pure

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [fmt]: {label}"

-- The nested case has False first; the fallback of With must not swallow Empty.
-- `of`, `|` and `->` inside comments and strings are not syntax.
private def legacy := r#"core module Demo exposing (main,borrowed,ty,tag)
-- λ: case text of True -> "|"
data Tag = Empty | With Int
record Boxed = { n : Int }

borrowed : &Bool -> Int
borrowed b = case b | True -> 7 | False -> 0

ty : Bool -> String
ty b=case b of
    True->"λ case b of --|"
    False->""

tag : Tag -> Int
tag t =
  case t of
    With n ->
      case n>0 of
        False -> 0x0A -- preserve both comments
        -- only the positive branch
        True -> n
    Empty -> 1

main : Int
main =
  let b=Boxed { n=3 }
  in case { b | n = 0 } of
    Boxed { n } -> tag (With n) + tag Empty + borrowed &True
"#

private def canonical := r#"core module Demo exposing (main, borrowed, ty, tag)
-- λ: case text of True -> "|"
data Tag = Empty | With Int
record Boxed = { n : Int }

borrowed : &Bool -> Int
borrowed b = case b | True -> 7 | False -> 0

ty : Bool -> String
ty b = case
  | b -> "λ case b of --|"
  | otherwise -> ""

tag : Tag -> Int
tag t =
  case t
    | With n
      | not (n > 0) -> 0x0A -- preserve both comments
      -- only the positive branch
      | otherwise -> n
    | Empty -> 1

main : Int
main =
  let b = Boxed { n = 3 }
  in case { b | n = 0 }
    | Boxed { n } -> tag (With n) + tag Empty + borrowed &True
"#

private def expectValue (src : String) (n : Int) : IO Unit := do
  match compileToCore src with
  | .error e => throw <| IO.userError s!"FAIL [fmt]: {e.message}"
  | .ok prog => check s!"expected {n}" (evalMain prog == .ok (.int n))

def testFormatting : IO Unit := do
  let head := "core module T exposing (main)\nmain : Int\nmain = "
  for (expr, diagnostic) in [
      ("case True of\n  True -> 1\n  False -> 0", "xylem fmt"),
      ("case 0\n  0 -> 1\n  | _ -> 0", "expected `|`"),
      ("case 0\n  | 0 -> 1\n  _ -> 0", "expected `|`"),
      ("case Just 0\n  | Just n\n    | n > 0 -> n\n  | Nothing -> 0", "otherwise"),
      ("case 0\n  | 0\n    | otherwise -> 0\n    | True -> 2\n  | _ -> 1", "final guard")] do
    match compileToCore (head ++ expr ++ "\n") with
    | .ok _ => throw <| IO.userError s!"FAIL [fmt]: accepted {expr}"
    | .error e => check s!"expected {diagnostic}, got {e.message}" (e.message.contains diagnostic)
  expectValue (head ++ "case (case True | True -> 3 | False -> 0) | 3 -> 1 | _ -> 0\n") 1
  expectValue (head ++ "case Just 4 | Just n | n > 1 -> n | otherwise -> 0 | Nothing -> 1\n") 4
  expectValue (head ++ "case (True, False)\n  | (True, False) -> 7\n  | _ -> 3\n") 7
  expectValue (head ++ "case 1 |> (\\n -> n + 1)\n  | 2 -> 9\n  | _ -> 0\n") 9
  let .ok migrated := Fmt.migrate legacy | throw <| IO.userError "FAIL [fmt]: legacy input"
  expectValue migrated 18
  expectValue canonical 18
  check "untyped formatting preserves structural decisions"
    ((Fmt.style migrated none).toOption.any (·.contains "case n > 0"))
  IO.FS.withTempDir fun dir => do
    let file := dir / "Demo.xy"
    let other := dir / "sub" / "Z.xy"
    let proof := dir / "Demo.hol"
    let exe := (← IO.currentDir) / ".lake/build/bin/xylem"
    let fmt (args : Array String) := IO.Process.output { cmd := exe.toString, args := #["fmt"] ++ args }
    IO.FS.writeFile file legacy
    IO.FS.writeFile proof "proof Demo\n"
    let preview ← fmt #["--check", dir.toString]
    check "preview reports a change without writing" (preview.exitCode == 1 && preview.stdout.contains "Demo.xy" &&
      (← IO.FS.readFile file) == legacy)
    IO.FS.createDirAll (dir / "sub")
    IO.FS.writeFile other (head ++ "case 2 | 1 ->\n")
    let invalid ← fmt #[dir.toString]
    check "parse error leaves the batch untouched" (invalid.exitCode == 1 && invalid.stderr.contains "Z.xy" &&
      (← IO.FS.readFile file) == legacy)
    let inline := head ++ "case True | True -> 1 | False -> 0\n"
    IO.FS.writeFile other (inline.replace "\n" "\r\n")
    let result ← fmt #[dir.toString]
    check s!"migration: {result.stderr}" (result.exitCode == 0 && (← IO.FS.readFile file) == canonical)
    check "nested directory, CRLF and inline guards" ((← IO.FS.readFile other) ==
      (head ++ "case | True -> 1 | otherwise -> 0\n").replace "\n" "\r\n")
    check "proof file untouched" ((← IO.FS.readFile proof) == "proof Demo\n")
    check "idempotent" ((← fmt #[dir.toString, "--check"]).exitCode == 0)
    IO.FS.writeFile other (head ++ "loop i=3 decreases i in case i<=0 | True->0 | False->recur{i=i-1}\n")
    check "format guards and named updates in local loops" ((← fmt #[other.toString]).exitCode == 0 &&
      (← IO.FS.readFile other) == head ++ "loop i = 3 decreases i in case | i <= 0 -> 0 | otherwise -> recur { i = i - 1 }\n")
    let repo ← fmt #["--check", "std", "libs", "examples"]
    check s!"repository sources need formatting:\n{repo.stdout}{repo.stderr}" (repo.exitCode == 0)

end Xylem.Tests
