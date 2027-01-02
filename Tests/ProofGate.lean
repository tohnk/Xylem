import Xylem.Core.Compile

namespace Xylem.Tests

private def testNominalInterfaces : IO Unit := IO.FS.withTempDir fun dir => do
  let exe := (← IO.currentDir) / ".lake/build/bin/xylem"
  let write (file content : String) := IO.FS.writeFile (dir / file) content
  let check (args : Array String) (reason := "") := do
    let r ← IO.Process.output { cmd := exe.toString, args, cwd := some dir }
    unless (if reason.isEmpty then r.exitCode == 0 else r.exitCode == 1 && r.stderr.contains reason) do
      throw <| IO.userError s!"FAIL [verified interfaces] {args} (expected {reason}): {r.stdout} {r.stderr}"
  let manifest := "[package]\nname=\"nominal\"\nentry=\"Main.xy\"\n"
  write "Left.xy" "core module Left exposing (Flag(..), one)\ndata Flag = A\none : Int\none = 1\n"
  let law := r#"proof Left
theorem unique : forall (x : Flag). x = A
proof
  fix x : Left.Flag
  induction x
    case A => by refl
qed
"#
  write "Left.hol" law
  write "Right.xy" "core module Right exposing (Flag(..), two)\ndata Flag = A | B\ntwo : Int\ntwo = 2\n"
  write "Main.xy" "shell module Main exposing (main)\nimport Left\nimport Right\nmain : Int\nmain = Left.one + Right.two\n"
  -- Same display name and constructor label; only the first Flag is a singleton.
  write "Right.hol" "proof Right\ntheorem bogus : B = A by exact Left.unique\n"
  for policy in ["", "[verify]\nno_traps_in_core = true\n"] do
    write "xylem.toml" (manifest ++ policy)
    for args in [#["check"], #["verify"], #["verify", "--coverage"], #["eval"]] do
      check args "Left.Flag"
  IO.FS.removeFile (dir / "Right.hol")
  -- Genuine imports still work. Private local recursion must neither suppress
  -- independent public theorems nor export the private helper's own laws.
  IO.FS.removeFile (dir / "Right.xy")
  write "Left.xy" r#"core module Left exposing (Flag(..), one)
data Flag = A
one : Int
one = 1
helper : Int -> Int
helper n = loop scan i = n decreases i in case | i <= 0 -> 0 | otherwise -> recur { i = i - 1 }
"#
  write "Left.hol" (law ++ "theorem hidden : helper 0 = helper 0 by refl\n")
  write "Main.xy" "core module Main exposing (main)\nimport Left exposing (Flag(..))\nflag : Flag\nflag = A\nmain : Int\nmain = Left.one\n"
  let client := "proof Main\ntheorem ok : forall (x : Flag). x = A by exact Left.unique\n"
  write "Main.hol" client
  check #["check"]
  check #["verify", "--coverage"]
  write "Main.hol" (client.replace "Left.unique" "Left.hidden")
  check #["check"] "unknown hypothesis or theorem `Left.hidden`"
  write "Main.hol" (client.replace "x : Flag" "x : Other.Flag")
  check #["check"] "error:"

/-- Exercise proof discovery through the real CLI, not an explicitly supplied proof string. -/
def testProofGate : IO Unit := IO.FS.withTempDir fun dir => do
  testNominalInterfaces
  let exe := (← IO.currentDir) / ".lake/build/bin/xylem"
  let cli (args : Array String) := IO.Process.output { cmd := exe.toString, args, cwd := some dir }
  let succeeds (args : Array String) := do
    let result ← cli args
    unless result.exitCode == 0 do
      throw <| IO.userError s!"FAIL [proof gate] {args}: {result.stderr}"
  let rejects (args : Array String) (reason : String) := do
    let result ← cli args
    unless result.exitCode == 1 && result.stderr.contains reason do
      throw <| IO.userError s!"FAIL [proof gate] {args} expected `{reason}`, got {result.exitCode}: {result.stdout} {result.stderr}"
  let manifest := "[package]\nname = \"sketch\"\nentry = \"src/Main.xy\"\n"
  let calcSrc := "core module Calc exposing (value, divide)\n\nvalue : Int\nvalue = 42\n\ndivide : Int -> Int -> Int\ndivide x y = x / y\n"
  let main := "core module Main exposing (main, test_value)\nimport Calc\n\nmain : Int\nmain = Calc.value\n\ntest_value : Bool\ntest_value = Calc.value > 0\n"
  let proof := "proof Calc\ntheorem answer : value = 42 by simp [value]\n"
  let src := dir / "src"
  IO.FS.createDirAll src
  IO.FS.writeFile (dir / "xylem.toml") manifest
  IO.FS.writeFile (src / "Main.xy") main
  IO.FS.writeFile (src / "Calc.xy") calcSrc
  -- Neither sketching nor adding one behavioral proof requires proving unrelated division safe.
  succeeds #["check"]
  IO.FS.writeFile (src / "Calc.hol") proof
  succeeds #["check", "src/Main.xy"]
  succeeds #["eval"]
  succeeds #["test"]
  -- Changing the implementation, not the theorem, invalidates a previously checked proof.
  IO.FS.writeFile (src / "Calc.xy") (calcSrc.replace "42" "41")
  for args in [#["check"], #["verify"], #["eval"], #["emit-ll", "-o", "bad.ll"],
      #["build", "-o", "bad"], #["run", "-o", "bad"], #["test", "src/Main.xy"],
      #["test", "--filter", "nothing_matches"]] do
    rejects args "Calc.hol:2:1: error: theorem `answer`"
  if (← (dir / "bad.ll").pathExists) || (← (dir / "bad").pathExists) then
    throw <| IO.userError "FAIL [proof gate] emitted output on a failed proof"
  -- A verified dependency can impose a mandatory contract on an unannotated caller.
  IO.FS.writeFile (src / "Calc.xy") calcSrc
  IO.FS.writeFile (src / "Calc.hol") "proof Calc\nrequires divide (x : Int) (y : Int) : y > 0\n"
  IO.FS.writeFile (src / "Main.xy") (main.replace "main = Calc.value" "main = Calc.divide 42 0")
  rejects #["check"] "precondition"
  IO.FS.writeFile (src / "Calc.hol") "proof Other\n"
  rejects #["check"] "does not match"
  IO.FS.writeFile (src / "Calc.hol") "proof Calc\ninvalid\n"
  rejects #["check"] "Calc.hol:2:1: error:"
  IO.FS.writeFile (src / "Main.xy") main
  IO.FS.removeFile (src / "Calc.hol")
  IO.FS.writeFile (dir / "xylem.toml") (manifest ++ "\n[verify]\nno_traps_in_core = true\n")
  for cmd in ["check", "eval", "test", "build", "emit-ll"] do
    rejects #[cmd] "divide_div_by_zero"
  IO.FS.writeFile (src / "Calc.xy") (calcSrc.replace "x / y" "case | y > 0 && x >= 0 -> x / y | otherwise -> 0")
  succeeds #["check"]
  -- A standalone file without a project manifest uses the same default policy.
  IO.FS.removeFile (dir / "xylem.toml")
  IO.FS.writeFile (src / "Calc.hol") proof
  succeeds #["check", "src/Calc.xy"]
  IO.FS.writeFile (src / "Calc.hol") (proof.replace "42" "43")
  rejects #["check", "src/Calc.xy"] "Calc.hol:2:1: error:"

end Xylem.Tests
