import Xylem.Core.Compile

namespace Xylem.Tests
open Xylem.Core

private def withProject (test : (String → String → IO Unit) → (Array String → optParam String "" → IO Unit) →
    System.FilePath → IO Unit) : IO Unit := IO.FS.withTempDir fun dir => do
  let exe := (← IO.currentDir) / ".lake/build/bin/xylem"
  let write (file content : String) := IO.FS.writeFile (dir / file) content
  let check (args : Array String) (reason : String) : IO Unit := do
    let r ← IO.Process.output { cmd := exe.toString, args, cwd := some dir }
    unless (if reason.isEmpty then r.exitCode == 0 else r.exitCode == 1 && r.stderr.contains reason) do
      throw <| IO.userError s!"FAIL [verified interfaces] {args} (expected {reason}): {r.stdout} {r.stderr}"
  test write check dir

private def testNominalInterfaces : IO Unit := withProject fun write check dir => do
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

/-- The old relaxed verifier admitted all three theorems, including `0 = 1`.
    `bad` isn't even called by main. Only a proof attempts to use its equation. -/
private def testRecursiveInterfaces : IO Unit := withProject fun write check dir => do
  let manifest := "[package]\nname=\"rec\"\nentry=\"Main.xy\"\n"
  write "xylem.toml" manifest
  let source := r#"core module F exposing (bad, ok, wrap)
bad : Int -> Int
bad n decreases n = bad 0 + 1
ok : Int
ok = 1
wrap : Int -> Int
wrap x = bad x
"#
  write "F.xy" source
  write "Main.xy" "core module Main exposing (main)\nimport F\nmain : Int\nmain = F.ok\nzero : Int\nzero = F.bad 0\n"
  let bogus := r#"proof Main
theorem impossible : F.bad 0 = zero + 1
proof
  unfold F.bad
  unfold zero
  by refl
qed
theorem same : zero = F.bad 0 by simp [zero]
theorem contradiction : 0 = 1
proof
  have step : F.bad 0 = zero + 1 by exact impossible
  have eq : zero = F.bad 0 by exact same
  by arith
qed
"#
  check #["check"]
  write "Main.hol" bogus
  for args in [#["check"], #["verify"], #["verify", "--coverage"], #["eval"]] do
    check args "theorem `impossible`"
  write "Main.hol" "proof Main\ntheorem transitive : F.wrap 0 = F.bad 0 by simp [F.wrap]\n"
  check #["check"] "theorem `transitive`"
  write "Main.hol" "proof Main\ntheorem ok : F.ok = 1 by simp [F.ok]\ntheorem sig : F.bad 0 = F.bad 0 by refl\n"
  check #["check"]
  write "F.hol" "proof F\ntheorem local : bad 0 = wrap 0 + 1 by simp [bad, wrap]\n"
  check #["check"] "theorem `local`"
  -- A whole cycle is opaque if just one edge lacks a certificate.
  write "F.xy" ((source.replace "bad 0 + 1" "case | n <= 0 -> 0 | otherwise -> back (n - 1)") ++
    "back : Int -> Int\nback n decreases n = bad 1 + 1\n")
  write "F.hol" "proof F\ntheorem through_cycle : bad 0 = 0 by simp [bad]\n"
  check #["check"] "theorem `through_cycle`"
  -- The domain is only needed for unfolding; a sketch can call the function.
  write "F.xy" (source.replace "bad 0 + 1" "case | n == 0 -> 0 | otherwise -> bad (n - 1)")
  let domain := "proof F\ntraps_unless bad (k : Int) : 0 <= k\n"
  write "F.hol" (domain ++ "theorem base : bad 0 = 0 by simp [bad]\n")
  write "Main.hol" "proof Main\ntheorem checked : F.bad 0 = 0 by simp [F.bad]\n"
  check #["check"]
  write "Main.hol" "proof Main\ntheorem outside : F.bad (-1) = F.bad (-2) by simp [F.bad]\n"
  check #["verify"] "theorem `outside`"
  IO.FS.removeFile (dir / "F.hol")
  IO.FS.removeFile (dir / "Main.hol")
  write "xylem.toml" (manifest ++ "[verify]\nno_traps_in_core=true\n")
  -- Impossible *machine* branches are still reachable by a mathematical Int.
  write "F.xy" (source.replace "bad 0 + 1"
    "case | n > Int.maxValue -> bad (Int.maxValue + 1) + 1 | otherwise -> 0")
  check #["check"] "recursion measure"

private def testSignatureTransport : IO Unit := do
  let names := ["first", "second"]
  let ty := HolTy.adt "Pair_2.Key" [.tvar "a", .tvar "b"]
  let record := HolTerm.var "first" ty
  let body := HolTerm.matchCtor record "Pair_2.Key"
    [("Key", [("first", .tvar "a"), ("second", .tvar "b")],
       .app (.const "first" (.arrow (.tvar "b") (.tvar "a"))) (.var "second" (.tvar "b")))] (.tvar "a")
  let term := HolTerm.lam "first" ty body
  let renamed ← IO.ofExcept (renameHolConstsChecked 10 "Pair_2.Inner" names term)
  let changed ← IO.ofExcept (substTermTyChecked 10 [("a", .tvar "b"), ("b", .tvar "a")] renamed)
  let swapTy := HolTy.adt "Pair_2.Key" [.tvar "b", .tvar "a"]
  let want := HolTerm.lam "first" swapTy (.matchCtor (.var "first" swapTy) "Pair_2.Key"
    [("Key", [("first", .tvar "b"), ("second", .tvar "a")],
       .app (.const "Pair_2.Inner.first" (.arrow (.tvar "a") (.tvar "b"))) (.var "second" (.tvar "a")))] (.tvar "b"))
  unless alphaEq 10 changed want do throw <| IO.userError "signature transport changed binding or type identity"
  let collision ← IO.ofExcept (Thm.refl (.app (.const "M.first" (.arrow .int .int)) (.const "first" .int)))
  unless (Thm.qualifyModuleConsts "M" names collision).toOption.isNone do
    throw <| IO.userError "captured an already qualified name"
  let child ← IO.ofExcept (Thm.refl (.const "M.Child.first" .int))
  let parent ← IO.ofExcept (Thm.qualifyModuleConsts "M" names child)
  unless alphaEq 10 parent.concl child.concl do throw <| IO.userError "renamed child constant"
  let check (xy script : String) (reason := "") := do
    let r := verifyProjectModules [("M.xy", xy)] [("M.xy", "M.hol", "proof M\n" ++ script)]
    match r with
    | .ok _ => unless reason.isEmpty do throw <| IO.userError s!"missing diagnostic: {reason}"
    | .error e => unless !reason.isEmpty && e.contains reason do throw <| IO.userError e
  let library := "core module M exposing (run)\nhidden : Int -> Bool\nhidden n = n > 0\nrun : Int -> Int\nrun n = n\n"
  let contract := "requires run (n : Int) : hidden n\n"
  check library contract "public contract"
  check (library.replace "(run)" "(run, hidden)") contract
  check (library.replace "(run)" "(hidden)") contract
  check "core module M exposing (Key, run)\ndata Key = K Int\nrun : Key -> Int\nrun _ = 0\n"
    "traps_unless run (k : Key) : k = K 0\n" "hidden constructor"
  let sources := [("Parent/Lib.xy", "core module Parent.Lib exposing (keep)\nkeep : a -> b -> a\nkeep x _ = x\n"),
    ("Client.xy", "core module Client exposing (value)\nimport Parent.Lib\nvalue : Int\nvalue = Lib.keep 42 False\n")]
  let prove (n : Nat) := verifyProjectModules sources
    [("Parent/Lib.xy", "Lib.hol", "proof Parent.Lib\ntheorem kept : forall (x : a) (y : b). keep x y = x by simp [keep]\n"),
     ("Client.xy", "Client.hol", s!"proof Client\ntheorem answer : value = {n} by grind [value, Parent.Lib.kept]\n")]
  discard <| IO.ofExcept (prove 42)
  unless (prove 43).toOption.isNone do throw <| IO.userError "specialized theorem proved incorrect client answer"

/-- Exercise proof discovery through the real CLI, not an explicitly supplied proof string. -/
def testProofGate : IO Unit := IO.FS.withTempDir fun dir => do
  testNominalInterfaces
  testRecursiveInterfaces
  testSignatureTransport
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
