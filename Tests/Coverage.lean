import Lean.Data.Json.Parser
import Xylem.Pure.Coverage
import Tests.LocalLoops
import Tests.Strict

namespace Xylem.Tests

open Xylem.Core Xylem.Pure

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [coverage]: {label}"

private def measure (sources : List (String × String)) (proofs : List (String × String × String))
    (strict := false) : IO (List ModuleCoverage) := do
  match verificationCoverage sources proofs strict (sources.map Prod.fst) with
  | .ok rows => return rows
  | .error e => throw <| IO.userError s!"FAIL [coverage]: {e}"

private def testCounts : IO Unit := do
  let scan := [("Scan.xy", localLoopProof)]
  let inv := "proof Scan\ninvariant countPositive.scan : 0 <= count /\\ count <= i /\\ i <= Array.length xs\ndischarge_all by arith\n"
  let scanProof := [("Scan.xy", "Scan.hol", inv)]
  let .ok [verified] := verifyProjectModules scan scanProof true ["Scan.xy"] | throw <| IO.userError "scan did not verify"
  for strict in [false, true] do
    let [row] <- measure scan scanProof strict | throw <| IO.userError "missing scan"
    check "loop VCs count, lifted helpers and local invariants are not public API"
      (verified.obligationsTotal > 1 && row.obligations == some verified.obligationsTotal && row.unresolved.isEmpty && row.failure.isNone &&
        (row.api matches [("Scan.countPositive", .unconditional)]))
  let weak := inv.replace "0 <= count" "0 < count"
  check "invalid mandatory invariant is an error in preview"
    (verificationCoverage scan [("Scan.xy", "Scan.hol", weak)] false ["Scan.xy"]).toOption.isNone
  let [broken] <- measure scan [] | throw <| IO.userError "missing scan without invariant"
  check "unproven loop blocks the entry point in preview"
    (broken.failure.isSome && !broken.unresolved.isEmpty && (broken.api matches [(_, .unproven _)]))
  let some v := (strictConditionKinds "soft").head? | throw <| IO.userError "missing guards fixture"
  let guards := [v]
  let [guarded] <- measure guards [("V.xy", "V.hol", strictConditionKindsProof)] | throw <| IO.userError "missing guards"
  let report := Coverage.render [guarded] false false
  check "both kinds of condition are visible" (report.contains "V.soft: traps_unless" && report.contains "V.hard: requires")
  let records <- measure [("Pair.xy", "core module Pair exposing (P(..), flip)\nrecord P = { x : Int, y : Int }\nflip : P -> Int\nflip p = -p.y\n")]
    [("Pair.xy", "Pair.hol", "proof Pair\ntraps_unless flip (p : P) : i64Min < p.y /\\ p.y <= i64Max\n")]
  for text in [Coverage.render records false false, Coverage.renderJson records false false] do
    check "public contracts retain actual projection names" (text.contains "p.y" && !text.contains "_rf")
  let [steady] <- measure [("V.xy", steadyModule)] [] | throw <| IO.userError "missing steady"
  check "higher-order proof is conditional" (steady.api matches [("V.steady", .conditional none true)])
  let some (_, caller, _) := steadyCallers.head? | throw <| IO.userError "missing clock"
  let handoff <- measure [("V.xy", steadyModule), ("Main.xy", caller)] []
  check "closed VCs do not certify an invalid callback handoff"
    (handoff.all (·.unresolved.isEmpty) && handoff.any (·.failure.isSome) &&
      (Coverage.render handoff false false).contains "Strict verification: blocked")
  let bad := "core module Unproved exposing (x)\n\nx : Int -> Int\nx n = -n\n"
  for proof in ["proof Other\n", "proof Unproved\ntheorem bad : 1 = 0 by arith\n", "proof Unproved\ninvalid\n"] do
    check "invalid proof rejected in preview"
      (verificationCoverage [("U.xy", bad)] [("U.xy", "U.hol", proof)] false ["U.xy"]).toOption.isNone
  -- Strict auto-discharge can prove this `requires` call, but relaxed verification requires a proof.
  let source := "core module M exposing (f, g)\n\nf : Int -> Int\nf x = x\n\ng : Int -> Int\ng n = f n\n"
  let proofs := [("M.xy", "M.hol", "proof M\nrequires f (x : Int) : x = x\n")]
  check "the preview cannot mask a failed configured verification"
    ((verificationCoverage [("M.xy", source)] proofs false ["M.xy"]).toOption.isNone &&
      (← measure [("M.xy", source)] proofs true).all (·.failure.isNone))

private def testCli : IO Unit := IO.FS.withTempDir fun dir => do
  let exe := (← IO.currentDir) / ".lake/build/bin/xylem"
  let std := dir / "lib"
  IO.FS.createDirAll (std / "Std")
  let cli (args : Array String) := IO.Process.output {
    cmd := exe.toString, args, cwd := some dir, env := #[("XYLEM_STD_DIR", some std.toString)] }
  let verify := cli #["verify", "--coverage"]
  let manifest (strict : Bool) := IO.FS.writeFile (dir / "xylem.toml")
    ("[package]\nname = \"coverage\"\nentry = \"B.xy\"\n\n[verify]\nno_traps_in_core = " ++ toString strict ++ "\n")
  let lib := strictLibrary.replace "total, each)" "total, each, test_extra)" ++ "\ntest_extra : Bool\ntest_extra = True\n"
  IO.FS.writeFile (std / "Std/Demo.xy") lib
  IO.FS.writeFile (std / "Std/Demo.hol") strictLibraryProof
  IO.FS.writeFile (std / "Std/Other.xy") "core module Std.Other exposing (identity)\nidentity : Int -> Int\nidentity x = x\n"
  IO.FS.writeFile (std / "Std/Runtime.xy") "shell module Std.Runtime exposing (identity)\nidentity : Int -> Int\nidentity x = x\n"
  manifest true
  let library <- cli #["verify", "--coverage", "std"]
  check s!"all public non-test core functions: {library.stdout} {library.stderr}"
    (library.exitCode == 0 && library.stdout.contains "5/6 (83.3%)" && !library.stdout.contains "Std.Runtime" &&
      library.stdout.contains "Std.Demo.negate: traps_unless" && library.stdout.contains "Std.Demo.viaNegate" &&
      library.stdout.contains "precondition: 1" && library.stdout.contains "Demo.xy:13:")
  let libJson <- cli #["verify", "--json", "std", "--coverage"]
  let some data := (Lean.Json.parse libJson.stdout).toOption
    | throw <| IO.userError s!"invalid coverage JSON: {libJson.stdout}"
  check "JSON preserves the three API states, conditions and first blockers"
    (libJson.exitCode == 0 && (data.getObjVal? "target").toOption == some (.str "std") &&
      libJson.stdout.contains "\"status\":\"unconditional\"" && libJson.stdout.contains "\"status\":\"conditional\"" &&
      libJson.stdout.contains "\"status\":\"unproven\"" && libJson.stdout.contains "traps_unless" &&
      libJson.stdout.contains "\"line\":13" && !libJson.stdout.contains "test_extra")
  -- No local checks: this is still not a strict project. Unrelated library modules must not count.
  IO.FS.writeFile (dir / "B.xy") "core module B exposing (go)\nimport Std.Demo as Demo\ngo : Int -> Int\ngo x = Demo.viaNegate x\n"
  let imported <- verify
  check s!"import rejection: {imported.stdout} {imported.stderr}"
    (imported.exitCode == 1 && imported.stderr.contains "does not allow" && imported.stdout.contains "0/0 (n/a)" &&
      imported.stdout.contains "0/1 (0.0%)" && imported.stdout.contains "Demo.xy:13:" && !imported.stdout.contains "Std.Other")
  let a := "core module A exposing (twice, neg)\n\nhidden : Int -> Int\nhidden x = x + x\n\ntwice : Int -> Int\ntwice x = hidden x\n\nneg : Int -> Int\nneg x = -x\n"
  let af := "proof A\ntraps_unless neg (x : Int) : i64Min < x\n"
  let b := "core module B exposing (go, div)\nimport A\ngo : Int -> Int\ngo x = A.twice x\n\ndiv : Int -> Int -> Int\ndiv x y = x / y\n"
  IO.FS.writeFile (dir / "A.xy") a
  IO.FS.writeFile (dir / "B.xy") b
  for strict in [false, true] do
    manifest strict
    IO.FS.writeFile (dir / "A.hol") (af ++ if strict then "obligation neg_int_overflow_1 : by arith\n" else "")
    let normal <- cli #["verify"]
    let result <- verify
    let machine <- cli #["verify", "--coverage", "--json"]
    let parsed := Lean.Json.parse machine.stdout
    check "JSON keeps preview vs strict exit status and reports the failure"
      (machine.exitCode == result.exitCode && (parsed.bind (·.getObjVal? "strict")).toOption == some (.bool strict) &&
        machine.stdout.contains "\"failure\":{" && machine.stdout.contains "div_by_zero")
    check s!"manifest policy: {result.stdout} {result.stderr}"
      (normal.exitCode == result.exitCode && result.exitCode == (if strict then 1 else 0) &&
        result.stdout.contains "1/3 (33.3%)" && result.stdout.contains "1/4 (25.0%)" &&
        result.stdout.contains "Unresolved core obligations (2)" && result.stdout.contains "div_by_zero: 1" &&
        result.stdout.contains "int_overflow: 2" && result.stdout.contains "A.xy:4:" && result.stdout.contains "B.xy:7:" &&
        result.stdout.contains "A.twice, B.go" && result.stdout.contains "Strict verification: blocked")
  IO.FS.writeFile (dir / "A.xy") (a.replace "x + x" "x")
  IO.FS.writeFile (dir / "B.xy") (b.replace "div x y = x / y" "div x _y = x")
  let clean <- cli #["verify", "B.xy", "--coverage"]
  check s!"strict project after fixes: {clean.stdout} {clean.stderr}"
    (clean.exitCode == 0 && clean.stdout.contains "4/4 (100.0%)" && clean.stdout.contains "Strict verification: passed")
  for args in [#["verify", "--json"], #["verify", "--coverage", "--proof", "A.hol"], #["verify", "std", "B.xy", "--coverage"],
      #["build", "--coverage"], #["verify", "--coverage", "--coverage"]] do
    let res <- cli args
    check s!"rejected flags {args}" (res.exitCode == 1 && res.stderr.contains "--coverage")

def testCoverage : IO Unit := do
  let tricky := "a path with \"quotes\" \\ λ🌳" ++ String.ofList ((List.range 32).map Char.ofNat)
  let row : ModuleCoverage := { name := tricky, layer := .core }
  let name := do
    let root ← Lean.Json.parse (Coverage.renderJson [row] false false)
    let mods ← root.getObjVal? "modules" >>= Lean.Json.getArr?
    let some m := mods[0]? | throw "expected one module"
    m.getObjVal? "name" >>= Lean.Json.getStr?
  check "JSON preserves punctuation, control characters and Unicode" (name.toOption == some tricky)
  testCounts
  testCli

end Xylem.Tests
