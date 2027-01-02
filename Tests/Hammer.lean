import Xylem.Core.Compile
import Xylem.Shell.Hammer

namespace Xylem.Tests

open Xylem.Core Xylem.Pure Xylem.Shell

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [hammer]: {label}"

private def source := "core module Probe exposing (twice)\n\ndbl : Int -> Int\ndbl x = x + x\n\ntwice : Int -> Int\ntwice x = dbl (dbl x)\n"
private def good := "theorem twice_spec : forall (x : Int). twice x = dbl (x + x) by hammer\n"
private def bad := "theorem bad : forall (x : Int). x > 0 -> x > 10 by hammer\n"

private def fake (dir : System.FilePath) (name script : String) : IO ExternalSolver := do
  let path := dir / name
  IO.FS.writeFile path ("#!/bin/sh\n" ++ script ++ "\n")
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }
  return { name, path := path.toString, kind := .smt }

private def testWitnesses (t : HammerTarget) : IO Unit := do
  let vars := [("v_x", "x")]
  check "projected variable named timeout" (!solverTimedOut { exitCode := 0, stdout := "sat\n((v_timeout 1))", stderr := "" })
  check "negative and multiline assignment" (parseSmtModelBindings vars "sat\n(\n(v_x (- 12))\n)" == [("x", "-12")])
  for raw in ["timeout", "unknown\n((v_x 1))", "sat\n((v_x timeout))", "sat\n((v_x 1)",
              "sat\n((v_x 1))\n(error \"bad\")", "sat\n((v_other 1))", "sat\n((v_x 1) (v_other 2))"] do
    check s!"reject failed query {raw}" (parseSmtModelBindings vars raw).isEmpty
  let valid (target : HammerTarget) (bs : List (String × String)) := (validateHammerWitness target bs).toOption.isSome
  check "valid assignment" (valid t [("x", "1")])
  for bs in [[], [("x", "0")], [("x", "11")], [("x", "true")], [("x", "1"), ("x", "1")]] do
    check "missing, wrong, duplicate or vacuous assignment" (!valid t bs)
  let sub := { t with goal := HolTerm.lt (.intLit 10) (.var "n" .int), hyps := [("pos", .lt (.intLit 0) (.var "n" .int))] }
  check "local assumptions must themselves hold" (valid sub [("n", "2")] && !valid sub [("n", "-1")])
  check "do not validate a shadowed binder" (!valid { t with goal := .forall "x" .int t.goal } [("x", "1")])
  check "Bool assignment" (valid { t with goal := .forall "p" .bool (.var "p" .bool) } [("p", "false")])
  check "closed contradiction" (valid { t with goal := .eq (.intLit 0) (.intLit 1) } [])
  check "trailing tactic text rejected" ((replayHammerTactic sub "arith by arith").toOption.isNone)

private def testRace (dir : System.FilePath) (t f : HammerTarget) : IO Unit := do
  let slow <- fake dir "slow" "echo started > \"$0.started\"\n(sleep 1; echo leak > \"$0.leak\") &\nwait"
  let fast <- fake dir "fast" "sleep 0.08\necho unsat\necho '(def_0 def_1)'"
  let queued <- fake dir "queued" "echo ran > \"$0.called\""
  let .proved "kernel" _ _ <- hammerTarget t [queued] | throw <| IO.userError "hammer: missed native MePo proof"
  check "native succeeds before spawning" (!(<- (dir / "queued.called").pathExists))
  let .proved "fast" (.tactic tactic) _ <- hammerExternal t [slow, fast, queued] ((<- IO.monoMsNow) + 3000) 2
    | throw <| IO.userError "hammer: faster worker did not win"
  check "a slow worker started but not the third job" ((<- (dir / "slow.started").pathExists) && !(<- (dir / "queued.called").pathExists))
  check "external proof replays" (verifyModulesWithProof [("Probe.xy", source)] "Probe.hol"
    ("proof Probe\n" ++ good.replace "hammer" tactic) false).toOption.isSome
  let liar <- fake dir "liar" "echo unsat\necho '(def_0 thm_9999)'"
  let unknown <- fake dir "unknown" "echo unknown"
  let model (name reply : String) := fake dir name ("case \"$1\" in *values.smt2) " ++ reply ++ ";; *) echo sat;; esac")
  let witness <- model "witness" "echo sat; echo '((v_x 1))'"
  let wrong <- model "wrong" "echo sat; echo '((v_x 30))'"
  let timeout <- model "nomodel" "echo timeout"
  let incomplete <- model "partial" "echo sat; echo '()'"
  check "solver claim without proof" ((<- hammerTarget f [liar]) matches .unreconstructed ..)
  check "not a concrete witness" ((<- hammerTarget f [incomplete]) matches .failed ..)
  check "timeout not a witness" ((<- hammerTarget f [timeout]) matches .timedOut ..)
  check "inconclusive" ((<- hammerTarget f [unknown]) matches .failed ..)
  check "a model cannot certify itself" ((<- hammerTarget f [wrong]) matches .candidate ..)
  check "uncertified answers never stop the race" ((<- hammerTarget f [liar, wrong, witness] 3 1) matches .counterexample "witness" [("x", "1")])
  let delayed <- fake dir "delayed" "case \"$1\" in *values.smt2) sleep 5;; *) sleep 0.65; echo sat;; esac"
  let start <- IO.monoMsNow
  let result <- hammerExternal f [delayed] (start + 1000) 1
  let elapsed := (<- IO.monoMsNow) - start
  check s!"model received no fresh timeout: {elapsed} ms" (elapsed < 1500 && (result matches .timedOut ..))
  check "cancelled the slow worker's descendants" (!(<- (dir / "slow.leak").pathExists))

private def testCli (dir : System.FilePath) : IO Unit := do
  let exe := (← IO.currentDir) / ".lake/build/bin/xylem"
  let run (args : Array String) := IO.Process.output
    { cmd := exe.toString, args, cwd := some dir, env := #[("PATH", some dir.toString)] }
  let hol := dir / "Probe.hol"
  IO.FS.writeFile (dir / "Probe.xy") source
  let z3 <- fake dir "z3" "case \"$1\" in -version) echo 'Z3 version test';; *) case \"$2\" in *values.smt2) echo timeout;; *) echo sat;; esac;; esac"
  let listed <- run #["hammer", "--list-solvers"]
  check "list versions without a project" (listed.exitCode == 0 && listed.stdout.contains "structural induction" && listed.stdout.contains "Z3 version test" &&
    listed.stdout.contains z3.path && listed.stdout.contains "alt-ergo: not installed" && listed.stdout.contains "veriT: not installed")
  for args in [#["hammer", "--jobs", "0"], #["hammer", "--solvers", "missing"], #["verify", "--solvers", "none"],
               #["hammer", "--jobs", "9"], #["hammer", "--list-solvers", "Probe.xy"]] do
    check s!"rejected flags: {args}" ((<- run args).exitCode == 1)
  let batch := "proof Probe\n-- λ by hammer\n" ++ good.replace "by hammer" "by {- hammer -}\n  hammer" ++
    "theorem second : 2 = 2 by hammer theorem third : 1 = 1 by hammer\n"
  IO.FS.writeFile hol batch
  let res <- run #["hammer", "--solvers", "none", "Probe.xy"]
  check s!"batch replay: {res.stderr}" (res.exitCode == 0 && res.stdout.contains "3 goal(s) replayed offline" &&
    res.stdout.contains "Try this: by simp" && (<- IO.FS.readFile hol) == batch)
  check "ordinary verify still rejects placeholders" ((<- run #["verify", "Probe.xy"]).exitCode == 1)
  for invalid in [batch ++ "theorem also_bad : 1 = 0 by arith\n",
                  "proof Probe\ntheorem wrong : 1 = 0 proof show 1 = 1 by hammer qed\n"] do
    IO.FS.writeFile hol invalid
    let replay <- run #["hammer", "Probe.xy"]
    check "no suggestions before full-file verification" (replay.exitCode == 1 && replay.stderr.contains "offline replay failed" && !replay.stdout.contains "Try this")
  IO.FS.writeFile hol "proof Probe\ndischarge_all by hammer\n"
  check "even a vacuous placeholder is rejected" ((<- run #["verify", "Probe.xy"]).exitCode == 1)
  IO.FS.writeFile hol ("proof Probe\n" ++ bad)
  let timed <- run #["hammer", "Probe.xy"]
  check "no misleading counterexample diagnostic" (timed.exitCode == 1 && timed.stderr.contains "timed out" && !timed.stderr.contains "counterexample")
  IO.FS.writeFile (dir / "Other.hol") ("proof Probe\n" ++ good)
  let explicit <- run #["hammer", "Probe.xy", "--proof", "Other.hol"]
  check "explicit proof overrides sibling for replay" (explicit.exitCode == 0 && explicit.stdout.contains "Other.hol")
  IO.FS.writeFile (dir / "xylem.toml") "[package]\nname = \"probe\"\nentry = \"Strict.xy\"\n[verify]\nno_traps_in_core = true\n"
  IO.FS.writeFile (dir / "Strict.xy") "core module Strict exposing (identity)\n\nidentity : Int -> Int\nidentity x = x + 0\n"
  IO.FS.writeFile (dir / "Strict.hol") "proof Strict\ndischarge_all by hammer\n"
  let directive <- run #["hammer", "--solvers", "none"]
  check "replace entire discharge directive" (directive.exitCode == 0 && directive.stdout.contains "Try this: discharge_all by arith")
  IO.FS.writeFile (dir / "Strict.hol") "proof Strict\n"
  let missing <- run #["hammer", "--proof", "Strict.hol", "--solvers", "none"]
  check "append implicit obligation at explicit override" (missing.exitCode == 0 && missing.stdout.contains "obligation identity_int_overflow_1 : by arith")
  -- The proof of `priorityBonus_bounds` must be replayed before the directive that uses it;
  -- extraction must not also append the directive's obligations as missing.
  let broker := (← IO.currentDir) / "examples/job_broker/src/Core/Protocol"
  IO.FS.writeFile (dir / "Protocol.xy") (<- IO.FS.readFile (broker.toString ++ ".xy"))
  let original <- IO.FS.readFile (broker.toString ++ ".hol")
  IO.FS.writeFile (dir / "Protocol.hol") (original.replace "by simp [priorityBonus]" "by hammer")
  IO.FS.writeFile (dir / "xylem.toml") "[package]\nname = \"probe\"\nentry = \"Protocol.xy\"\n[verify]\nno_traps_in_core = true\n"
  let strict <- run #["hammer", "--solvers", "none"]
  check s!"induction branches and later directive: {strict.stderr}" (strict.exitCode == 0 && strict.stdout.contains "priorityBonus_bounds.High" && strict.stdout.contains "replayed offline")

/-- The live test deliberately bypasses native discovery, not certification. It
    tests one equational goal understood by every adapter, including FOF-only ATPs. -/
def testHammer : IO Unit := do
  let targets <- IO.ofExcept (collectProjectHammerTargets [("Probe.xy", source)] [("Probe.xy", "Probe.hol", "proof Probe\n" ++ good ++ bad)])
  let [t, f] := targets | throw <| IO.userError "FAIL [hammer]: expected two targets"
  testWitnesses f
  IO.FS.withTempDir fun dir => do
    testRace dir t f
    testCli dir
  -- Real SMT syntax check: one definition at three different types, plus
  -- function-valued arguments. Bypass native search, not reconstruction.
  let xy := "std/Std/Maybe.xy"
  let m <- IO.FS.readFile xy
  let script := r#"proof Std.Maybe
theorem compose : forall (m : Maybe a) (f : a -> b) (g : b -> c) (h : a -> c).
  (forall (x : a). g (f x) = h x) -> map (map m f) g = map m h by hammer
"#
  let [comp] <- IO.ofExcept (collectProjectHammerTargets [(xy, m)] [(xy, "Maybe.hol", script)])
    | throw <| IO.userError "missing composition goal"
  for solver in <- discoverHammerSolvers do
    if ["z3", "cvc5"].contains solver.name then
      let reply <- hammerExternal comp [solver] ((<- IO.monoMsNow) + 3000)
      let .proved name p _ := reply | throw <| IO.userError s!"{solver.name}: {repr reply}"
      check s!"{name} composed map" (name == solver.name &&
        (verifyModulesWithProof [(xy, m)] "Maybe.hol" (script.replace "by hammer" p.render) false).toOption.isSome)
    let result <- hammerExternal t [solver] ((<- IO.monoMsNow) + 3000)
    let .proved name (.tactic tac) _ := result | throw <| IO.userError s!"FAIL [hammer]: {solver.name}: {repr result}"
    check s!"{name} offline replay" (name == solver.name &&
      (verifyModulesWithProof [("Probe.xy", source)] "Probe.hol" ("proof Probe\n" ++ good.replace "hammer" tac) false).toOption.isSome)

end Xylem.Tests
