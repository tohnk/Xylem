import Xylem.Core.Compile
import Xylem.Shell.Hammer

namespace Xylem.Tests.HammerPlan

open Xylem.Core Xylem.Pure Xylem.Shell

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [hammer plan]: {msg}"

/-- Replace the *whole* checked proof with one hole. Keep the exact statement,
    contracts, imports and later proofs (which can depend on this statement).
    Check the actual CLI suggestion by pasting it back, not just its internal Thm. -/
private def exampleGoal (path statement : String) (arms : List String) (old wrong : String) : IO Unit := do
  let original <- IO.FS.readFile (path ++ ".hol")
  let source <- IO.FS.readFile (path ++ ".xy")
  let [before, rest] := original.splitOn (statement ++ "\nproof\n")
    | throw <| IO.userError s!"missing or changed statement: {statement}"
  let _ :: tail := rest.splitOn "\nqed\n" | throw <| IO.userError "missing proof"
  check (!tail.isEmpty && source.contains old) s!"example fixture changed: {path}"
  let replace (pr : String) := before ++ statement ++ "\n" ++ pr ++ "\n" ++ String.intercalate "\nqed\n" tail
  let challenge := replace "  by hammer"
  let exe := (← IO.currentDir) / ".lake/build/bin/xylem"
  IO.FS.withTempDir fun dir => do
    let hol := dir / "Main.hol"
    let xy := dir / "Main.xy"
    IO.FS.writeFile (dir / "xylem.toml") "[package]\nname = \"plan\"\nentry = \"Main.xy\"\n[verify]\nno_traps_in_core = true\n"
    IO.FS.writeFile xy source
    IO.FS.writeFile hol challenge
    let run (args : Array String) := IO.Process.output { cmd := exe.toString, args, cwd := some dir }
    let native := #["hammer", "--solvers", "none"]
    let result <- run native
    check (result.exitCode == 0 && result.stdout.contains "[kernel]" && result.stdout.contains "1 goal(s) replayed offline" &&
      (<- IO.FS.readFile hol) == challenge) s!"{path}: {result.stderr}{result.stdout}"
    let [_, answer] := result.stdout.splitOn ": Try this:\n" | throw <| IO.userError result.stdout
    let [proof, _] := answer.splitOn "\nhammer:" | throw <| IO.userError answer
    check (proof.startsWith "proof\n  induction " && proof.endsWith "\nqed" && !proof.contains "hammer" &&
      arms.all (fun arm => proof.contains ("case " ++ arm ++ " "))) s!"missing case in {proof}"
    IO.FS.writeFile hol (replace proof)
    let replay <- run #["verify"]
    check (replay.exitCode == 0) s!"pasted {path}: {replay.stderr}"
    -- Neither the original answer nor a fresh search should pass on a changed program.
    IO.FS.writeFile xy (source.replace old wrong)
    let rejected <- run #["verify"]
    let name := ((statement.drop 8).takeWhile (· != ' ')).toString
    check (rejected.exitCode != 0 && rejected.stderr.contains s!"theorem `{name}`") s!"{path}: {rejected.stderr}"
    IO.FS.writeFile hol challenge
    let miss <- run native
    check (miss.exitCode != 0 && miss.stderr.contains "inconclusive" && !miss.stdout.contains "Try this")
      s!"reported a partial plan for {path}: {miss.stderr}{miss.stdout}"
    IO.println s!"{path}: native discovery from statement alone, {arms.length} cases, strict replay and mutation rejection"

private def src := r#"core module Plan exposing (Side(..), Tree(..), value, tag, rev)

data Side = Red | Blue
data Tree a = Leaf a | Node (Box (Tree a)) (Box (Tree a))

value : Side -> Int
value x =
  case x
    | Red -> 1
    | Blue -> 2

tag : Side -> Side -> Int
tag x y = value x + value y

rev : Tree a -> Tree a
rev t =
  case t
    | Leaf n -> Leaf n
    | Node a b -> Node (Box.new (rev (Box.unbox b))) (Box.new (rev (Box.unbox a)))
"#

private def targets (script : String) (strict := false) : IO (List HammerTarget) :=
  IO.ofExcept (collectProjectHammerTargets [("Plan.xy", src)] [("Plan.xy", "Plan.hol", script)] strict)

private def solve (script : String) (ts : List HammerTarget) : IO String := do
  check (!ts.isEmpty) "no targets"
  let results <- ts.mapM fun t => do
    let some (proof, th) := planHammerProof t | throw <| IO.userError s!"could not plan {t.name}: {t.goal.render}"
    check (alphaEq 1024 th.concl t.goal && th.hyps.all (fun h => t.hyps.any (fun (_, p) => alphaEq 1024 h p)))
      s!"{t.name} changed the goal or hypotheses"
    return { target := t, solver := "kernel", proof : HammerSuggestion }
  let (text, _) <- IO.ofExcept (renderHammerProof script results)
  return text

private def testTrees : IO Unit := do
  let script := r#"proof Plan
-- preserve λ, even inside `by hammer`
theorem nested : forall (x : Side) (y : Side). tag x y <= 4 by {- λ -} hammer
theorem reverse : forall (t : Tree a). rev (rev t) = t by hammer
theorem capture : forall (n : Int) (t : Tree Int). rev (rev t) = t /\ n = n by hammer
theorem both : (forall (x : Side). 1 <= value x) /\ (forall (x : Side). value x <= 2) by hammer
theorem smaller : forall (x : Side) (y : Side). tag x y <= 4
proof induction x case Red => by hammer {- qed -} case Blue => by hammer {- case -} qed
theorem subproof : forall (x : Side). 1 <= value x
proof
  have h : forall (y : Side). value y <= 2 by hammer
  show forall (x : Side). 1 <= value x by hammer
qed
theorem fixed : forall (x : Side). 1 <= value x proof fix x : Side by hammer qed
"#
  let ts <- targets script
  let t :: tree :: _ := ts | throw <| IO.userError "missing induction targets"
  check (ts.length == 9 && ts.filterMap (·.stepBeforeCase?) == [true, false, false])
    "missed a nested placeholder or mistook a comment for a case boundary"
  let result <- solve script ts
  check (result.contains "{- λ -}" && result.contains "-- preserve λ" && result.contains "induction y" &&
    result.contains "(Plan.Tree a)" && result.contains "have fact" && result.contains "case Leaf (n_1 : Int)") result
  let reports <- IO.ofExcept (verifyProjectModules [("Plan.xy", src)] [("Plan.xy", "Plan.hol", result)])
  check (reports.any (·.theoremsProved.length == 7)) "not all nested proofs replayed"
  -- Two binary splits need 1 + 2 + 4 nodes, not a fresh budget per branch.
  check ((planHammerProof t 3 7).isSome && (planHammerProof t 3 6).isNone &&
    (planHammerProof t 2 64).isNone && (planHammerProof t 10 0).isNone) "depth or node budget was reset"
  let some (proof, _) := planHammerProof tree | throw <| IO.userError "missing tree proof"
  for bad in [proof.render ++ " by arith", proof.render.replace "case Leaf" "case Node",
      proof.render.replace "(Plan.Tree a)" "Int", proof.render.replace "Plan.Tree" "Other.Tree",
      proof.render.replace "by simp [rev]" "by hammer"] do
    check (bad != proof.render && (replayHammerProof tree bad).toOption.isNone) s!"invalid plan replayed: {bad}"
  let [wrong] <- targets "proof Plan\ntheorem wrong : forall (t : Tree Int). rev t = t by hammer"
    | throw <| IO.userError "missing false target"
  check (planHammerProof wrong).isNone "accepted a one-sided reversal as identity"
  for placeholder in ["", "discharge_all by hammer", "obligation tag_int_overflow_1 : by hammer"] do
    let file := "proof Plan\n" ++ placeholder ++ "\n"
    let replay <- solve file (<- targets file true)
    check (replay.contains "obligation tag_int_overflow_1 : proof" && !replay.contains "hammer") replay
    let [rep] <- IO.ofExcept (verifyProjectModules [("Plan.xy", src)] [("Plan.xy", "Plan.hol", replay)] true)
      | throw <| IO.userError "missing strict report"
    check (rep.obligationsProved == 1) "structured obligation not checked"

-- A library can expose facts about functions that reference private helpers.
-- Prove a conditional lemma's premise recursively, without opening the helper.
private def testLibrary : IO Unit := do
  let lib := r#"core module Flags exposing (Side(..), value, report, count)

data Side = Red | Blue

value : Side -> Int
value x =
  case x
    | Red -> 1
    | Blue -> 2

hidden : Int -> Int
hidden x = x

report : Int -> Int
report n = hidden n

count : Bool -> Int
count b =
  case
    | b -> hidden 1
    | otherwise -> hidden 1
"#
  let laws := r#"proof Flags
theorem reportLaw : forall (n : Int). (forall (x : Side). 1 <= value x) -> report n = n by simp [report, hidden]
theorem on : forall (b : Bool). b -> count b = 1 by simp [count, hidden]
theorem off : forall (b : Bool). (~b) -> count b = 1 by simp [count, hidden]
"#
  let client := r#"core module Use exposing (run, score)

import Flags exposing (Side(..))

run : Int -> Int
run n = Flags.report n

score : Side -> Int
score x = Flags.value x
"#
  let script := r#"proof Use
theorem guarantee : forall (n : Int). run n = n by hammer
theorem specialize : (forall (x : Side). 1 <= Flags.value x) -> Flags.report 1 = 1 by hammer
theorem binary : forall (b : Bool). Flags.count b = 1 by hammer
theorem alternatives : forall (n : Int). (n = 1 \/ n = 2) -> Flags.report n = n by hammer
"#
  let sources := [("Flags.xy", lib), ("Use.xy", client)]
  let files (text : String) := [("Flags.xy", "Flags.hol", laws), ("Use.xy", "Use.hol", text)]
  let ts <- IO.ofExcept (collectProjectHammerTargets sources (files script) true)
  check (ts.length == 4 && ts.all (fun t => (t.theory.findDef "Flags.report").isNone)) "opaque body exposed"
  let answer <- solve script ts
  for key in ["unfold run", "induction x", "by simp [Flags.reportLaw]", "by exact Flags.reportLaw",
      "cases b", "assume h", "cases_or h"] do
    check (answer.contains key) s!"missing {key}: {answer}"
  let _ <- IO.ofExcept (verifyProjectModules sources (files answer) true)
  let [noLaw] <- IO.ofExcept (collectProjectHammerTargets sources [("Use.xy", "Use.hol",
    "proof Use\ntheorem noLaw : Flags.report 1 = 1 by hammer")] true)
    | throw <| IO.userError "missing opaque target"
  check (planHammerProof noLaw).isNone "invented a theorem about a hidden implementation"

def run : IO Unit := do
  exampleGoal "examples/job_broker/src/Core/Protocol"
    "theorem priorityBonus_bounds : forall (p : Priority). 1 <= priorityBonus p /\\ priorityBonus p <= 4"
    ["Low", "Normal", "High"] "High -> 4" "High -> 5"
  exampleGoal "examples/expr_vm/src/Core/Ast"
    "theorem flipSign_inv : forall (e : Expr). flipSign (flipSign e) = e"
    ["Lit", "Neg", "Add", "Mul"] "Mul l r -> Mul " "Mul l r -> Add "
  testTrees
  testLibrary

end Xylem.Tests.HammerPlan
