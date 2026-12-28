import Xylem.Core.HolKernel
import Xylem.Core.Isar
import Xylem.Pure.SmtExport
import Xylem.Pure.TptpExport

namespace Xylem.Shell

open Xylem.Core
open Xylem.Pure

/-!
Layer 3 Thin IO Multi-Solver Sledgehammer Bridge (`Xylem/Shell/Hammer.lean`).
- Auto-discovers installed external solvers from `[z3, cvc5, vampire, eprover, zipperposition, spass]`.
- Runs discovered solvers in parallel with short timeouts (`IO.asTask`).
- **ZERO EXTERNAL SOLVERS IN THE TCB:** Every `unsat`/refutation premise set returned by any
  external solver MUST pass through `reconstructFromPremiseNames` → `HolKernel.reconstructWithPremises`,
  which builds a genuine opaque `HolKernel.Thm` via `Thm.*` rules and minimizes the offline tactic
  (`Try this: by arith | simp [...] | grind [...] | blast [...]`).
- When an SMT solver returns `sat`, runs a quick `(get-model)` query and surfaces Nitpick-style
  concrete counterexample variable assignments!
-/

inductive ExternalSolverKind where
  | smt
  | tptp
  deriving Repr, BEq

structure ExternalSolver where
  name : String
  path : String
  kind : ExternalSolverKind
  deriving Repr, BEq

inductive HammerResult where
  | proved (solver : String) (tactic : String) (thm : Thm)
  | counterexample (solver : String) (bindings : List (String × String)) (rawModel : String)
  | unreconstructed (solver : String) (usedDefs : List String) (usedThms : List String) (reason : String)
  | failed (reason : String)
  deriving Repr

/-- **Trusted LCF Reconstruction Seam (pure, testable without external processes!).**
    Takes untrusted premise names `(candDefs, candThms)` proposed by an external solver and
    reconstructs a genuine `HolKernel.Thm` + minimized offline tactic call.
    If the goal is false or the premises are insufficient, `HolKernel` ALWAYS rejects! -/
def reconstructFromPremiseNames (target : HammerTarget)
    (candDefs : List String) (candThms : List String) : Except String (String × Thm) := do
  let hyps := target.hyps.map Prod.snd
  let validDefs := candDefs.filter (fun dn => (target.theory.findDef dn).isSome)
  let validThms : List (String × Thm) :=
    candThms.filterMap fun tn =>
      match target.provedThms.find? (fun (k, _) => k == tn) with
      | some item => some item
      | none => none
  let (initTac, initThm) <- reconstructWithPremises target.theory validDefs validThms hyps target.goal
  -- Greedy premise minimization: drop unnecessary defs/theorems while still LCF-reconstructible!
  let (minDefs, curTac1, curThm1) :=
    validDefs.foldl (fun (st : List String × String × Thm) dn =>
      let (ds, _, _) := st
      let trial := ds.filter (· != dn)
      match reconstructWithPremises target.theory trial validThms hyps target.goal with
      | .ok (newTac, newTh) => (trial, newTac, newTh)
      | .error _ => st) (validDefs, initTac, initThm)
  let (_, finalTac, finalThm) :=
    validThms.foldl (fun (st : List (String × Thm) × String × Thm) item =>
      let (ts, _, _) := st
      let trial := ts.filter (fun (k, _) => k != item.1)
      match reconstructWithPremises target.theory minDefs trial hyps target.goal with
      | .ok (newTac, newTh) => (trial, newTac, newTh)
      | .error _ => st) (validThms, curTac1, curThm1)
  return (finalTac, finalThm)

private def isExecutableFile (p : System.FilePath) : IO Bool := do
  if !(<- p.pathExists) then return false
  if (<- p.isDir) then return false
  return true

private def findBinaryOnPath (name : String) : IO (Option String) := do
  let extraDirs := ["/opt/homebrew/bin", "/usr/local/bin", "/usr/bin"]
  let pathDirs :=
    match <- IO.getEnv "PATH" with
    | some p => p.splitOn ":"
    | none => []
  for dir in pathDirs ++ extraDirs do
    if !dir.isEmpty then
      let cand : System.FilePath := System.FilePath.mk dir / name
      if <- isExecutableFile cand then
        return some cand.toString
  return none

/-- Auto-discover installed external SMT & first-order ATP solvers on the host machine. -/
def discoverHammerSolvers : IO (List ExternalSolver) := do
  let candidates : List (String × ExternalSolverKind) :=
    [ ("z3", .smt)
    , ("cvc5", .smt)
    , ("vampire", .tptp)
    , ("eprover", .tptp)
    , ("zipperposition", .tptp)
    , ("spass", .tptp) ]
  let mut found : List ExternalSolver := []
  for (name, kind) in candidates do
    if let some path <- findBinaryOnPath name then
      found := found ++ [{ name := name, path := path, kind := kind }]
  return found

private def runSingleSolver (solver : ExternalSolver) (timeoutSec : Nat)
    (smtFile tptpFile : System.FilePath)
    (smtPremMap tptpPremMap : List (String × PremiseRef)) : IO (String × SolverOutcome) := do
  let timeoutMs := timeoutSec * 1000
  let (args, isSmt) : Array String × Bool :=
    match solver.name with
    | "z3" => (#[s!"-T:{timeoutSec}", smtFile.toString], true)
    | "cvc5" => (#[s!"--tlimit={timeoutMs}", smtFile.toString], true)
    | "vampire" => (#["--time_limit", s!"{timeoutSec}", "--mode", "casc", "--proof", "tptp", tptpFile.toString], false)
    | "eprover" => (#[s!"--cpu-limit={timeoutSec}", "--auto-schedule", "--tstp-format", tptpFile.toString], false)
    | "zipperposition" => (#["--timeout", s!"{timeoutSec}", "--output", "tptp", tptpFile.toString], false)
    | "spass" => (#[s!"-TimeLimit={timeoutSec}", "-TPTP", tptpFile.toString], false)
    | _ => (#[smtFile.toString], solver.kind == .smt)
  try
    let res <- IO.Process.output { cmd := solver.path, args := args }
    let combined := res.stdout ++ (if res.stderr.isEmpty then "" else "\n" ++ res.stderr)
    let outcome :=
      if isSmt then parseSmtOutput smtPremMap res.stdout
      else parseTptpOutput tptpPremMap combined
    return (solver.name, outcome)
  catch e =>
    return (solver.name, .unknown s!"process error: {e}")

private def querySmtCounterexampleModel (solver : ExternalSolver) (timeoutSec : Nat)
    (target : HammerTarget) (tmpDir : System.FilePath) : IO (List (String × String) × String) := do
  let q := encodeGoalToSmtLib2 target.theory target.provedThms target.hyps target.goal true
  let modelFile := tmpDir / s!"model_{solver.name}.smt2"
  IO.FS.writeFile modelFile q.script
  let args : Array String :=
    match solver.name with
    | "z3" => #[s!"-T:{timeoutSec}", modelFile.toString]
    | "cvc5" => #[s!"--tlimit={timeoutSec * 1000}", modelFile.toString]
    | _ => #[modelFile.toString]
  try
    let res <- IO.Process.output { cmd := solver.path, args := args }
    let binds := parseSmtModelBindings q.skolemVars res.stdout
    return (binds, res.stdout)
  catch _ =>
    return ([], "")

/-- Run the multi-solver Sledgehammer pipeline on a single `HammerTarget`:
    1. Fast offline LCF check first (`arith` / `grind []`) — instant if no external solver is even needed!
    2. Otherwise race all installed external solvers in parallel (`IO.asTask`).
    3. Replay any solver's minimal unsat-core / refutation premises strictly through `HolKernel.reconstructWithPremises`!
    4. If an SMT solver reports `sat`, fetch a Nitpick-style concrete counterexample model! -/
def hammerTarget (target : HammerTarget) (solvers : List ExternalSolver)
    (timeoutSec : Nat := 3) (tmpDir : System.FilePath := "out/hammer") : IO HammerResult := do
  -- 0. Fast zero-premise LCF check (e.g., pure `arith` or pure `Array` `grind`!)
  match reconstructFromPremiseNames target [] [] with
  | .ok (tac, th) => return .proved "kernel" tac th
  | .error _ => pure ()

  if solvers.isEmpty then
    -- Fallback: try MePo premises directly inside the LCF kernel even with no external solver!
    let (selDefs, selThms) :=
      selectPremises target.theory target.provedThms (target.hyps.map Prod.snd) target.goal 8 8
    match reconstructFromPremiseNames target (selDefs.map (·.name)) (selThms.map Prod.fst) with
    | .ok (tac, th) => return .proved "kernel" tac th
    | .error _ =>
      return .failed "no external solvers found on PATH (`z3`, `cvc5`, `vampire`, `eprover`, `zipperposition`, `spass`) and offline kernel heuristics could not close goal"

  IO.FS.createDirAll tmpDir
  let smtQuery := encodeGoalToSmtLib2 target.theory target.provedThms target.hyps target.goal false
  let tptpQuery := encodeGoalToTptp target.theory target.provedThms target.hyps target.goal
  let safeTag := String.join (target.name.toList.map fun c =>
    if ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') then String.singleton c else "_")
  let smtFile := tmpDir / s!"{safeTag}.smt2"
  let tptpFile := tmpDir / s!"{safeTag}.p"
  IO.FS.writeFile smtFile smtQuery.script
  IO.FS.writeFile tptpFile tptpQuery.script

  -- Spawn all discovered solvers in parallel!
  let tasks <- solvers.mapM fun solver =>
    IO.asTask (runSingleSolver solver timeoutSec smtFile tptpFile smtQuery.premiseMap tptpQuery.premiseMap)

  let mut solverResults : List (ExternalSolver × SolverOutcome) := []
  for (solver, task) in solvers.zip tasks do
    match <- IO.wait task with
    | .ok (_, outcome) => solverResults := solverResults ++ [(solver, outcome)]
    | .error e => solverResults := solverResults ++ [(solver, .unknown s!"task error: {e}")]

  -- 1. Try LCF kernel reconstruction on every `unsat` / refutation result!
  let mut firstUnreconstructed? : Option HammerResult := none
  for (solver, outcome) in solverResults do
    match outcome with
    | .unsat usedDefs usedThms =>
      match reconstructFromPremiseNames target usedDefs usedThms with
      | .ok (tac, th) => return .proved solver.name tac th
      | .error err1 =>
        -- Also retry with full MePo selection in case solver's unsat-core omitted a helper definition
        match reconstructFromPremiseNames target smtQuery.selectedDefs smtQuery.selectedThms with
        | .ok (tac2, th2) => return .proved solver.name tac2 th2
        | .error _ =>
          if firstUnreconstructed?.isNone then
            firstUnreconstructed? := some (.unreconstructed solver.name usedDefs usedThms err1)
    | _ => pure ()

  -- 2. Check for Nitpick-style `sat` counterexamples!
  for (solver, outcome) in solverResults do
    match outcome with
    | .sat rawOut =>
      if solver.kind == .smt then
        let (binds, fullModel) <- querySmtCounterexampleModel solver timeoutSec target tmpDir
        return .counterexample solver.name binds fullModel
      else
        return .counterexample solver.name [] rawOut
    | _ => pure ()

  -- 3. Report unreconstructed `unsat` honestly (NEVER pretend a solver claim is a proof!)
  match firstUnreconstructed? with
  | some res => return res
  | none =>
    let summary := String.intercalate "; " (solverResults.map fun (s, o) =>
      match o with
      | .unknown r => s!"{s.name}: {r}"
      | _ => s!"{s.name}: inconclusive")
    return .failed s!"all solvers inconclusive ({summary})"

end Xylem.Shell
