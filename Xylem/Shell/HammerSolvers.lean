import Xylem.Pure.TptpExport

namespace Xylem.Shell

open Xylem.Core Xylem.Pure

/-! Local solver adapters. Only the hammer command discovers or starts processes.
    A solver is a source of hints, never an authority on a HOL goal. -/

inductive ExternalSolverKind where
  | smt
  | tptp
  deriving Repr, BEq

structure ExternalSolver where
  name : String
  path : String
  kind : ExternalSolverKind
  deriving Repr, BEq

private def adapters : List (String × ExternalSolverKind × List String) :=
  [("z3", .smt, []), ("cvc5", .smt, []), ("vampire", .tptp, []),
   ("alt-ergo", .smt, []), ("zipperposition", .tptp, []), ("eprover", .tptp, []),
   ("veriT", .smt, ["verit"]), ("spass", .tptp, ["SPASS"])]

private def discover (wanted : String -> Bool) : IO (List ExternalSolver) := do
  let dirs := ((<- IO.getEnv "PATH").getD "").splitOn ":"
  let mut found := []
  for (name, kind, aliases) in adapters do
    if !wanted name then continue
    for dir in dirs do
      if dir.isEmpty then continue
      for bin in name :: aliases do
        let path := System.FilePath.mk dir / bin
        if (<- path.pathExists) && !(<- path.isDir) &&
            (<- IO.Process.output { cmd := "/bin/test", args := #["-x", path.toString] }).exitCode == 0 then
          found := { name, kind, path := path.toString : ExternalSolver } :: found
          break
      if found.head?.any (·.name == name) then break
  return found.reverse

def discoverHammerSolvers : IO (List ExternalSolver) := discover (fun _ => true)

private def defaultSolver (name : String) : Bool := ["z3", "cvc5"].contains name

/-- The two reference SMT solvers by default. Explicit selections never silently
    substitute a different tool, and `none` needs no discovery. -/
def selectHammerSolvers (selection : Option String) : IO (Except String (List ExternalSolver)) := do
  match selection with
  | none => return .ok (<- discover defaultSolver)
  | some "none" => return .ok []
  | some "all" => return .ok (<- discoverHammerSolvers)
  | some names =>
    let requested := names.toLower.splitOn ","
    let installed <- discover (fun name => requested.contains name.toLower)
    let mut selected : List ExternalSolver := []
    for name in names.splitOn "," do
      let some solver := installed.find? (·.name.toLower == name.toLower) |
        return .error s!"unknown or unavailable solver `{name}` (see `xylem hammer --list-solvers`)"
      if !selected.contains solver then selected := selected ++ [solver]
    return .ok selected

-- Read both pipes concurrently so a verbose proof cannot block a solver. Bound the
-- data held for each pipe and fail closed on truncated or non-UTF-8 output.
private def readOutput (h : IO.FS.Handle) (limit : Nat) : IO String := do
  let mut bytes := ByteArray.empty
  repeat
    let chunk <- h.read 32768
    if chunk.isEmpty then break
    if bytes.size + chunk.size > limit then throw <| IO.userError "solver output limit exceeded"
    bytes := bytes ++ chunk
  let some text := String.fromUTF8? bytes | throw <| IO.userError "non-UTF-8 solver output"
  return text

private def pipes : IO.Process.StdioConfig := { stdin := .null, stdout := .piped, stderr := .piped }

structure SolverProcess where
  child : IO.Process.Child pipes
  out : Task (Except IO.Error String)
  err : Task (Except IO.Error String)
  finished : Task (Except IO.Error (Nat × UInt32))

def spawnSolverProcess (solver : ExternalSolver) (args : Array String) : IO SolverProcess := do
  let child <- IO.Process.spawn { pipes with cmd := solver.path, args, setsid := true }
  let out <- IO.asTask (readOutput child.stdout (1024 * 1024)) .dedicated
  let err <- IO.asTask (readOutput child.stderr 65536) .dedicated
  let finished <- IO.asTask (prio := .dedicated) do
    let code <- child.wait
    return (<- IO.monoMsNow, code)
  return { child, out, err, finished }

/-- The session is private to this invocation. Kill the group, not just its leader:
    a helper can still be holding an output pipe after the solver itself has exited. -/
def SolverProcess.stop (p : SolverProcess) : IO Unit := do
  try p.child.kill catch _ => pure ()
  discard <| IO.wait p.finished
  discard <| IO.wait p.out
  discard <| IO.wait p.err

def SolverProcess.completedAt? (p : SolverProcess) : IO (Option Nat) := do
  if <- IO.hasFinished p.finished then
    return some (match p.finished.get with | .ok (t, _) => t | .error _ => 0)
  for stream in [p.out, p.err] do
    if (<- IO.hasFinished stream) && stream.get.toOption.isNone then return some 0
  return none

def SolverProcess.output (p : SolverProcess) : IO IO.Process.Output := do
  p.stop
  let out <- IO.ofExcept p.out.get
  let err <- IO.ofExcept p.err.get
  let (_, code) <- IO.ofExcept p.finished.get
  return { exitCode := code, stdout := out, stderr := err }

private def oneLine (s : String) : String :=
  let line := ((s.trimAscii.toString.splitOn "\n").headD "").take 180
  String.ofList (line.toString.toList.filter fun c => c.toNat >= 32 && c.toNat != 127)

private def version (solver : ExternalSolver) : IO String := do
  let args := match solver.name with
    | "z3" => #["-version"]
    | "spass" => #[] -- SPASS prints its version and usage without arguments.
    | _ => #["--version"]
  try
    let deadline := (<- IO.monoMsNow) + 1000
    let proc <- spawnSolverProcess solver args
    while (<- IO.monoMsNow) < deadline do
      if (<- proc.completedAt?).isSome then
        let output <- proc.output
        let line := oneLine (output.stdout ++ "\n" ++ output.stderr)
        return if line.isEmpty then "version unavailable" else line
      IO.sleep 2
    proc.stop
    return "version query timed out"
  catch _ => return "version unavailable"

def listHammerSolvers : IO UInt32 := do
  IO.println "Native (always): arith, simp, grind, blast; MePo premise selection; proof planning and structural induction"
  IO.println "Local solvers (* = used by default when installed):"
  let installed <- discoverHammerSolvers
  for (name, kind, _) in adapters do
    let group := if kind == .smt then "SMT" else "ATP"
    let mark := if defaultSolver name then "*" else " "
    let label := s!"  {mark} {group}  {name}: "
    match installed.find? (·.name == name) with
    | none => IO.println (label ++ "not installed")
    | some s => IO.println s!"{label}{<- version s}  ({s.path})"
  return 0

/-- Prepared once per goal, inside a private temporary directory. -/
structure SolverQueries where
  dir : System.FilePath
  smt : SmtQuery
  atpMap : List (String × PremiseRef)

-- Keep encoding pure so that the deadline can interrupt even a large export
-- without leaving a task that can write after temporary-directory cleanup.
def encodeSolverQueries (dir : System.FilePath) (target : HammerTarget)
    (solvers : List ExternalSolver) : SolverQueries × List (String × String) := Id.run do
  let mut files := []
  let smt := encodeGoalToSmtLib2 target.theory target.provedThms target.hyps target.goal
  if solvers.any (·.kind == .smt) then
    files := ("goal.smt2", smt.script) :: files
    if solvers.any (·.name == "veriT") then
      -- veriT does not accept ALL. Use its quantified arithmetic fragment.
      files := ("verit.smt2", smt.script.replace "(set-logic ALL)" "(set-logic AUFLIA)") :: files
  let mut atpMap := []
  for untyped in [false, true] do
    if solvers.any (fun s => s.kind == .tptp && (["spass", "eprover"].contains s.name) == untyped) then
      let q := encodeGoalToTptp target.theory target.provedThms target.hyps target.goal (fof := untyped)
      files := ((if untyped then "fof.p" else "goal.p"), q.script) :: files
      atpMap := q.premiseMap
  return ({ dir, smt, atpMap }, files)

/-- Single-worker configurations: Xylem, rather than each ATP, owns the parallelism. -/
def solverArgs (s : ExternalSolver) (q : SolverQueries) (model : Bool) (ms : Nat) : Array String :=
  let seconds := toString ((ms + 999) / 1000)
  let smt := (q.dir / (if model then "values.smt2" else "goal.smt2")).toString
  let tff := (q.dir / "goal.p").toString
  let fof := (q.dir / "fof.p").toString
  match s.name with
  | "z3" => #[s!"-T:{seconds}", smt]
  | "cvc5" => #[s!"--tlimit={ms}", smt]
  | "alt-ergo" => #["--timelimit", seconds, smt]
  | "veriT" => #["--disable-banner", "-s", s!"--max-time={ms}", (q.dir / "verit.smt2").toString]
  | "vampire" => #["--time_limit", seconds, "--proof", "tptp", tff]
  | "eprover" => #[s!"--cpu-limit={seconds}", "--auto", "--proof-object", "--tstp-format", fof]
  | "zipperposition" => #["--timeout", seconds, "--output", "tptp", tff]
  | "spass" => #[s!"-TimeLimit={seconds}", "-TPTP", "-DocProof", fof]
  | _ => #[if s.kind == .smt then smt else tff]

def solverTimedOut (output : IO.Process.Output) : Bool :=
  let text := (output.stdout ++ "\n" ++ output.stderr).toLower
  -- Match a diagnostic word, not a projected variable such as `v_timeout`.
  let words := (text.splitToList fun c => !(c.isAlphanum || c == '_'))
  words.contains "timeout" || ["timed out", "time limit", "szs status resourceout"].any (text.contains ·)

def parseSolverReply (s : ExternalSolver) (q : SolverQueries) (output : IO.Process.Output) : SolverOutcome :=
  let result := if s.kind == .smt then
      let lines := (output.stdout.splitOn "\n").filter (!·.trimAscii.startsWith ";")
      parseSmtOutput q.smt.premiseMap (String.intercalate "\n" lines)
    else parseTptpOutput q.atpMap output.stdout
  match result with
  | .unknown reason =>
    if solverTimedOut output then .unknown "timed out"
    else if output.exitCode != 0 && !output.stderr.isEmpty then .unknown (oneLine output.stderr)
    else .unknown (oneLine reason)
  -- `(get-unsat-core)` after sat produces an expected error (including exit 1 in Z3).
  | _ => result

end Xylem.Shell
