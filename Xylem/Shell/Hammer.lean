import Xylem.Pure.HammerPlan
import Xylem.Shell.HammerSolvers

namespace Xylem.Shell

open Xylem.Core Xylem.Pure

/-! Proof discovery only. A winner is a replayable proof, never a solver status. -/

inductive HammerResult where
  | proved (solver : String) (proof : HammerProof) (thm : Thm)
  | counterexample (solver : String) (bindings : List (String × String))
  | candidate (solver : String) (bindings : List (String × String))
  | unreconstructed (solver : String) (usedDefs : List String) (usedThms : List String) (reason : String)
  | timedOut (reason : String)
  | nativeTimeout
  | failed (reason : String)
  deriving Repr

/-- Pure kernel calls do not poll IO cancellation. Keep the clock and child cleanup
    on the caller; do not start another search after an over-budget native call. -/
private def hammerUntil {α : Type} (deadline : Nat) (work : Unit -> α) : IO (Option α) := do
  if (<- IO.monoMsNow) >= deadline then return none
  let task <- BaseIO.asTask (prio := .dedicated) do
    let start <- IO.monoMsNow
    return if start < deadline then some (work ()) else none
  while !(<- IO.hasFinished task) do
    if (<- IO.monoMsNow) >= deadline then
      IO.cancel task
      return none
    IO.sleep 1
  return if (<- IO.monoMsNow) <= deadline then task.get else none

private structure Job where
  solver : ExternalSolver
  model : Bool := false
  deriving BEq

private def Job.label (j : Job) : String :=
  j.solver.name ++ (if j.model then " model query" else "")

private structure ActiveJob extends Job where
  proc : SolverProcess
  deadline : Nat

/-- Poll all workers without blocking on the first one. The exit timestamp also
    orders replies that accumulated during a reconstruction attempt. -/
private def nextResult (jobs : List ActiveJob) (now : Nat) : IO (Option (ActiveJob × Bool)) := do
  let mut first : Option (ActiveJob × Bool) := none
  let mut earliest := now + 1
  for job in jobs do
    let exit? <- job.proc.completedAt?
    if exit?.isNone && now < job.deadline then continue
    let finish := exit?.getD now
    if first.isNone || finish < earliest then
      first := some (job, exit?.isNone || finish > job.deadline)
      earliest := finish
  return first

private structure SearchLog where
  unproved : Option HammerResult := none
  candidate : Option HammerResult := none
  timeouts : List String := []
  issues : List String := []

private def SearchLog.finish (log : SearchLog) : HammerResult := Id.run do
  if let some r := log.unproved then return r
  if let some r := log.candidate then return r
  if !log.timeouts.isEmpty then return .timedOut (String.intercalate ", " log.timeouts.reverse)
  return .failed ("inconclusive (" ++ String.intercalate "; " log.issues.reverse ++ ")")

private def tryRefutation (target : HammerTarget) (q : SmtQuery) (solver : String)
    (defs thms : List String) (retryWider : Bool) : HammerResult := Id.run do
  match reconstructFromPremiseNames target defs thms with
  | .ok (tac, th) => return .proved solver (.tactic tac) th
  | .error reason =>
    if let some (proof, th) := HammerPlan.reconstructByConstructors target defs thms then
      return .proved solver proof th
    if retryWider && (defs != q.selectedDefs || thms != q.selectedThms) then
      if let .ok (tac, th) := reconstructFromPremiseNames target q.selectedDefs q.selectedThms then
        return .proved solver (.tactic tac) th
    return .unreconstructed solver defs thms reason

/-- Race a bounded number of external solvers. Job slices, model lookups, and all
    retries come from the same monotonic deadline. No worker outlives this scope. -/
private def race (target : HammerTarget) (solvers : List ExternalSolver) (q : SolverQueries)
    (deadline maxJobs : Nat) : IO HammerResult := do
  let active <- IO.mkRef ([] : List ActiveJob)
  let mut pending := solvers.map fun solver => { solver : Job }
  let mut log : SearchLog := {}
  let mut modelReady := false
  try
    repeat
      let now <- IO.monoMsNow
      let running <- active.get
      if running.isEmpty && pending.isEmpty then break
      if now >= deadline then
        log := { log with timeouts := running.map (·.label) ++ pending.map (·.label) ++ log.timeouts }
        break
      let some (job, expired) <- nextResult running now | do
        if running.length >= maxJobs || pending.isEmpty then
          IO.sleep 2
        else if let j :: rest := pending then
          pending := rest
          -- Share the remaining window among waves so a slow first wave cannot
          -- consume every queued solver's opportunity to run.
          let waves := (running.length + rest.length + maxJobs) / maxJobs
          let ms := max 1 ((deadline - now) / waves)
          try
            let proc <- spawnSolverProcess j.solver (solverArgs j.solver q j.model ms)
            active.set ({ toJob := j, proc, deadline := now + ms } :: running)
          catch e => log := { log with issues := s!"{j.label}: {e}" :: log.issues }
        continue
      active.set (running.filter (·.toJob != job.toJob))
      if expired then
        job.proc.stop
        log := { log with timeouts := job.label :: log.timeouts }
        continue
      let output <- try job.proc.output catch e =>
        log := { log with issues := s!"{job.label}: {e}" :: log.issues }
        continue
      let solver := job.solver.name
      if job.model then
        let binds := parseSmtModelBindings q.smt.skolemVars output.stdout
        if solverTimedOut output then
          log := { log with timeouts := job.label :: log.timeouts }
        else if output.exitCode != 0 || binds.length != q.smt.skolemVars.length ||
            !q.smt.skolemVars.all (fun (_, orig) => binds.any (·.1 == orig)) then
          log := { log with issues := s!"{job.label}: no complete scalar assignment" :: log.issues }
        else
          let some check <- hammerUntil deadline (fun _ => validateHammerWitness target binds) | return .nativeTimeout
          if let .ok () := check then return .counterexample solver binds
          if log.candidate.isNone then log := { log with candidate := some (.candidate solver binds) }
        continue
      let some reply <- hammerUntil deadline (fun _ => parseSolverReply job.solver q output) | return .nativeTimeout
      match reply with
      | .unsat defs thms =>
        let some result <- hammerUntil deadline (fun _ => tryRefutation target q.smt solver defs thms log.unproved.isNone)
          | return .nativeTimeout
        if let .proved .. := result then return result
        if log.unproved.isNone then log := { log with unproved := some result }
      | .sat _ =>
        if q.smt.skolemVars.isEmpty then
          let some check <- hammerUntil deadline (fun _ => validateHammerWitness target []) | return .nativeTimeout
          if let .ok () := check then return .counterexample solver []
        else if job.solver.kind == .smt && !["alt-ergo", "veriT"].contains solver then
          if !modelReady then
            let some model <- hammerUntil deadline (fun _ =>
              encodeGoalToSmtLib2 target.theory target.provedThms target.hyps target.goal true) | return .nativeTimeout
            IO.FS.writeFile (q.dir / "values.smt2") model.script
            modelReady := true
          pending := { job.toJob with model := true } :: pending
          continue
        log := { log with issues := s!"{solver}: sat without a checked witness" :: log.issues }
      | .unknown "timed out" => log := { log with timeouts := job.label :: log.timeouts }
      | .unknown reason => log := { log with issues := s!"{solver}: {reason}" :: log.issues }
    return log.finish
  finally
    for job in <- active.get do job.proc.stop

/-- The external leg is also usable in isolation to test adapters and reconstruction
    on goals that would normally be closed before starting a single solver. -/
def hammerExternal (target : HammerTarget) (solvers : List ExternalSolver)
    (deadline : Nat) (jobs : Nat := 3) : IO HammerResult := do
  if solvers.isEmpty then return .failed "inconclusive (native search failed; no external solvers selected or available)"
  IO.FS.withTempDir fun dir => do
    let some (q, files) <- hammerUntil deadline (fun _ => encodeSolverQueries dir target solvers) | return .nativeTimeout
    for (name, text) in files do IO.FS.writeFile (dir / name) text
    race target solvers q deadline (min 8 (max 1 jobs))

def hammerTarget (target : HammerTarget) (solvers : List ExternalSolver)
    (timeoutSec : Nat := 3) (jobs : Nat := 3) : IO HammerResult := do
  let deadline := (<- IO.monoMsNow) + timeoutSec * 1000
  let some proof? <- hammerUntil deadline (fun _ => planHammerProof target) | return .nativeTimeout
  if let some (proof, th) := proof? then return .proved "kernel" proof th
  hammerExternal target solvers deadline jobs

end Xylem.Shell
