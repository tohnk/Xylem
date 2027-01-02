import Xylem.Core.Compile
import Xylem.Shell.Hammer

namespace Xylem.Tests.ProofBenchmark

open Xylem.Core Xylem.Pure Xylem.Shell

structure Law where
  name : String
  statement : String
  proof : String

/-- Actual upstream library files. Check them as dependencies, not as
    additional benchmark goals. -/
structure Dependencies where
  sources : List (String × String) := []
  proofs : List (String × String × String) := []

def dependencies (modules : List String) : IO Dependencies := do
  let mut sources := []
  let mut proofs := []
  for mod in modules do
    let xy := s!"std/Std/{mod}.xy"
    let hol := s!"std/Std/{mod}.hol"
    sources := sources ++ [(xy, <- IO.FS.readFile xy)]
    if <- System.FilePath.pathExists hol then proofs := proofs ++ [(xy, hol, <- IO.FS.readFile hol)]
  return { sources, proofs }

structure Corpus where
  deps : Dependencies := {}
  strictClient? : Option String := none
  name : String
  xy : String
  hol : String
  source : String
  script : String
  contracts : String
  challenge : String
  laws : List Law
  targets : List HammerTarget

def Corpus.requireLaw (c : Corpus) (name : String) : IO Law := do
  let some law := c.laws.find? (·.name == name)
    | throw <| IO.userError s!"{c.name}: missing protected theorem {name}"
  return law

/-- Build the negative proof file from parsed declarations. In particular,
    don't rely on matching physical whitespace after the last declaration. -/
def Corpus.withoutLaws (c : Corpus) (names : List String) : IO String := do
  for n in names do discard <| c.requireLaw n
  return c.contracts ++ String.join (c.laws.filterMap fun h =>
    if names.contains h.name then none else some (h.statement ++ h.proof))

/-- By default check the whole library. For a partially verified module,
    require an explicit strict client exercising the protected functions.
    Always check *every* theorem against the complete source. -/
def strict (xy hol source script : String) (deps : Dependencies := {})
    (client? : Option String := none) : IO VerifiedModuleReport := do
  let extra := client?.toList.map ("Client.xy", ·)
  let reports <- IO.ofExcept (verifyProjectModules (deps.sources ++ [(xy, source)] ++ extra)
    (deps.proofs ++ [(xy, hol, script)]) true [if client?.isSome then "Client.xy" else xy])
  let some r := reports.getLast? | throw <| IO.userError s!"{xy}: missing strict report"
  unless r.obligationsProved == r.obligationsTotal do
    throw <| IO.userError s!"{xy}: undischarged strict obligations"
  return r

/-- Take statement and proof boundaries from the parser. The proof starts on
    its own line; it may be a tactic or an entire nested `proof ... qed` block.
    Replace *all* proofs before discovery, including earlier possible answers. -/
def loadSourceCorpus (mod xy hol : String) (deps : Dependencies := {}) (strictClient? : Option String := none) : IO Corpus := do
  let source <- IO.FS.readFile xy
  let script <- IO.FS.readFile hol
  let sources := deps.sources ++ [(xy, source)]
  let reports <- IO.ofExcept (verifyProjectModules sources (deps.proofs ++ [(xy, hol, script)]) false [xy])
  let some original := reports.find? (·.moduleName == mod)
    | throw <| IO.userError s!"{xy}: missing module report"
  let r <- strict xy hol source script deps strictClient?
  unless r.moduleName == (if strictClient?.isSome then "Client" else original.moduleName) do throw <| IO.userError s!"{xy}: wrong strict module"
  -- Only for locating statement boundaries. The real targets below come
  -- from the project verifier with all dependency interfaces in scope.
  let modules <- IO.ofExcept ((typeCheckModules sources).mapError (·.message))
  let some tm := modules.getLast? | throw <| IO.userError s!"{xy}: missing typed module"
  let upstream <- modules.dropLast.foldlM (fun ifaces dep => do
    let (_, iface) <- IO.ofExcept ((verifyProjectModule deps.proofs false [xy] [] ifaces dep).mapError (·.message))
    pure (ifaces ++ [iface])) []
  let exported <- IO.ofExcept (exportModuleToHolWithOpts tm [] {
    emitTrapVcs := false, emitDecreasesVcs := false, upstreamVerifiedFns := upstream.flatMap (·.exportedFns) })
  let imports := upstream.flatMap (·.exposedDefs) ++ upstream.flatMap (·.opaqueSigStubs)
  let parseThy := { exported.theory with defs := exported.theory.defs ++ imports }
  let parsed <- IO.ofExcept ((parseIsarFile hol parseThy script).mapError (·.message))
  let lines := (script.splitOn "\n").toArray
  let slice (start stop : Nat) := String.intercalate "\n" (lines.extract start stop).toList ++ "\n"
  let mut spans := #[]
  for decl in parsed.decls do
    match decl with
    | .requiresDecl .. | .dischargeAllDecl (.simp []) _ =>
      unless spans.isEmpty do throw <| IO.userError s!"{hol}: expected contracts before theorems"
    | .theoremDecl name _ pr start =>
      let line := match pr with | .byTactic _ n | .block _ n => n
      let first := (lines[line-1]?.getD "").trimAscii
      unless start < line && (first.startsWith "by " || first == "proof") do
        throw <| IO.userError s!"{name}: expected a separate proof line"
      spans := spans.push (name, start - 1, line - 1)
    | _ => throw <| IO.userError s!"{hol}: unexpected benchmark declaration"
  let some (_, start, _) := spans[0]? | throw <| IO.userError s!"{hol}: missing theorems"
  let contracts := slice 0 start
  let laws := spans.toList.zipIdx.map fun ((name, a, b), i) =>
    let stop := ((spans[i+1]?).map (·.2.1)).getD lines.size
    { name, statement := slice a b, proof := slice b stop : Law }
  let challenge := contracts ++ String.join (laws.map (·.statement ++ "  by hammer\n"))
  let targets <- IO.ofExcept (collectProjectHammerTargets sources (deps.proofs ++ [(xy, hol, challenge)]))
  unless targets.map (·.name) == laws.map (·.name) && targets.length == original.theoremsProved.length do
    throw <| IO.userError s!"{hol}: not every proof became a goal"
  for t in targets do
    let some th := original.theoremsProved.lookup t.name | throw <| IO.userError s!"unexpected goal {t.name}"
    -- An erased file may still use the published theorems of its dependencies,
    -- but no local answer, even one from earlier in the file.
    let imported := upstream.flatMap (·.theorems)
    let sameImports := t.provedThms.length == imported.length &&
      (t.provedThms.zip imported).all (fun ((n, a), (m, b)) => n == m && a.hyps.isEmpty && alphaEq 1024 a.concl b.concl)
    unless sameImports && t.hyps.isEmpty && alphaEq 1024 t.goal th.concl do
      throw <| IO.userError s!"{t.name}: goal or context changed"
  return { deps, strictClient?, name := original.moduleName, xy, hol, source, script, contracts, challenge, laws, targets }

def loadCorpus (mod : String) (deps : Dependencies := {}) (strictClient? : Option String := none) : IO Corpus :=
  loadSourceCorpus s!"Std.{mod}" s!"std/Std/{mod}.xy" s!"std/Std/{mod}.hol" deps strictClient?

private def benchmark (corpus : Corpus) (solver? : Option ExternalSolver) : IO Unit := do
  let label := (solver?.map (·.name)).getD "native"
  -- Replay the entire file even for partial external runs. The stored tactics
  -- stay in place only for *unsolved* goals and are never input to discovery.
  let mut proposed := corpus.contracts
  let mut solved := 0
  let mut elapsed := 0
  let mut replay := 0
  let mut uncertified := 0
  let mut timeouts := 0
  for (t, law) in corpus.targets.zip corpus.laws do
    proposed := proposed ++ law.statement
    let start <- IO.monoNanosNow
    let result <- match solver? with
      | none => hammerTarget t [] 3
      | some solver => hammerExternal t [solver] ((<- IO.monoMsNow) + 3000)
    let took := ((<- IO.monoNanosNow) - start) / 1000
    elapsed := elapsed + took
    unless result matches .proved .. do proposed := proposed ++ law.proof
    match result with
    | .proved _ proof _ =>
      let before <- IO.monoNanosNow
      discard <| IO.ofExcept (replayHammerProof t proof.render)
      let cost := ((<- IO.monoNanosNow) - before) / 1000
      replay := replay + cost
      proposed := proposed ++ proof.render ++ "\n"
      solved := solved + 1
      IO.println s!"  {label} {t.name}: {took} us search, {cost} us replay, {proof.render}"
    | .unreconstructed .. =>
      uncertified := uncertified + 1
      IO.println s!"  {label} {t.name}: not reconstructed"
    | .timedOut .. =>
      timeouts := timeouts + 1
      IO.println s!"  {label} {t.name}: timed out"
    | .nativeTimeout => throw <| IO.userError s!"{label} {t.name}: native deadline exceeded"
    | .counterexample .. => throw <| IO.userError s!"{label} {t.name}: checked witness contradicts a proven theorem"
    | .candidate .. => IO.println s!"  {label} {t.name}: unvalidated candidate"
    | .failed reason => IO.println s!"  {label} {t.name}: {reason}"
  let total := corpus.targets.length
  discard <| strict corpus.xy corpus.hol corpus.source proposed corpus.deps corpus.strictClient?
  IO.println s!"{corpus.name} [{label}]: {solved}/{total} automatic, {total - solved} unsolved ({uncertified} not reconstructed, {timeouts} timed out); {elapsed} us search, {replay} us proof replay"
  if solver?.isNone && solved != total then
    throw <| IO.userError s!"{corpus.name}: native discovery regressed"

def runBenchmark (corpus : Corpus) : IO Unit := do
  benchmark corpus none
  -- Optional individual external legs bypass only native discovery. Do not require
  -- an external tool (or depend on timing or portfolio results) for this CI test.
  if let some names <- IO.getEnv "XYLEM_BENCH_SOLVERS" then
    for solver in <- IO.ofExcept (<- selectHammerSolvers (some names)) do
      benchmark corpus (some solver)

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [proof benchmark]: {msg}"

private def witness (c : Corpus) (source expr : String) (expected : Bool) : IO Unit := do
  let main := s!"core module Main exposing (main)\nimport {c.name}\n\nmain : Bool\nmain = " ++ expr ++ "\n"
  let prog <- IO.ofExcept ((compileModulesToCore (c.deps.sources ++ [(c.xy, source), ("Main.xy", main)])).mapError (·.message))
  check (evalMain prog == .ok (.bool expected)) s!"expected {expected} for {expr}"

def testMutants (c : Corpus) (mutations : List (String × String × String × String))
    (rangeLaws : List String := []) : IO Unit := do
  -- Some callers justify trapping operations with checked range summaries.
  -- Re-prove only those on each mutant; never reuse the original proofs as facts.
  let safety <- rangeLaws.foldlM (fun script name => do
    let law <- c.requireLaw name
    return script ++ law.statement ++ law.proof) c.contracts
  for (name, old, replacement, expr) in mutations do
    let [before, after] := c.source.splitOn old | throw <| IO.userError s!"{name}: stale or ambiguous edit"
    let changed := before ++ replacement ++ after
    -- A syntax error, failed termination check or new trap is not a hit.
    discard <| strict c.xy c.hol changed safety c.deps c.strictClient?
    match checkProject (c.deps.sources ++ [(c.xy, changed)]) (c.deps.proofs ++ [(c.xy, c.hol, c.script)]) false [c.xy] with
    | .error msg => check (msg.contains s!"theorem `{name}`:") s!"wrong failure for {name}: {msg}"
    | .ok _ => throw <| IO.userError s!"accepted broken {name}"
    witness c c.source expr true
    witness c changed expr false
  IO.println s!"{c.name}: {mutations.length} strict-safe mutants rejected with interpreter counterexamples"

/-- Verify and rediscover single-line proofs in a strict client, with only
    the published interface available to Hammer. -/
def testImported (c : Corpus) (client script : String) (expected opaqueFns hidden : List String) : IO Unit := do
  let sources := c.deps.sources ++ [(c.xy, c.source), ("Client.xy", client)]
  let files := fun text => c.deps.proofs ++ [(c.xy, c.hol, c.script), ("Client.xy", "Client.hol", text)]
  discard <| IO.ofExcept (verifyProjectModules sources (files script) true ["Client.xy"])
  let challenge := String.intercalate "\n" <| (script.splitOn "\n").map fun line =>
    if line.startsWith "  by grind" then "  by hammer" else line
  let targets <- IO.ofExcept (collectProjectHammerTargets sources (files challenge) true ["Client.xy"])
  check (targets.map (·.name) == expected) "lost client theorem"
  let suggestions <- targets.mapM fun t => do
    check (opaqueFns.all (fun n => (t.theory.findDef n).isNone) &&
      !(t.provedThms.any (fun (name, _) => hidden.any (fun n => name.contains n)))) "client sees loop internals"
    let .proved solver proof _ <- hammerTarget t [] 3 | throw <| IO.userError s!"could not rediscover {t.name}"
    return { target := t, solver, proof : HammerSuggestion }
  let (rebuilt, _) <- IO.ofExcept (renderHammerProof challenge suggestions)
  discard <| IO.ofExcept (verifyProjectModules sources (files rebuilt) true ["Client.xy"])
  IO.println s!"{c.name}: {targets.length} client proofs replayed through opaque imports"

/-- Erase every proof first. Work forward through the statements, passing on
    only the checked solutions of earlier problems, not the stored proofs. -/
def rediscover (c : Corpus) (audit : HammerTarget -> String -> IO Unit := fun _ _ => pure ()) : IO Unit := do
  let mut proved := []
  let mut suggestions := []
  let mut inductions := 0
  for t in c.targets do
    let t := { t with provedThms := proved ++ t.provedThms }
    let start <- IO.monoMsNow
    let .proved solver proof _ <- hammerTarget t [] 3
      | throw <| IO.userError s!"native discovery failed: {t.name}"
    let elapsed := (<- IO.monoMsNow) - start
    let s := { target := t, solver, proof : HammerSuggestion }
    let some (name, th) := s.checkedLemma? | throw <| IO.userError s!"replay failed: {t.name}"
    check (th.hyps.isEmpty && alphaEq 1024 th.concl t.goal) s!"changed {t.name}"
    audit t proof.render
    proved := proved ++ [(name, th)]
    if proof.render.contains "induct_int" then inductions := inductions + 1
    suggestions := s :: suggestions
    IO.println s!"  {t.name}: {elapsed} ms, {proof.render}"
  let (script, _) <- IO.ofExcept (renderHammerProof c.challenge suggestions.reverse)
  let rep <- strict c.xy c.hol c.source script c.deps c.strictClient?
  let safety := if c.strictClient?.isSome then "strict client passed" else s!"{rep.obligationsProved} strict obligations"
  IO.println s!"{c.name}: {proved.length}/{c.laws.length} in order ({inductions} strong inductions), {safety}"

/-- Exercise the real CLI with strict safety obligations in the premise pool. -/
def testStrictBatch (c : Corpus) : IO Unit := do
  let xy := (System.FilePath.mk c.xy).fileName.getD c.xy
  let hol := (System.FilePath.mk c.hol).fileName.getD c.hol
  let exe := (<- IO.currentDir) / ".lake/build/bin/xylem"
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "xylem.toml")
      s!"[package]\nname = \"benchmark\"\nentry = \"{xy}\"\n[verify]\nno_traps_in_core = true\n"
    IO.FS.writeFile (dir / xy) c.source
    IO.FS.writeFile (dir / hol) c.challenge
    let r <- IO.Process.output { cmd := exe.toString, cwd := some dir, args := #["hammer", xy, "--solvers", "none"] }
    check (r.exitCode == 0 && r.stdout.contains s!"{c.laws.length} goal(s) replayed offline" &&
      c.laws.all (fun law => r.stdout.contains s!"({law.name}): Try this:") &&
      (<- IO.FS.readFile (dir / hol)) == c.challenge) s!"strict batch: {r.stderr}{r.stdout}"
    IO.println s!"{c.name}: strict CLI rediscovered and replayed {c.laws.length} goals without editing the file"

end Xylem.Tests.ProofBenchmark
