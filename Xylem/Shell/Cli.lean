import Xylem.Core.Compile
import Xylem.Core.Manifest
import Xylem.Pure.Coverage
import Xylem.Pure.Diag
import Xylem.Pure.Fmt
import Xylem.Pure.LlvmEmit
import Xylem.Shell.CheckSession
import Xylem.Shell.Toolchain
import Xylem.Shell.Hammer

namespace Xylem.Shell

open Xylem.Core
open Xylem.Pure

def runCheckToolchain : IO UInt32 := do
  match <- discoverToolchain with
  | .error err =>
    IO.eprintln s!"error: {err}"
    return 1
  | .ok tc =>
    let optVer <- runExternalTool tc.optPath #["--version"]
    let clangVer <- runExternalTool tc.clangPath #["--version"]
    let optFirst := (optVer.stdout.splitOn "\n").headD ""
    let clangFirst := (clangVer.stdout.splitOn "\n").headD ""
    IO.println s!"opt:   {tc.optPath} ({optFirst.trimAscii.toString})"
    IO.println s!"clang: {tc.clangPath} ({clangFirst.trimAscii.toString})"
    return 0

private def isUsableFile (p : System.FilePath) : IO Bool := do
  if !(<- p.pathExists) then return false
  return !(<- p.isDir)

private def isUsableDir (p : System.FilePath) : IO Bool := do
  if !(<- p.pathExists) then return false
  p.isDir

/-- Locate `runtime/xylem_rt.c` robustly across working directories. -/
def resolveRuntimeCPath : IO (Except String System.FilePath) := do
  if let some envP <- IO.getEnv "XYLEM_RUNTIME_C" then
    let trimmed := envP.trimAscii.toString
    if !trimmed.isEmpty then
      let p : System.FilePath := trimmed
      if (<- isUsableFile p) then
        return .ok p
      else
        return .error s!"XYLEM_RUNTIME_C does not point to a readable file: {trimmed}"
  let cwdCandidate : System.FilePath := "runtime/xylem_rt.c"
  if (<- isUsableFile cwdCandidate) then
    return .ok cwdCandidate
  let exePath <- IO.appPath
  let mut dir? := exePath.parent
  for _ in List.range 6 do
    if let some dir := dir? then
      let cand := dir / "runtime" / "xylem_rt.c"
      if (<- isUsableFile cand) then
        return .ok cand
      dir? := dir.parent
  return .error "C runtime source `runtime/xylem_rt.c` not found (checked XYLEM_RUNTIME_C, ./runtime/xylem_rt.c, and executable ancestors)"

/-- Locate the built-in Xylem `std/` directory (`XYLEM_STD_DIR`, `./std`, or walking up from `IO.appPath`). -/
def resolveStdDir : IO (Option System.FilePath) := do
  if let some envP <- IO.getEnv "XYLEM_STD_DIR" then
    let trimmed := envP.trimAscii.toString
    if !trimmed.isEmpty then
      let p : System.FilePath := trimmed
      if (<- isUsableDir p) then
        return some p
  let cwdCand : System.FilePath := "std"
  if (<- isUsableDir cwdCand) then
    return some cwdCand
  let exePath <- IO.appPath
  let mut dir? := exePath.parent
  for _ in List.range 6 do
    if let some dir := dir? then
      let cand := dir / "std"
      if (<- isUsableDir cand) then
        return some cand
      dir? := dir.parent
  return none

/-- Search upward from `startDir` (up to 6 levels) for a `xylem.toml` manifest. -/
def findProjectManifest (startDir : System.FilePath) : IO (Option (System.FilePath × System.FilePath)) := do
  let mut cur? : Option System.FilePath := some startDir
  for _ in List.range 6 do
    if let some dir := cur? then
      let cand := dir / "xylem.toml"
      if (<- isUsableFile cand) then
        return some (dir, cand)
      cur? := dir.parent
  return none

def loadManifestAt (manifestPath : System.FilePath) : IO (Except String ProjectManifest) := do
  let src <- IO.FS.readFile manifestPath
  match parseManifest src with
  | .ok m => return .ok m
  | .error e => return .error s!"{manifestPath}:{e.line}: error: {e.message}"

structure ResolvedProjectConfig where
  entryPath? : Option System.FilePath := none
  searchDirs : List System.FilePath := []
  cShims : List System.FilePath := []
  cFlags : List String := []
  linkFlags : List String := []
  noTrapsInCore : Bool := false
  deriving Repr

private def canonicalizePath (p : System.FilePath) : IO System.FilePath := do
  try IO.FS.realPath p
  catch _ => pure p

private def resolveParentDir (cwd : System.FilePath) (fp : String) : IO System.FilePath := do
  let p : System.FilePath := fp
  let full := if p.isAbsolute then p else cwd / p
  let canon <- canonicalizePath full
  return canon.parent.getD cwd

private def uniqueTmpTag : IO String := do
  let pid <- IO.Process.getPID
  let ns <- IO.monoNanosNow
  return s!"{pid}_{ns}"

private def removeFileQuiet (p : System.FilePath) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def appendUniquePath (xs : List System.FilePath) (p : System.FilePath) : List System.FilePath :=
  if xs.contains p then xs else xs ++ [p]

/-- Recursively load a project's `xylem.toml` and all transitive local path `[dependencies]`,
    collecting module search directories, base + host-OS C/Obj-C shims, compiler flags, and link flags.
    Detects circular dependencies and visits diamond dependencies only once. -/
def loadProjectGraph (projRoot : System.FilePath) : IO (Except String ResolvedProjectConfig) := do
  let rootCanon <- canonicalizePath projRoot
  let rec visit (fuel : Nat) (pkgRoot : System.FilePath) (isRoot : Bool)
      (activeStack : List System.FilePath) (visited : List System.FilePath)
      (acc : ResolvedProjectConfig) :
      IO (Except String (ResolvedProjectConfig × List System.FilePath)) := do
    match fuel with
    | 0 => return .error s!"dependency graph depth limit exceeded at `{pkgRoot}`"
    | fuel' + 1 =>
      let canon <- canonicalizePath pkgRoot
      if activeStack.contains canon then
        return .error s!"circular dependency detected in `xylem.toml` involving `{canon}`"
      if visited.contains canon then
        return .ok (acc, visited)
      let manifestPath := canon / "xylem.toml"
      if !(<- isUsableFile manifestPath) then
        return .error s!"dependency manifest not found: {manifestPath}"
      let mf <-
        match <- loadManifestAt manifestPath with
        | .ok m => pure m
        | .error err => return .error err
      let mut curAcc := acc
      if isRoot then
        curAcc := { curAcc with
          entryPath? := some (canon / mf.entry)
          noTrapsInCore := mf.noTrapsInCore
        }
      let srcDir := canon / "src"
      if (<- isUsableDir srcDir) then
        curAcc := { curAcc with searchDirs := appendUniquePath curAcc.searchDirs srcDir }
      curAcc := { curAcc with searchDirs := appendUniquePath curAcc.searchDirs canon }
      let osShims := if hostIsMacOS then mf.macosCShims else mf.linuxCShims
      let osCFlags := if hostIsMacOS then mf.macosCFlags else mf.linuxCFlags
      let osLinkFlags := if hostIsMacOS then mf.macosLinkFlags else mf.linuxLinkFlags
      for s in mf.cShims ++ osShims do
        let shimPath <- canonicalizePath (canon / (s : System.FilePath))
        curAcc := { curAcc with cShims := appendUniquePath curAcc.cShims shimPath }
      curAcc := { curAcc with
        cFlags := curAcc.cFlags ++ mf.cFlags ++ osCFlags
        linkFlags := curAcc.linkFlags ++ mf.linkFlags ++ osLinkFlags
      }
      let mut curVisited := visited
      let nextStack := canon :: activeStack
      for (depName, depRel) in mf.dependencies do
        let depDir := canon / (depRel : System.FilePath)
        if !(<- isUsableDir depDir) then
          return .error s!"dependency `{depName}` directory not found: {depDir} (referenced by {manifestPath})"
        match <- visit fuel' depDir false nextStack curVisited curAcc with
        | .error err => return .error err
        | .ok (nextAcc, nextVisited) =>
          curAcc := nextAcc
          curVisited := nextVisited
      return .ok (curAcc, canon :: curVisited)
  match <- visit 64 rootCanon true [] [] {} with
  | .error err => return .error err
  | .ok (cfg, _) => return .ok cfg

/-- Resolve all transitive `import Foo.Bar` dependencies for an initial set of `(filePath, sourceText)`
    files, searching `<projectRoot>/src/`, dependency search directories, each loaded file's parent
    directory, and `<stdDir>/`. -/
def resolveImportedSources (initialSources : List (String × String))
    (projectRoot? : Option System.FilePath := none)
    (extraSearchDirs : List System.FilePath := []) (prepare : String -> String := id) :
    IO (Except String (List (String × String))) := do
  let stdDir? <- resolveStdDir
  let mut loaded : List (String × String) := initialSources
  let mut loadedModNames : List String := []
  let mut pendingImports : List String := []
  let mut searchDirs : List System.FilePath := []
  if let some root := projectRoot? then
    let srcDir := root / "src"
    if (<- isUsableDir srcDir) then
      searchDirs := appendUniquePath searchDirs srcDir
    searchDirs := appendUniquePath searchDirs root
  for d in extraSearchDirs do
    if (<- isUsableDir d) then
      searchDirs := appendUniquePath searchDirs d
  for (fp, src) in initialSources do
    let p : System.FilePath := fp
    if let some par := p.parent then
      searchDirs := appendUniquePath searchDirs par
    match parseModule src with
    | .ok m =>
      loadedModNames := m.name :: loadedModNames
      for imp in m.imports do
        if !pendingImports.contains imp.moduleName then
          pendingImports := pendingImports ++ [imp.moduleName]
    | .error _ =>
      -- Leave parse errors to be reported cleanly by `typeCheckModules` with full spans.
      pure ()
  if let some stdD := stdDir? then
    searchDirs := appendUniquePath searchDirs stdD

  let mut fuel : Nat := 256
  while !pendingImports.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let modName := pendingImports.headD ""
    pendingImports := pendingImports.tailD []
    if !loadedModNames.contains modName then
      let rel := moduleNameToRelPath modName
      let mut foundPath? : Option System.FilePath := none
      for d in searchDirs do
        let cand := d / rel
        if (<- isUsableFile cand) then
          foundPath? := some cand
          break
      if let some foundPath := foundPath? then
        let src := prepare (<- IO.FS.readFile foundPath)
        let fpStr := foundPath.toString
        loaded := loaded ++ [(fpStr, src)]
        loadedModNames := modName :: loadedModNames
        match parseModule src with
        | .ok m =>
          for imp in m.imports do
            if !loadedModNames.contains imp.moduleName && !pendingImports.contains imp.moduleName then
              pendingImports := pendingImports ++ [imp.moduleName]
        | .error _ => pure ()
      -- If not found, leave missing import error to `ModuleGraph` for uniform diagnostics.
  return .ok loaded

private def discoverSiblingProofs (sources : List (String × String)) :
    IO (List (String × String × String)) := do
  let mut proofs : List (String × String × String) := []
  for (xyPath, _) in sources do
    if xyPath.endsWith ".xy" then
      let holPath := (xyPath.dropEnd 3).toString ++ ".hol"
      if <- System.FilePath.pathExists holPath then
        let holSrc <- IO.FS.readFile holPath
        proofs := proofs ++ [(xyPath, holPath, holSrc)]
  return proofs

private def loadSourceFiles (filePaths : List String)
    (projectRoot? : Option System.FilePath := none) :
    IO (Except String (List (String × String) × ResolvedProjectConfig)) := do
  let cwd <- IO.currentDir
  let mut actualPaths := filePaths
  let mut projCfg : ResolvedProjectConfig := {}
  let mut root? := projectRoot?
  if actualPaths.isEmpty then
    match <- findProjectManifest cwd with
    | none =>
      return .error "no input `.xy` files specified (and no `xylem.toml` found)"
    | some (projRoot, _) =>
      root? := some projRoot
      match <- loadProjectGraph projRoot with
      | .error err => return .error err
      | .ok cfg =>
        projCfg := cfg
        let entryP := cfg.entryPath?.getD (projRoot / "src/Main.xy")
        actualPaths := [entryP.toString]
  else if root?.isNone then
    if let some firstFp := actualPaths.head? then
      let startD <- resolveParentDir cwd firstFp
      if let some (projRoot, _) <- findProjectManifest startD then
        root? := some projRoot
        match <- loadProjectGraph projRoot with
        | .error err => return .error err
        | .ok cfg => projCfg := cfg
  else if let some projRoot := root? then
    if (<- isUsableFile (projRoot / "xylem.toml")) then
      match <- loadProjectGraph projRoot with
      | .error err => return .error err
      | .ok cfg => projCfg := cfg
  let mut sources : List (String × String) := []
  for fp in actualPaths do
    if !(<- System.FilePath.pathExists fp) then
      return .error s!"file not found: {fp}"
    let src <- IO.FS.readFile fp
    sources := sources ++ [(fp, src)]
  match <- resolveImportedSources sources root? projCfg.searchDirs with
  | .error err => return .error err
  | .ok resolved => return .ok (resolved, projCfg)

/-- All commands that compile or execute code, including generated test harnesses,
    check sibling proofs from the entire resolved graph before lowering. -/
private def checkSources (sources : List (String × String)) (cfg : ResolvedProjectConfig)
    (explicitFiles : List String) : IO (Except String (List TModule)) := do
  let proofs <- discoverSiblingProofs sources
  return checkProject sources proofs cfg.noTrapsInCore explicitFiles

private def compileSources (sources : List (String × String)) (cfg : ResolvedProjectConfig)
    (explicitFiles : List String) : IO (Except String CoreProgram) := do
  let checked <- checkSources sources cfg explicitFiles
  return checked.bind fun tms => (lowerCheckedModules tms).mapError fun err =>
    Diag.format { severity := .error, file := err.file, span := err.span, message := err.message }

private def loadAndCompileFiles (filePaths : List String) :
    IO (Except String (CoreProgram × ResolvedProjectConfig)) := do
  match <- loadSourceFiles filePaths with
  | .error msg => return .error msg
  | .ok (sources, projCfg) =>
    return (← compileSources sources projCfg filePaths).map (·, projCfg)

private structure ParsedArgs where
  xyFiles : List String := []
  cShims : List System.FilePath := []
  outPath? : Option String := none
  proofPath? : Option String := none
  filter? : Option String := none
  timeoutSec? : Option Nat := none
  jobs? : Option Nat := none
  solvers? : Option String := none
  session : Bool := false
  timings : Bool := false
  coverage : Bool := false
  json : Bool := false

private def parseCliFlags (rest : List String) : Except String ParsedArgs :=
  let rec goAll (args : ParsedArgs) : List String -> Except String ParsedArgs
    | [] => .ok args
    | "-o" :: p :: tail => goAll { args with outPath? := some p } tail
    | "-o" :: [] => .error "missing argument after `-o`"
    | "--c-shim" :: p :: tail => goAll { args with cShims := args.cShims ++ [(p : System.FilePath)] } tail
    | "--c-shim" :: [] => .error "missing argument after `--c-shim`"
    | "--proof" :: p :: tail => goAll { args with proofPath? := some p } tail
    | "--proof" :: [] => .error "missing argument after `--proof`"
    | "--filter" :: p :: tail => goAll { args with filter? := some p } tail
    | "--filter" :: [] => .error "missing argument after `--filter`"
    | "--session" :: tail =>
      if args.session then .error "duplicate flag `--session`"
      else goAll { args with session := true } tail
    | "--timings" :: tail =>
      if args.timings then .error "duplicate flag `--timings`"
      else goAll { args with timings := true } tail
    | "--json" :: tail =>
      if args.json then .error "duplicate flag `--json`"
      else goAll { args with json := true } tail
    | "--coverage" :: tail =>
      if args.coverage then .error "duplicate flag `--coverage`"
      else goAll { args with coverage := true } tail
    | "--solvers" :: names :: tail =>
      if args.solvers?.isSome then .error "duplicate flag `--solvers`"
      else goAll { args with solvers? := some names } tail
    | "--solvers" :: [] => .error "missing argument after `--solvers`"
    | "--jobs" :: nStr :: tail =>
      match nStr.toNat? with
      | some n => if n > 0 && n <= 8 then goAll { args with jobs? := some n } tail else .error "`--jobs` must be between 1 and 8"
      | none => .error s!"invalid `--jobs` value `{nStr}`"
    | "--jobs" :: [] => .error "missing argument after `--jobs`"
    | "--timeout" :: nStr :: tail =>
      match nStr.toNat? with
      | some n => if n > 0 then goAll { args with timeoutSec? := some n } tail else .error "`--timeout` must be a positive integer"
      | none => .error s!"invalid `--timeout` value `{nStr}`"
    | "--timeout" :: [] => .error "missing argument after `--timeout`"
    | item :: tail =>
      if item.startsWith "-" then .error s!"unknown flag `{item}`"
      else goAll { args with xyFiles := args.xyFiles ++ [item] } tail
  goAll {} rest

private def validateFlags (cmd : String) (allowOut allowCShim allowProof allowFilter : Bool)
    (p : ParsedArgs) (allowTimeout : Bool := false) : Except String ParsedArgs := do
  if p.session && cmd != "check" then throw "`--session` is only supported by `check`"
  if p.timings && cmd != "check" then throw "`--timings` is only supported by `check`"
  if p.json && !p.coverage then throw "`--json` requires `verify --coverage`"
  if p.coverage then
    if cmd != "verify" then throw s!"flag `--coverage` is not supported by `{cmd}`"
    if p.proofPath?.isSome then throw "`--coverage` uses sibling proof files and cannot be combined with `--proof`"
    if p.xyFiles.contains "std" && p.xyFiles != ["std"] then
      throw "`verify --coverage std` cannot be combined with project files"
  if !allowOut && p.outPath?.isSome then
    throw s!"flag `-o` is not supported by `{cmd}`"
  if !allowCShim && !p.cShims.isEmpty then
    throw s!"flag `--c-shim` is not supported by `{cmd}`"
  if !allowProof && p.proofPath?.isSome then
    throw s!"flag `--proof` is not supported by `{cmd}`"
  if !allowFilter && p.filter?.isSome then
    throw s!"flag `--filter` is not supported by `{cmd}`"
  if cmd != "hammer" && (p.jobs?.isSome || p.solvers?.isSome) then
    throw "`--jobs` and `--solvers` are only supported by `hammer`"
  if !allowTimeout && p.timeoutSec?.isSome then
    throw s!"flag `--timeout` is not supported by `{cmd}`"
  .ok p

private def runExportHol (filePaths : List String) : IO UInt32 := do
  match <- loadSourceFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok (sources, _) =>
    match exportModulesToHol sources with
    | .error err =>
      let d : Diag := { severity := .error, file := err.file, span := err.span, message := err.message }
      IO.eprintln d.format
      return 1
    | .ok exp =>
      IO.print exp.render
      return 0

private def runVerify (parsed : ParsedArgs) : IO UInt32 := do
  match <- loadSourceFiles parsed.xyFiles with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok (sources, projCfg) =>
    let noTrapsInCore := projCfg.noTrapsInCore
    match parsed.proofPath? with
    | some proofPath =>
      if !(<- System.FilePath.pathExists proofPath) then
        IO.eprintln s!"error: proof file not found: {proofPath}"
        return 1
      let proofSrc <- IO.FS.readFile proofPath
      match verifyModulesWithProof sources proofPath proofSrc noTrapsInCore with
      | .error msg =>
        IO.eprintln msg
        return 1
      | .ok rep =>
        IO.println s!"verified: {rep.moduleName} ({rep.layer.name}, {rep.obligationsProved}/{rep.obligationsTotal} obligations, {rep.theoremsProved.length} theorem(s))"
        return 0
    | none =>
      let proofs <- discoverSiblingProofs sources
      match verifyProjectModules sources proofs noTrapsInCore parsed.xyFiles with
      | .error msg =>
        IO.eprintln msg
        return 1
      | .ok reps =>
        for rep in reps do
          IO.println s!"verified: {rep.moduleName} ({rep.layer.name}, {rep.obligationsProved}/{rep.obligationsTotal} obligations, {rep.theoremsProved.length} theorem(s))"
        return 0

private def runHammerGoal (target : HammerTarget) (solvers : List ExternalSolver)
    (timeoutSec jobs : Nat) : IO (Option HammerSuggestion) := do
  let loc := s!"{target.file}:{target.line} ({target.name})"
  let values := fun (bs : List (String × String)) =>
    if bs.isEmpty then "closed goal" else String.intercalate ", " (bs.map fun (k, v) => s!"{k} = {v}")
  match <- hammerTarget target solvers timeoutSec jobs with
  | .proved solver proof _ => return some { target, solver, proof }
  | .counterexample solver binds =>
    IO.eprintln s!"[{solver}] {loc}: validated counterexample to HOL goal: {values binds}"
  | .candidate solver binds =>
    IO.eprintln s!"[{solver}] {loc}: candidate counterexample (not validated): {values binds}"
  | .unreconstructed solver defs thms reason =>
    IO.eprintln s!"[{solver}] {loc}: solver reported unsat (premises: {defs ++ thms}), NOT certified by HolKernel: {reason}"
  | .timedOut reason => IO.eprintln s!"[hammer] {loc}: timed out ({reason})"
  | .nativeTimeout =>
    IO.eprintln s!"[hammer] {loc}: timed out during native checking; stopping search"
    -- The search scope has reaped its children and removed temporary files. The
    -- Lean runtime would otherwise join a non-interruptible pure tactic at exit.
    IO.Process.exit 1
  | .failed reason => IO.eprintln s!"[hammer] {loc}: {reason}"
  return none

private def runHammer (parsed : ParsedArgs) : IO UInt32 := do
  let solvers <- match <- selectHammerSolvers parsed.solvers? with
    | .ok ss => pure ss
    | .error msg => IO.eprintln msg; return 1
  let (sources, cfg) <- match <- loadSourceFiles parsed.xyFiles with
    | .ok loaded => pure loaded
    | .error msg => IO.eprintln msg; return 1
  let modules <- match typeCheckModules sources with
    | .ok ms => pure ms
    | .error e =>
      IO.eprintln s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}"
      return 1
  let strict := cfg.noTrapsInCore
  let single := parsed.proofPath?.isSome
  let proofs <- match parsed.proofPath? with
    | none => discoverSiblingProofs sources
    | some path => do
      if !(<- System.FilePath.pathExists path) then
        IO.eprintln s!"error: proof file not found: {path}"
        return 1
      let src <- IO.FS.readFile path
      let some tm := modules.find? (fun tm => extractProofHeaderName src == some tm.name) |
        IO.eprintln s!"{path}:1:1: error: proof module header does not match an input module"
        return 1
      pure [(tm.file, path, src)]
  let judged := if strict && !single then libraryModulesToJudge parsed.xyFiles modules else []
  let timeoutSec := parsed.timeoutSec?.getD 3
  let jobs := parsed.jobs?.getD 3
  let mut ifaces := []
  let mut total := 0
  for tm in modules do
    let (pf?, src?) := proofFor? proofs tm
    if single && pf?.isNone then continue
    let mustProve := strict && (single || !isLibraryModule parsed.xyFiles tm)
    let targets <- if pf?.isNone && !mustProve then pure [] else
      match collectHammerTargets tm pf? src? mustProve ifaces (single || mustProve) (!single) with
      | .ok ts => pure ts
      | .error e =>
        IO.eprintln e.render
        return 1
    let mut found := []
    if !targets.isEmpty && total == 0 then
      let names := String.intercalate ", " (solvers.map (·.name))
      let portfolio := if solvers.isEmpty then "native only" else s!"native + [{names}], up to {jobs} solver job(s)"
      IO.println s!"hammer: {portfolio}, {timeoutSec}s per goal"
      (<- IO.getStdout).flush
    let mut earlier := []
    let mut autoSolved := 0
    for target in targets do
      let goal := { target with provedThms := target.provedThms ++ earlier }
      -- Implicit VCs were collected before the preceding `by hammer` proofs
      -- existed. Retry the verifier's range pass with the new closed lemmas.
      -- Don't emit a redundant declaration; final file replay still checks it.
      if !single && target.kind == "obligation" && target.edit?.isNone && !earlier.isEmpty then
        if let .ok th := HolSteps.proveRange goal.theory goal.provedThms goal.goal then
          if th.hyps.isEmpty && alphaEq 1024 th.concl goal.goal then
            autoSolved := autoSolved + 1
            continue
      if let some suggestion <- runHammerGoal goal solvers timeoutSec jobs then
        if let some fact := suggestion.checkedLemma? then earlier := earlier ++ [fact]
        found := suggestion :: found
    if found.length + autoSolved != targets.length then
      if !found.isEmpty then IO.eprintln s!"hammer: {tm.name}: withholding {found.length} suggestion(s) until the whole file can replay"
      return 1
    -- Keep all replacements in memory. Verify the complete edited module through
    -- the same entry point as `verify` before printing any of its suggestions.
    let (text, messages) <- match renderHammerProof (src?.getD s!"proof {tm.name}\n") found.reverse with
      | .ok result => pure result
      | .error msg => IO.eprintln s!"hammer: {msg}"; return 1
    let path := pf?.getD (((tm.file.dropEnd 3).toString) ++ ".hol")
    let updated := if found.isEmpty then proofs else
      (tm.file, path, text) :: proofs.filter (fun (xy, _, _) => xy != tm.file)
    let checked := if single then verifyModuleWithInterface tm (some path) (some text) strict [] true false
                   else verifyProjectModule updated strict parsed.xyFiles judged ifaces tm
    match checked with
    | .error e =>
      IO.eprintln s!"hammer: offline replay failed: {e.render}"
      return 1
    | .ok (_, iface) =>
      ifaces := ifaces ++ [iface]
      total := total + found.length
      for msg in messages do IO.println msg
  if total == 0 then IO.println "hammer: no `by hammer` goals or undischarged obligations found"
  else IO.println s!"hammer: {total} goal(s) replayed offline; no files changed"
  return 0

private def checkOnce (p : ParsedArgs) (prev : CheckSession) : IO (CheckSession × Except String CoreProgram) := do
  match ← timedCheck p.timings "load" (loadSourceFiles p.xyFiles) with
  | .error msg => return (prev, .error msg)
  | .ok (sources, cfg) =>
    if !p.timings && !p.session then return (prev, ← compileSources sources cfg p.xyFiles)
    let proofs ← timedCheck p.timings "proof-files" (discoverSiblingProofs sources)
    prev.check sources proofs cfg.noTrapsInCore p.xyFiles p.timings

/-- Start immediately; a newline requests another snapshot. No polling, daemon, socket,
    code execution or on-disk trust. EOF returns the result of the last request. -/
private def runCheck (p : ParsedArgs) : IO UInt32 := do
  let mut session := CheckSession.empty
  let mut status : UInt32 := 0
  repeat
    let (next, result) ← try timedCheck p.timings "total" (checkOnce p session)
      catch e => pure (session, .error (toString e))
    session := next
    match result with
    | .error msg =>
      IO.eprintln msg
      if p.session then IO.println "failed"
      status := 1
    | .ok prog =>
      IO.println s!"ok: {prog.moduleName} ({prog.layer.name}, {prog.functions.length} fn(s))"
      status := 0
    if !p.session then break
    (← IO.getStdout).flush
    if (← (← IO.getStdin).getLine).isEmpty then break
  return status

private def runEval (filePaths : List String) : IO UInt32 := do
  match <- loadAndCompileFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok (prog, _) =>
    match evalMain prog with
    | .ok v =>
      IO.println v.render
      return 0
    | .trap r =>
      IO.eprintln s!"xylem trap: {r.message}"
      return 134
    | .outOfSteps =>
      IO.eprintln "error: Core IR interpreter step budget exceeded"
      return 1
    | .internalError msg =>
      IO.eprintln s!"internal error: {msg}"
      return 1

private def runEmitLl (filePaths : List String) (outPath? : Option String) : IO UInt32 := do
  match <- loadAndCompileFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok (prog, _) =>
    let ll <-
      match emitLlvmModule prog true with
      | .ok s => pure s
      | .error err =>
        IO.eprintln s!"LLVM emission error: {err}"
        return 1
    match <- discoverToolchain with
    | .error err =>
      IO.eprintln s!"error: {err}"
      return 1
    | .ok tc =>
      match outPath? with
      | some outP =>
        IO.FS.writeFile outP ll
        match <- verifyLlvmIr tc outP with
        | .ok () => return 0
        | .error err =>
          IO.eprintln err
          return 1
      | none =>
        let tmpDir : System.FilePath := "out/emit_ll"
        IO.FS.createDirAll tmpDir
        let tag <- uniqueTmpTag
        let tmpLl := tmpDir / s!"verify_{tag}.ll"
        IO.FS.writeFile tmpLl ll
        let vres <- verifyLlvmIr tc tmpLl
        removeFileQuiet tmpLl
        match vres with
        | .ok () =>
          IO.print ll
          return 0
        | .error err =>
          IO.eprintln err
          return 1

def buildFiles (filePaths : List String) (outBin : System.FilePath)
    (cShims : List System.FilePath := [])
    (extraFlags : Array String := #["-O2"]) : IO (Except String Unit) := do
  let (prog, projCfg) <-
    match <- loadAndCompileFiles filePaths with
    | .ok p => pure p
    | .error msg => return .error msg
  let tc <-
    match <- discoverToolchain with
    | .ok t => pure t
    | .error err => return .error err
  let runtimeC <-
    match <- resolveRuntimeCPath with
    | .ok p => pure p
    | .error err => return .error err
  let llDir : System.FilePath := "out/build"
  IO.FS.createDirAll llDir
  if let some parent := outBin.parent then
    IO.FS.createDirAll parent
  let tag <- uniqueTmpTag
  let llPath := llDir / s!"{prog.moduleName}_{tag}.ll"
  let llText <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => return .error s!"LLVM emission error: {err}"
  IO.FS.writeFile llPath llText
  let vres <- verifyLlvmIr tc llPath
  match vres with
  | .error err =>
    removeFileQuiet llPath
    return .error err
  | .ok () => pure ()
  let cres <- compileLlvmIr tc llPath (runtimeC :: (projCfg.cShims ++ cShims)) outBin extraFlags
    projCfg.cFlags.toArray projCfg.linkFlags.toArray
  removeFileQuiet llPath
  return cres

private def runBuild (parsed : ParsedArgs) : IO UInt32 := do
  let outBin : System.FilePath := parsed.outPath?.getD "out/a.out"
  match <- buildFiles parsed.xyFiles outBin parsed.cShims with
  | .ok () => return 0
  | .error err =>
    IO.eprintln err
    return 1

private def runExecute (parsed : ParsedArgs) : IO UInt32 := do
  let (outBin, isTemp) : System.FilePath × Bool <-
    match parsed.outPath? with
    | some p => pure ((p : System.FilePath), false)
    | none =>
      let tag <- uniqueTmpTag
      pure (("out/build" : System.FilePath) / s!"run_bin_{tag}", true)
  match <- buildFiles parsed.xyFiles outBin parsed.cShims with
  | .error err =>
    if isTemp then removeFileQuiet outBin
    IO.eprintln err
    return 1
  | .ok () =>
    let res <- IO.Process.output { cmd := outBin.toString, args := #[] }
    if isTemp then removeFileQuiet outBin
    if !res.stdout.isEmpty then IO.print res.stdout
    if !res.stderr.isEmpty then IO.eprint res.stderr
    return res.exitCode

private partial def collectXyFilesRecursive (dir : System.FilePath) (skipGenerated := false) : IO (List String) := do
  if !(<- isUsableDir dir) then return []
  let entries <- dir.readDir
  let mut acc : List String := []
  for entry in entries do
    let p := entry.path
    if skipGenerated then
      if entry.fileName.startsWith "." || entry.fileName == "out" then continue
      if ![.dir, .file].contains (<- p.symlinkMetadata).type then continue
    if (<- p.isDir) then
      let sub <- collectXyFilesRecursive p skipGenerated
      acc := acc ++ sub
    else if p.extension == some "xy" then
      acc := acc ++ [p.toString]
  return acc

/-- `std` denotes the same library used to resolve imports, independent of the current
    project's entry point and manifest. It can contain modules that no project uses yet. -/
private def coverageSources (paths : List String) :
    IO (Except String (List (String × String) × ResolvedProjectConfig)) := do
  if paths != ["std"] then return <- loadSourceFiles paths
  let some dir <- resolveStdDir | return .error "standard library not found (set XYLEM_STD_DIR)"
  let files := (<- collectXyFilesRecursive dir true).mergeSort
  if files.isEmpty then return .error s!"no `.xy` files found in {dir}"
  let sources <- files.mapM fun (fp : String) => do pure (fp, <- IO.FS.readFile fp)
  return .ok (sources, {})

private def runCoverage (paths : List String) (json : Bool) : IO UInt32 := do
  try
    let stdlib := paths == ["std"]
    let (sources, cfg) <- match <- coverageSources paths with
      | .error e => throw <| IO.userError e
      | .ok loaded => pure loaded
    let proofs <- discoverSiblingProofs sources
    match verificationCoverage sources proofs cfg.noTrapsInCore paths stdlib with
    | .error msg => IO.eprintln msg; return 1
    | .ok rows =>
      if json then IO.println (Coverage.renderJson rows stdlib cfg.noTrapsInCore)
      else IO.println (Coverage.render rows stdlib cfg.noTrapsInCore)
      let failures := rows.filterMap (·.failure)
      for e in failures do
        if cfg.noTrapsInCore then IO.eprintln e.render
        else if !json then
          let brief := (e.message.splitOn "\n").headD e.message
          IO.println s!"{e.file}:{e.line}:{e.column}: preview: {brief}"
      return if cfg.noTrapsInCore && !failures.isEmpty then 1 else 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1

/-- Imported files may still use the old grammar during a batch migration. Prepare
    them in memory; only explicit format targets may be written. -/
private def formatTypes (fp : String) (src : String) : IO (Option TModule) := do
  if !Fmt.needsTypes src then return none
  let dir <- resolveParentDir (<- IO.currentDir) fp
  let root? := (<- findProjectManifest dir).map Prod.fst
  let mut dirs := []
  if let some root := root? then
    if let .ok cfg <- loadProjectGraph root then dirs := cfg.searchDirs
  let .ok sources <- resolveImportedSources [(fp, src)] root? dirs
      (fun text => (Fmt.migrate text).toOption.getD text) | return none
  let .ok mods := typeCheckModules sources | return none
  return mods.find? (·.file == fp)

private def runFmt (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let paths := args.filter (· != "--check")
  try
    let mut files := []
    let paths <- if paths.isEmpty then do
        match <- findProjectManifest (<- IO.currentDir) with
        | some (root, _) => pure [(root / "src").toString]
        | none => pure ["."]
      else pure paths
    for arg in paths do
      if arg.startsWith "-" then throw <| IO.userError s!"unknown fmt flag `{arg}`"
      let p : System.FilePath := arg
      match (<- p.symlinkMetadata).type with
      | .dir => files := files ++ (<- collectXyFilesRecursive p true)
      | .file =>
        if p.extension != some "xy" then throw <| IO.userError s!"expected a `.xy` file or directory, got `{p}`"
        files := p.toString :: files
      | _ => throw <| IO.userError s!"not a regular file or directory: {p}"
    if files.isEmpty then throw <| IO.userError "no `.xy` files found"
    -- Validate the entire batch before touching even the first file.
    let mut changes := #[]
    for fp in files.eraseDups.mergeSort do
      let input <- IO.FS.readFile fp
      let result <- match Fmt.migrate input with
        | .error e => pure (.error e)
        | .ok src => do pure <| Fmt.style src (<- formatTypes fp src)
      match result with
      | .error e =>
        IO.eprintln (Diag.format ⟨.error, fp, e.span, e.message⟩)
        return 1
      | .ok out => if out != input then changes := changes.push (fp, out)
    for (fp, out) in changes do
      if check then IO.println s!"would format {fp}"
      else
        IO.FS.writeFile fp out
        IO.println s!"formatted {fp}"
    return if check && !changes.isEmpty then 1 else 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1

private def substrMatch (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def testFnCallKind (m : Module) (fnName : String) : Option (Bool × Bool) :=
  -- Returns `(takesUnitArg, returnsBool)`
  let fn? := m.decls.findSome? fun d =>
    match d with | .fn f => if f.name == fnName then some f else none | _ => none
  let sig? := m.decls.findSome? fun d =>
    match d with | .sig s => if s.name == fnName then some s else none | _ => none
  match fn? with
  | none => none
  | some f =>
    let takesUnit :=
      match f.params with
      | [] => false
      | [_] => true
      | _ => false
    if f.params.length > 1 then none
    else
      let retBool :=
        match sig? with
        | some s =>
          match s.ty with
          | .con "Bool" _ _ _ => true
          | .arrow _ (.con "Bool" _ _ _) _ => true
          | _ => false
        | none => false
      some (takesUnit, retBool)

/-- Discover all exported `test_*` functions in `filePaths` (or `src/` under `projectRoot`),
    compile a native test harness with leak checking enabled, and run all matching tests. -/
def runTestsForPaths (filePaths : List String) (projectRoot? : Option System.FilePath := none)
    (filter? : Option String := none) (cShims : List System.FilePath := []) : IO (Except String (Nat × Nat × String)) := do
  let cwd <- IO.currentDir
  let mut targetFiles := filePaths
  let mut root? := projectRoot?
  let mut projCfg : ResolvedProjectConfig := {}
  if targetFiles.isEmpty then
    let searchStart := root?.getD cwd
    match <- findProjectManifest searchStart with
    | none => return .error "no `.xy` files specified and no `xylem.toml` found for `xylem test`"
    | some (projRoot, _) =>
      root? := some projRoot
      match <- loadProjectGraph projRoot with
      | .error err => return .error err
      | .ok cfg =>
        projCfg := cfg
        targetFiles <- collectXyFilesRecursive (projRoot / "src")
        if targetFiles.isEmpty then
          let entryP := cfg.entryPath?.getD (projRoot / "src/Main.xy")
          targetFiles := [entryP.toString]
  else if root?.isNone then
    if let some firstFp := targetFiles.head? then
      let startD <- resolveParentDir cwd firstFp
      if let some (projRoot, _) <- findProjectManifest startD then
        root? := some projRoot
        match <- loadProjectGraph projRoot with
        | .error err => return .error err
        | .ok cfg => projCfg := cfg
  else if let some projRoot := root? then
    if (<- isUsableFile (projRoot / "xylem.toml")) then
      match <- loadProjectGraph projRoot with
      | .error err => return .error err
      | .ok cfg => projCfg := cfg

  let mut initSources : List (String × String) := []
  for fp in targetFiles do
    if !(<- System.FilePath.pathExists fp) then
      return .error s!"file not found: {fp}"
    let src <- IO.FS.readFile fp
    initSources := initSources ++ [(fp, src)]

  let allSources <-
    match <- resolveImportedSources initSources root? projCfg.searchDirs with
    | .ok s => pure s
    | .error err => return .error err

  -- Discover exported `test_*` functions in the explicitly targeted (project) files.
  let mut testCases : List (String × String × String × Bool × Bool) := [] -- `(modName, alias, fnName, takesUnit, retBool)`
  let mut modAliasList : List (String × String) := []
  let mut aliasIdx : Nat := 0
  for (fp, src) in initSources do
    match parseModule src with
    | .error e =>
      let d : Diag := { severity := .error, file := fp, span := e.span, message := e.message }
      return .error d.format
    | .ok m =>
      let modTests := m.exports.filterMap fun ex =>
        if ex.kind == .value && ex.name.startsWith "test_" then
          let fullName := s!"{m.name}.{ex.name}"
          let keep := match filter? with | some flt => substrMatch fullName flt | none => true
          if keep then
            match testFnCallKind m ex.name with
            | some (takesUnit, retBool) => some (ex.name, takesUnit, retBool)
            | none => none
          else none
        else none
      if !modTests.isEmpty then
        let aliasName := s!"TMod{aliasIdx}"
        aliasIdx := aliasIdx + 1
        modAliasList := modAliasList ++ [(m.name, aliasName)]
        for (fnName, takesUnit, retBool) in modTests do
          testCases := testCases ++ [(m.name, aliasName, fnName, takesUnit, retBool)]

  if testCases.isEmpty then
    -- A filter selecting zero tests must not turn broken proofs into a green result.
    return (← checkSources allSources projCfg targetFiles).map fun _ => (0, 0, "0 tests discovered\n")

  -- Synthesize a clean `shell` test runner module executing every discovered test.
  let importLines := modAliasList.map fun (mn, al) => s!"import {mn} as {al}"
  let mut bodyLines : List String := ["  let passed = 0", "      failed = 0"]
  for (mn, al, fnName, takesUnit, retBool) in testCases do
    let callExpr := if takesUnit then s!"{al}.{fnName} ()" else s!"{al}.{fnName}"
    let label := s!"{mn}.{fnName}"
    if retBool then
      bodyLines := bodyLines ++
        [ s!"      ok = {callExpr}"
        , s!"      (c, passed, failed) = case"
        , s!"        | ok -> (Console.print c &\"PASS {label}\", passed + 1, failed)"
        , s!"        | otherwise -> (Console.print c &\"FAIL {label}\", passed, failed + 1)"
        ]
    else
      bodyLines := bodyLines ++
        [ s!"      () = {callExpr}"
        , s!"      c = Console.print c &\"PASS {label}\""
        , s!"      passed = passed + 1"
        ]
  bodyLines := bodyLines ++
    [ "      () = assert (passed >= 0 && failed == 0)"
    , "  in c"
    ]
  let runnerSrc :=
    "shell module XylemTestRunner exposing (main)\n" ++
    String.intercalate "\n" importLines ++ "\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    String.intercalate "\n" bodyLines ++ "\n"

  let prog <-
    match <- compileSources (allSources ++ [("<test-runner>", runnerSrc)]) projCfg targetFiles with
    | .ok p => pure p
    | .error msg => return .error msg
  let tc <-
    match <- discoverToolchain with
    | .ok t => pure t
    | .error err => return .error err
  let runtimeC <-
    match <- resolveRuntimeCPath with
    | .ok p => pure p
    | .error err => return .error err
  let testDir : System.FilePath := "out/xylem_test_run"
  IO.FS.createDirAll testDir
  let tag <- uniqueTmpTag
  let llPath := testDir / s!"runner_{tag}.ll"
  let binPath := testDir / s!"runner_bin_{tag}"
  let llText <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => return .error s!"LLVM emission error: {err}"
  IO.FS.writeFile llPath llText
  let vres <- verifyLlvmIr tc llPath
  match vres with
  | .error err =>
    removeFileQuiet llPath
    return .error err
  | .ok () => pure ()
  let cres <- compileLlvmIr tc llPath (runtimeC :: (projCfg.cShims ++ cShims)) binPath #["-O2"]
      projCfg.cFlags.toArray projCfg.linkFlags.toArray
  removeFileQuiet llPath
  match cres with
  | .error err =>
    removeFileQuiet binPath
    return .error err
  | .ok () => pure ()
  let res <- IO.Process.output { cmd := binPath.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  removeFileQuiet binPath
  let outLines := res.stdout.splitOn "\n"
  let passCount := (outLines.filter (fun l => l.startsWith "PASS ")).length
  let failCount := (outLines.filter (fun l => l.startsWith "FAIL ")).length
  let combinedOut := res.stdout ++ (if res.stderr.isEmpty then "" else "\n" ++ res.stderr)
  if res.exitCode != 0 && failCount == 0 then
    return .error s!"test runner trapped/failed (exit {res.exitCode}):\n{combinedOut}"
  return .ok (passCount, failCount, combinedOut)

private def runTestCmd (parsed : ParsedArgs) : IO UInt32 := do
  match <- runTestsForPaths parsed.xyFiles none parsed.filter? parsed.cShims with
  | .error err =>
    IO.eprintln err
    return 1
  | .ok (passed, failed, output) =>
    if !output.isEmpty then IO.print output
    IO.println s!"test result: {passed} passed, {failed} failed"
    return if failed == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
    IO.println helpText
    return 0
  | ["--version"] | ["-V"] =>
    IO.println versionString
    return 0
  | ["check-toolchain"] =>
    runCheckToolchain
  | "fmt" :: rest => runFmt rest
  | "check" :: rest =>
    match parseCliFlags rest >>= validateFlags "check" false false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runCheck p
  | "verify" :: rest =>
    match parseCliFlags rest >>= validateFlags "verify" false false true false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => if p.coverage then runCoverage p.xyFiles p.json else runVerify p
  | ["hammer", "--list-solvers"] => listHammerSolvers
  | "hammer" :: rest =>
    match parseCliFlags rest >>= fun p => validateFlags "hammer" false false true false p true with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runHammer p
  | "export-hol" :: rest =>
    match parseCliFlags rest >>= validateFlags "export-hol" false false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runExportHol p.xyFiles
  | "eval" :: rest =>
    match parseCliFlags rest >>= validateFlags "eval" false false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runEval p.xyFiles
  | "emit-ll" :: rest =>
    match parseCliFlags rest >>= validateFlags "emit-ll" true false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runEmitLl p.xyFiles p.outPath?
  | "build" :: rest =>
    match parseCliFlags rest >>= validateFlags "build" true true false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runBuild p
  | "run" :: rest =>
    match parseCliFlags rest >>= validateFlags "run" true true false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runExecute p
  | "test" :: rest =>
    match parseCliFlags rest >>= validateFlags "test" false true false true with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runTestCmd p
  | other =>
    IO.eprintln s!"error: unknown arguments: {String.intercalate " " other}"
    IO.eprintln helpText
    return 1

end Xylem.Shell
