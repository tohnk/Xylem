import Xylem.Core.Compile
import Xylem.Core.Manifest
import Xylem.Pure.Diag
import Xylem.Pure.LlvmEmit
import Xylem.Shell.Toolchain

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

/-- Resolve all transitive `import Foo.Bar` dependencies for an initial set of `(filePath, sourceText)`
    files, searching `<projectRoot>/src/`, each loaded file's parent directory, and `<stdDir>/`. -/
def resolveImportedSources (initialSources : List (String × String))
    (projectRoot? : Option System.FilePath := none) : IO (Except String (List (String × String))) := do
  let stdDir? <- resolveStdDir
  let mut loaded : List (String × String) := initialSources
  let mut loadedModNames : List String := []
  let mut pendingImports : List String := []
  let mut searchDirs : List System.FilePath := []
  if let some root := projectRoot? then
    let srcDir := root / "src"
    if (<- isUsableDir srcDir) then
      searchDirs := searchDirs ++ [srcDir]
    searchDirs := searchDirs ++ [root]
  for (fp, src) in initialSources do
    let p : System.FilePath := fp
    if let some par := p.parent then
      if !searchDirs.contains par then
        searchDirs := searchDirs ++ [par]
    match parse src with
    | .ok m =>
      loadedModNames := m.name :: loadedModNames
      for imp in m.imports do
        if !pendingImports.contains imp.moduleName then
          pendingImports := pendingImports ++ [imp.moduleName]
    | .error _ =>
      -- Leave parse errors to be reported cleanly by `compileModulesToCore` with full spans.
      pure ()
  if let some stdD := stdDir? then
    if !searchDirs.contains stdD then
      searchDirs := searchDirs ++ [stdD]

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
        let src <- IO.FS.readFile foundPath
        let fpStr := foundPath.toString
        loaded := loaded ++ [(fpStr, src)]
        loadedModNames := modName :: loadedModNames
        match parse src with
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
    IO (Except String (List (String × String) × List System.FilePath × Bool)) := do
  let cwd <- IO.currentDir
  let mut actualPaths := filePaths
  let mut extraShims : List System.FilePath := []
  let mut noTrapsInCore : Bool := false
  let mut root? := projectRoot?
  if actualPaths.isEmpty then
    match <- findProjectManifest cwd with
    | none =>
      return .error "no input `.xy` files specified (and no `xylem.toml` found)"
    | some (projRoot, manifestPath) =>
      root? := some projRoot
      match <- loadManifestAt manifestPath with
      | .error err => return .error err
      | .ok mf =>
        let entryP := projRoot / mf.entry
        actualPaths := [entryP.toString]
        extraShims := mf.cShims.map (fun (s : String) => projRoot / (s : System.FilePath))
        noTrapsInCore := mf.noTrapsInCore
  else if root?.isNone then
    if let some firstFp := actualPaths.head? then
      let p : System.FilePath := firstFp
      let startD := (p.parent).getD cwd
      if let some (projRoot, manifestPath) <- findProjectManifest startD then
        root? := some projRoot
        match <- loadManifestAt manifestPath with
        | .error err => return .error err
        | .ok mf =>
          extraShims := mf.cShims.map (fun (s : String) => projRoot / (s : System.FilePath))
          noTrapsInCore := mf.noTrapsInCore
  let mut sources : List (String × String) := []
  for fp in actualPaths do
    if !(<- System.FilePath.pathExists fp) then
      return .error s!"file not found: {fp}"
    let src <- IO.FS.readFile fp
    sources := sources ++ [(fp, src)]
  match <- resolveImportedSources sources root? with
  | .error err => return .error err
  | .ok resolved => return .ok (resolved, extraShims, noTrapsInCore)

private def loadAndCompileFiles (filePaths : List String) :
    IO (Except String (CoreProgram × List (String × String) × List System.FilePath × Bool)) := do
  match <- loadSourceFiles filePaths with
  | .error msg => return .error msg
  | .ok (sources, manifestShims, noTrapsInCore) =>
    match compileModulesToCore sources with
    | .ok prog => return .ok (prog, sources, manifestShims, noTrapsInCore)
    | .error err =>
      let d : Diag := { severity := .error, file := err.file, span := err.span, message := err.message }
      return .error d.format

private structure ParsedArgs where
  xyFiles : List String
  cShims : List System.FilePath
  outPath? : Option String
  proofPath? : Option String
  filter? : Option String := none

private def parseCliFlags (rest : List String) : Except String ParsedArgs :=
  let rec goAll (accXy : List String) (accC : List System.FilePath) (outP : Option String)
      (proofP : Option String) (filtP : Option String) : List String -> Except String ParsedArgs
    | [] => .ok { xyFiles := accXy, cShims := accC, outPath? := outP, proofPath? := proofP, filter? := filtP }
    | "-o" :: p :: tail => goAll accXy accC (some p) proofP filtP tail
    | "-o" :: [] => .error "missing argument after `-o`"
    | "--c-shim" :: p :: tail => goAll accXy (accC ++ [(p : System.FilePath)]) outP proofP filtP tail
    | "--c-shim" :: [] => .error "missing argument after `--c-shim`"
    | "--proof" :: p :: tail => goAll accXy accC outP (some p) filtP tail
    | "--proof" :: [] => .error "missing argument after `--proof`"
    | "--filter" :: p :: tail => goAll accXy accC outP proofP (some p) tail
    | "--filter" :: [] => .error "missing argument after `--filter`"
    | item :: tail =>
      if item.startsWith "-" then .error s!"unknown flag `{item}`"
      else goAll (accXy ++ [item]) accC outP proofP filtP tail
  goAll [] [] none none none rest

private def validateFlags (cmd : String) (allowOut allowCShim allowProof allowFilter : Bool)
    (p : ParsedArgs) : Except String ParsedArgs := do
  if !allowOut && p.outPath?.isSome then
    throw s!"flag `-o` is not supported by `{cmd}`"
  if !allowCShim && !p.cShims.isEmpty then
    throw s!"flag `--c-shim` is not supported by `{cmd}`"
  if !allowProof && p.proofPath?.isSome then
    throw s!"flag `--proof` is not supported by `{cmd}`"
  if !allowFilter && p.filter?.isSome then
    throw s!"flag `--filter` is not supported by `{cmd}`"
  .ok p

private def runExportHol (filePaths : List String) : IO UInt32 := do
  match <- loadSourceFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok (sources, _, _) =>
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
  | .ok (sources, _, noTrapsInCore) =>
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

private def runCheck (filePaths : List String) : IO UInt32 := do
  match <- loadAndCompileFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok (prog, _, _, _) =>
    IO.println s!"ok: {prog.moduleName} ({prog.layer.name}, {prog.functions.length} fn(s))"
    return 0

private def runEval (filePaths : List String) : IO UInt32 := do
  match <- loadAndCompileFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok (prog, _, _, _) =>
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
  | .ok (prog, _, _, _) =>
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
        let tmpLl := tmpDir / "verify.ll"
        IO.FS.writeFile tmpLl ll
        match <- verifyLlvmIr tc tmpLl with
        | .ok () =>
          IO.print ll
          return 0
        | .error err =>
          IO.eprintln err
          return 1

def buildFiles (filePaths : List String) (outBin : System.FilePath)
    (cShims : List System.FilePath := [])
    (extraFlags : Array String := #["-O2"]) : IO (Except String Unit) := do
  let (prog, sources, manifestShims, noTrapsInCore) <-
    match <- loadAndCompileFiles filePaths with
    | .ok p => pure p
    | .error msg => return .error msg
  -- When `[verify] no_traps_in_core = true` in `xylem.toml`, `xylem build` automatically runs
  -- full bottom-up verification before codegen so strict projects cannot emit unverified binaries.
  if noTrapsInCore then
    let proofs <- discoverSiblingProofs sources
    match verifyProjectModules sources proofs true filePaths with
    | .error msg => return .error msg
    | .ok _ => pure ()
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
  let llPath := llDir / s!"{prog.moduleName}.ll"
  let llText <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => return .error s!"LLVM emission error: {err}"
  IO.FS.writeFile llPath llText
  match <- verifyLlvmIr tc llPath with
  | .error err => return .error err
  | .ok () => pure ()
  compileLlvmIr tc llPath (runtimeC :: (manifestShims ++ cShims)) outBin extraFlags

private def runBuild (parsed : ParsedArgs) : IO UInt32 := do
  let outBin : System.FilePath := parsed.outPath?.getD "out/a.out"
  match <- buildFiles parsed.xyFiles outBin parsed.cShims with
  | .ok () => return 0
  | .error err =>
    IO.eprintln err
    return 1

private def runExecute (parsed : ParsedArgs) : IO UInt32 := do
  let outBin : System.FilePath := parsed.outPath?.getD "out/run_bin"
  match <- buildFiles parsed.xyFiles outBin parsed.cShims with
  | .error err =>
    IO.eprintln err
    return 1
  | .ok () =>
    let res <- IO.Process.output { cmd := outBin.toString, args := #[] }
    if !res.stdout.isEmpty then IO.print res.stdout
    if !res.stderr.isEmpty then IO.eprint res.stderr
    return res.exitCode

private partial def collectXyFilesRecursive (dir : System.FilePath) : IO (List String) := do
  if !(<- isUsableDir dir) then return []
  let entries <- dir.readDir
  let mut acc : List String := []
  for entry in entries do
    let p := entry.path
    if (<- p.isDir) then
      let sub <- collectXyFilesRecursive p
      acc := acc ++ sub
    else if p.extension == some "xy" then
      acc := acc ++ [p.toString]
  return acc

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
  let mut manifestShims : List System.FilePath := []
  if targetFiles.isEmpty then
    let searchStart := root?.getD cwd
    match <- findProjectManifest searchStart with
    | none => return .error "no `.xy` files specified and no `xylem.toml` found for `xylem test`"
    | some (projRoot, manifestPath) =>
      root? := some projRoot
      match <- loadManifestAt manifestPath with
      | .error err => return .error err
      | .ok mf =>
        manifestShims := mf.cShims.map (fun (s : String) => projRoot / (s : System.FilePath))
        targetFiles <- collectXyFilesRecursive (projRoot / "src")
        if targetFiles.isEmpty then
          targetFiles := [(projRoot / mf.entry).toString]
  else if root?.isNone then
    if let some firstFp := targetFiles.head? then
      let p : System.FilePath := firstFp
      let startD := (p.parent).getD cwd
      if let some (projRoot, manifestPath) <- findProjectManifest startD then
        root? := some projRoot
        if let .ok mf <- loadManifestAt manifestPath then
          manifestShims := mf.cShims.map (fun (s : String) => projRoot / (s : System.FilePath))

  let mut initSources : List (String × String) := []
  for fp in targetFiles do
    if !(<- System.FilePath.pathExists fp) then
      return .error s!"file not found: {fp}"
    let src <- IO.FS.readFile fp
    initSources := initSources ++ [(fp, src)]

  let allSources <-
    match <- resolveImportedSources initSources root? with
    | .ok s => pure s
    | .error err => return .error err

  -- Discover exported `test_*` functions in the explicitly targeted (project) files.
  let mut testCases : List (String × String × String × Bool × Bool) := [] -- `(modName, alias, fnName, takesUnit, retBool)`
  let mut modAliasList : List (String × String) := []
  let mut aliasIdx : Nat := 0
  for (fp, src) in initSources do
    match parse src with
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
    return .ok (0, 0, "0 tests discovered\n")

  -- Synthesize a clean `shell` test runner module executing every discovered test.
  let importLines := modAliasList.map fun (mn, al) => s!"import {mn} as {al}"
  let mut bodyLines : List String := ["  let passed = 0", "      failed = 0"]
  for (mn, al, fnName, takesUnit, retBool) in testCases do
    let callExpr := if takesUnit then s!"{al}.{fnName} ()" else s!"{al}.{fnName}"
    let label := s!"{mn}.{fnName}"
    if retBool then
      bodyLines := bodyLines ++
        [ s!"      ok = {callExpr}"
        , s!"      (c, passed, failed) = case ok of"
        , s!"        True -> (Console.print c &\"PASS {label}\", passed + 1, failed)"
        , s!"        False -> (Console.print c &\"FAIL {label}\", passed, failed + 1)"
        ]
    else
      bodyLines := bodyLines ++
        [ s!"      () = {callExpr}"
        , s!"      c = Console.print c &\"PASS {label}\""
        , s!"      passed = passed + 1"
        ]
  bodyLines := bodyLines ++
    [ "      c = Console.print c &\"--- summary ---\""
    , "      c = Console.printInt c passed"
    , "      c = Console.printInt c failed"
    , "      () = assert (failed == 0)"
    , "  in c"
    ]
  let runnerSrc :=
    "shell module XylemTestRunner exposing (main)\n" ++
    String.intercalate "\n" importLines ++ "\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    String.intercalate "\n" bodyLines ++ "\n"

  let prog <-
    match compileModulesToCore (allSources ++ [("<test-runner>", runnerSrc)]) with
    | .ok p => pure p
    | .error err =>
      let d : Diag := { severity := .error, file := err.file, span := err.span, message := err.message }
      return .error d.format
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
  let llPath := testDir / "runner.ll"
  let binPath := testDir / "runner_bin"
  let llText <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => return .error s!"LLVM emission error: {err}"
  IO.FS.writeFile llPath llText
  match <- verifyLlvmIr tc llPath with
  | .error err => return .error err
  | .ok () => pure ()
  match <- compileLlvmIr tc llPath (runtimeC :: (manifestShims ++ cShims)) binPath #["-O2"] with
  | .error err => return .error err
  | .ok () => pure ()
  let res <- IO.Process.output { cmd := binPath.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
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
  | "check" :: rest =>
    match parseCliFlags rest >>= validateFlags "check" false false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runCheck p.xyFiles
  | "verify" :: rest =>
    match parseCliFlags rest >>= validateFlags "verify" false false true false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runVerify p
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
