import Xylem.Core.Compile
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

private def loadSourceFiles (filePaths : List String) : IO (Except String (List (String × String))) := do
  if filePaths.isEmpty then
    return .error "no input `.xy` files specified"
  let mut sources : List (String × String) := []
  for fp in filePaths do
    if !(<- System.FilePath.pathExists fp) then
      return .error s!"file not found: {fp}"
    let src <- IO.FS.readFile fp
    sources := sources ++ [(fp, src)]
  return .ok sources

private def loadAndCompileFiles (filePaths : List String) : IO (Except String CoreProgram) := do
  match <- loadSourceFiles filePaths with
  | .error msg => return .error msg
  | .ok sources =>
    match compileModulesToCore sources with
    | .ok prog => return .ok prog
    | .error err =>
      let d : Diag := { severity := .error, file := err.file, span := err.span, message := err.message }
      return .error d.format

private structure ParsedArgs where
  xyFiles : List String
  cShims : List System.FilePath
  outPath? : Option String
  proofPath? : Option String

private def parseCliFlags (rest : List String) : Except String ParsedArgs :=
  let rec goAll (accXy : List String) (accC : List System.FilePath) (outP : Option String)
      (proofP : Option String) : List String -> Except String ParsedArgs
    | [] => .ok { xyFiles := accXy, cShims := accC, outPath? := outP, proofPath? := proofP }
    | "-o" :: p :: tail => goAll accXy accC (some p) proofP tail
    | "-o" :: [] => .error "missing argument after `-o`"
    | "--c-shim" :: p :: tail => goAll accXy (accC ++ [(p : System.FilePath)]) outP proofP tail
    | "--c-shim" :: [] => .error "missing argument after `--c-shim`"
    | "--proof" :: p :: tail => goAll accXy accC outP (some p) tail
    | "--proof" :: [] => .error "missing argument after `--proof`"
    | item :: tail =>
      if item.startsWith "-" then .error s!"unknown flag `{item}`"
      else goAll (accXy ++ [item]) accC outP proofP tail
  goAll [] [] none none rest

private def validateFlags (cmd : String) (allowOut allowCShim allowProof : Bool)
    (p : ParsedArgs) : Except String ParsedArgs := do
  if !allowOut && p.outPath?.isSome then
    throw s!"flag `-o` is not supported by `{cmd}`"
  if !allowCShim && !p.cShims.isEmpty then
    throw s!"flag `--c-shim` is not supported by `{cmd}`"
  if !allowProof && p.proofPath?.isSome then
    throw s!"flag `--proof` is not supported by `{cmd}`"
  .ok p

private def runExportHol (filePaths : List String) : IO UInt32 := do
  match <- loadSourceFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok sources =>
    match exportModulesToHol sources with
    | .error err =>
      let d : Diag := { severity := .error, file := err.file, span := err.span, message := err.message }
      IO.eprintln d.format
      return 1
    | .ok exp =>
      IO.print exp.render
      return 0

private def runVerify (parsed : ParsedArgs) : IO UInt32 := do
  let proofPath <-
    match parsed.proofPath? with
    | some p => pure p
    | none =>
      IO.eprintln "error: `verify` requires `--proof <file.hol>`"
      return 1
  if !(<- System.FilePath.pathExists proofPath) then
    IO.eprintln s!"error: proof file not found: {proofPath}"
    return 1
  match <- loadSourceFiles parsed.xyFiles with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok sources =>
    let proofSrc <- IO.FS.readFile proofPath
    match verifyModulesWithProof sources proofPath proofSrc with
    | .error msg =>
      IO.eprintln msg
      return 1
    | .ok rep =>
      IO.println s!"verified: {rep.moduleName} ({rep.layer.name}, {rep.obligationsProved}/{rep.obligationsTotal} obligations, {rep.theoremsProved.length} theorem(s))"
      return 0

private def runCheck (filePaths : List String) : IO UInt32 := do
  match <- loadAndCompileFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok prog =>
    IO.println s!"ok: {prog.moduleName} ({prog.layer.name}, {prog.functions.length} fn(s))"
    return 0

private def runEval (filePaths : List String) : IO UInt32 := do
  match <- loadAndCompileFiles filePaths with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok prog =>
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
  | .ok prog =>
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

private def isUsableFile (p : System.FilePath) : IO Bool := do
  if !(<- p.pathExists) then return false
  return !(<- p.isDir)

/-- Locate `runtime/xylem_rt.c` robustly across working directories:
    1. `XYLEM_RUNTIME_C` environment override (when non-empty),
    2. `./runtime/xylem_rt.c` relative to CWD,
    3. `<exeDir>/../.../runtime/xylem_rt.c` walking up from `IO.appPath` (covers `.lake/build/bin/xylem`). -/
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

def buildFiles (filePaths : List String) (outBin : System.FilePath)
    (cShims : List System.FilePath := [])
    (extraFlags : Array String := #["-O2"]) : IO (Except String Unit) := do
  let prog <-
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
  let llPath := llDir / s!"{prog.moduleName}.ll"
  let llText <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => return .error s!"LLVM emission error: {err}"
  IO.FS.writeFile llPath llText
  match <- verifyLlvmIr tc llPath with
  | .error err => return .error err
  | .ok () => pure ()
  compileLlvmIr tc llPath (runtimeC :: cShims) outBin extraFlags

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
    match parseCliFlags rest >>= validateFlags "check" false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runCheck p.xyFiles
  | "verify" :: rest =>
    match parseCliFlags rest >>= validateFlags "verify" false false true with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runVerify p
  | "export-hol" :: rest =>
    match parseCliFlags rest >>= validateFlags "export-hol" false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runExportHol p.xyFiles
  | "eval" :: rest =>
    match parseCliFlags rest >>= validateFlags "eval" false false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runEval p.xyFiles
  | "emit-ll" :: rest =>
    match parseCliFlags rest >>= validateFlags "emit-ll" true false false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runEmitLl p.xyFiles p.outPath?
  | "build" :: rest =>
    match parseCliFlags rest >>= validateFlags "build" true true false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runBuild p
  | "run" :: rest =>
    match parseCliFlags rest >>= validateFlags "run" true true false with
    | .error err => IO.eprintln s!"error: {err}"; return 1
    | .ok p => runExecute p
  | other =>
    IO.eprintln s!"error: unknown arguments: {String.intercalate " " other}"
    IO.eprintln helpText
    return 1

end Xylem.Shell
