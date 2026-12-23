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

private def loadAndCompile (filePath : String) : IO (Except String CoreProgram) := do
  if !(<- System.FilePath.pathExists filePath) then
    return .error s!"file not found: {filePath}"
  let src <- IO.FS.readFile filePath
  match compileToCore src with
  | .ok prog => return .ok prog
  | .error err =>
    let d : Diag := { severity := .error, file := filePath, span := err.span, message := err.message }
    return .error d.format

private def runCheck (filePath : String) : IO UInt32 := do
  match <- loadAndCompile filePath with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok prog =>
    IO.println s!"ok: {prog.moduleName} ({prog.layer.name}, {prog.functions.length} fn(s))"
    return 0

private def runEval (filePath : String) : IO UInt32 := do
  match <- loadAndCompile filePath with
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

private def runEmitLl (filePath : String) (outPath? : Option String) : IO UInt32 := do
  match <- loadAndCompile filePath with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok prog =>
    let ll := emitLlvmModule prog true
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

def buildFile (filePath : String) (outBin : System.FilePath)
    (extraFlags : Array String := #["-O2"]) : IO (Except String Unit) := do
  let prog <-
    match <- loadAndCompile filePath with
    | .ok p => pure p
    | .error msg => return .error msg
  let tc <-
    match <- discoverToolchain with
    | .ok t => pure t
    | .error err => return .error err
  let llDir : System.FilePath := "out/build"
  IO.FS.createDirAll llDir
  if let some parent := outBin.parent then
    IO.FS.createDirAll parent
  let llPath := llDir / s!"{prog.moduleName}.ll"
  IO.FS.writeFile llPath (emitLlvmModule prog true)
  match <- verifyLlvmIr tc llPath with
  | .error err => return .error err
  | .ok () => pure ()
  compileLlvmIr tc llPath ["runtime/xylem_rt.c"] outBin extraFlags

private def runBuild (filePath : String) (outBin : String) : IO UInt32 := do
  match <- buildFile filePath outBin with
  | .ok () => return 0
  | .error err =>
    IO.eprintln err
    return 1

private def runExecute (filePath : String) : IO UInt32 := do
  let outBin : System.FilePath := "out/run_bin"
  match <- buildFile filePath outBin with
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
  | ["check", file] =>
    runCheck file
  | ["eval", file] =>
    runEval file
  | ["emit-ll", file] =>
    runEmitLl file none
  | ["emit-ll", file, "-o", outFile] =>
    runEmitLl file (some outFile)
  | ["build", file] =>
    runBuild file "out/a.out"
  | ["build", file, "-o", outFile] =>
    runBuild file outFile
  | ["run", file] =>
    runExecute file
  | other =>
    IO.eprintln s!"error: unknown arguments: {String.intercalate " " other}"
    IO.eprintln helpText
    return 1

end Xylem.Shell
