import Xylem.Pure.Diag
import Xylem.Shell.Toolchain

namespace Xylem.Shell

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
  | other =>
    IO.eprintln s!"error: unknown arguments: {String.intercalate " " other}"
    IO.eprintln helpText
    return 1

end Xylem.Shell
