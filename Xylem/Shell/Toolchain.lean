namespace Xylem.Shell

structure Toolchain where
  optPath : String
  clangPath : String
  deriving Repr

private def isUsableToolFile (path : String) : IO Bool := do
  let fp : System.FilePath := path
  if !(<- fp.pathExists) then
    return false
  return !(<- fp.isDir)

private def firstExisting (candidates : List String) : IO (Option String) := do
  for c in candidates do
    if (<- isUsableToolFile c) then
      return some c
  return none

private def whichInPath (tool : String) : IO (Option String) := do
  let out <- IO.Process.output { cmd := "/usr/bin/which", args := #[tool] }
  if out.exitCode == 0 then
    let trimmed := out.stdout.trimAscii.toString
    if trimmed.isEmpty then return none
    else if (<- isUsableToolFile trimmed) then return some trimmed
    else return none
  else
    return none

/-- Discover `opt` and `clang`. Prefers a co-located `(opt, clang)` pair in the same bin
    directory (`XYLEM_LLVM_BIN`, `/opt/homebrew/opt/llvm/bin`, `/usr/local/opt/llvm/bin`,
    or `opt`'s directory from `$PATH`) so `opt` and `clang` share the same LLVM version,
    before falling back to independent search. Treats empty `XYLEM_LLVM_BIN=""` as unset
    and rejects directories (e.g. `/opt`). -/
def discoverToolchain : IO (Except String Toolchain) := do
  let envDir? <- match (<- IO.getEnv "XYLEM_LLVM_BIN") with
    | some d =>
      let trimmed := d.trimAscii.toString
      pure (if trimmed.isEmpty then none else some trimmed)
    | none => pure none
  let pairedDirs : List String :=
    (match envDir? with | some d => [d] | none => [])
    ++ ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
  for d in pairedDirs do
    let optP := s!"{d}/opt"
    let clangP := s!"{d}/clang"
    if (<- isUsableToolFile optP) && (<- isUsableToolFile clangP) then
      return .ok { optPath := optP, clangPath := clangP }

  let optCandidates : List String :=
    (match envDir? with | some d => [s!"{d}/opt"] | none => [])
    ++ ["/opt/homebrew/opt/llvm/bin/opt", "/usr/local/opt/llvm/bin/opt"]
  let optPath? <- match <- firstExisting optCandidates with
    | some p => pure (some p)
    | none => whichInPath "opt"

  -- If `opt` was found (e.g. via PATH), prefer a sibling `clang` in the same directory first.
  let siblingClang? <- match optPath? with
    | some optP =>
      match (optP : System.FilePath).parent with
      | some parent =>
        let cand := (parent / "clang").toString
        if (<- isUsableToolFile cand) then pure (some cand) else pure none
      | none => pure none
    | none => pure none

  let clangCandidates : List String :=
    (match envDir? with | some d => [s!"{d}/clang"] | none => [])
    ++ ["/opt/homebrew/opt/llvm/bin/clang", "/usr/local/opt/llvm/bin/clang", "/usr/bin/clang"]
  let clangPath? <- match siblingClang? with
    | some p => pure (some p)
    | none =>
      match <- firstExisting clangCandidates with
      | some p => pure (some p)
      | none => whichInPath "clang"

  match optPath?, clangPath? with
  | some optPath, some clangPath =>
    return .ok { optPath, clangPath }
  | none, _ =>
    return .error "LLVM `opt` not found (checked XYLEM_LLVM_BIN, /opt/homebrew/opt/llvm/bin, and PATH)"
  | _, none =>
    return .error "`clang` not found (checked XYLEM_LLVM_BIN, /opt/homebrew/opt/llvm/bin, /usr/bin/clang, and PATH)"

/-- Environment overrides that clear Lake/Lean loader paths so external `opt`/`clang`
    binaries load their own `libLLVM` instead of Lean's private toolchain dylib. -/
def cleanToolEnv : Array (String × Option String) :=
  #[ ("DYLD_LIBRARY_PATH", none)
   , ("DYLD_FALLBACK_LIBRARY_PATH", none)
   , ("LD_LIBRARY_PATH", none)
   ]

/-- Run an external toolchain binary with Lean's dynamic library search paths cleared. -/
def runExternalTool (cmd : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := cmd, args := args, env := cleanToolEnv }

/-- Verify textual LLVM IR using `opt -passes=verify -disable-output`. -/
def verifyLlvmIr (tc : Toolchain) (llPath : System.FilePath) : IO (Except String Unit) := do
  let out <- runExternalTool tc.optPath #["-passes=verify", "-disable-output", llPath.toString]
  if out.exitCode == 0 then
    return .ok ()
  else
    return .error s!"opt verify failed (exit {out.exitCode}):\n{out.stderr}"

/-- True when running on macOS (Darwin). -/
def hostIsMacOS : Bool := System.Platform.isOSX

/-- Discover the active macOS SDK path via `xcrun --show-sdk-path` so Homebrew `clang`
    can compile Objective-C `.m` files and link Apple frameworks (`Cocoa`, `Metal`, etc.). -/
def resolveMacOsSdkPath : IO (Option String) := do
  if !hostIsMacOS then
    return none
  let xcrunCmd <-
    if (<- isUsableToolFile "/usr/bin/xcrun") then pure "/usr/bin/xcrun"
    else pure "xcrun"
  try
    let out <- runExternalTool xcrunCmd #["--show-sdk-path"]
    if out.exitCode == 0 then
      let trimmed := out.stdout.trimAscii.toString
      if trimmed.isEmpty then return none else return some trimmed
    else
      return none
  catch _ =>
    return none

/-- Compile textual LLVM IR together with optional C/Objective-C runtime and shim sources via `clang`. -/
def compileLlvmIr (tc : Toolchain) (llPath : System.FilePath)
    (cSources : List System.FilePath) (outBin : System.FilePath)
    (extraFlags : Array String := #["-O2"])
    (cFlags : Array String := #[])
    (linkFlags : Array String := #[]) : IO (Except String Unit) := do
  let hasIsysroot := extraFlags.any (· == "-isysroot") || cFlags.any (· == "-isysroot")
  let needsMacSdk :=
    hostIsMacOS && !hasIsysroot &&
    (cSources.any (fun p => p.extension == some "m" || p.extension == some "mm") ||
     linkFlags.any (· == "-framework") ||
     cFlags.any (· == "-framework"))
  let sdkFlags : Array String <-
    if needsMacSdk then
      match <- resolveMacOsSdkPath with
      | some sdk => pure #["-isysroot", sdk]
      | none => pure #[]
    else
      pure #[]
  let args : Array String :=
    extraFlags
    ++ sdkFlags
    ++ cFlags
    ++ #["-pthread", "-lm", "-Wno-override-module", llPath.toString]
    ++ (cSources.map (·.toString)).toArray
    ++ linkFlags
    ++ #["-o", outBin.toString]
  let out <- runExternalTool tc.clangPath args
  if out.exitCode == 0 then
    return .ok ()
  else
    return .error s!"clang failed (exit {out.exitCode}):\n{out.stderr}"

end Xylem.Shell
