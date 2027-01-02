import Xylem.Shell.Cli

namespace Xylem.Tests
open Xylem.Core

open Xylem.Shell

deriving instance BEq for VerifiedModuleReport

/-- Compare to verification with *no* theorem projection, not just to a cold
    session that shares the projection. Include intermediate reports, actual
    theorem conclusions, contracts and each library's two trap verdicts. -/
private def compareEnvironments (root : System.FilePath) : IO (Nat × Nat) := do
  let cfg ← IO.ofExcept (← loadProjectGraph root)
  let some entry := cfg.entryPath? | throw <| IO.userError s!"no entry: {root}"
  let sources ← IO.ofExcept (← resolveImportedSources [(entry.toString, ← IO.FS.readFile entry)]
    (some root) cfg.searchDirs)
  let ps := indexProofs (← discoverSiblingProofs sources)
  let tms ← IO.ofExcept ((typeCheckModules sources).mapError (·.message))
  let judged := libraryModulesToJudge [] tms
  let mut ifaces := []
  let mut skipped := 0
  for tm in tms do
    let policy := modulePolicy ps cfg.noTrapsInCore [] judged tm
    let (report, iface) ← IO.ofExcept ((verifySelected policy ifaces tm).mapError VerifyError.render)
    let (actual, selected) ← IO.ofExcept ((verifyWithPolicy policy ifaces tm).mapError VerifyError.render)
    unless actual == report && selected == iface do
      throw <| IO.userError s!"{root}/{tm.name}: verification changed under theorem selection"
    let use := policy.theoremUse tm
    for i in ifaces do skipped := skipped + (i.theorems.length - (use.select i).theorems.length)
    ifaces := ifaces ++ [iface]
  return (tms.length, skipped)

private def checkExamples : IO Unit := do
  let mut modules := 0
  let mut skipped := 0
  for dir in ← (System.FilePath.mk "examples").readDir do
    if ← (dir.path / "xylem.toml").pathExists then
      let (count, omitted) ← compareEnvironments dir.path
      modules := modules + count
      skipped := skipped + omitted
  unless skipped > 0 do throw <| IO.userError "theorem selection removed nothing"
  IO.println s!"{modules} module checks matched full proof environments ({skipped} upstream theorem entries omitted)"

def testCheckSession : IO Unit := do
  let sp := Span.point {offset := 0, line := 1, col := 1}
  if TExpr.floatLit 0 sp == TExpr.floatLit (-0.0) sp ||
      TExpr.float32Lit 0 sp == TExpr.float32Lit (-0.0) sp ||
      HolTerm.floatLit "0" 0 == HolTerm.floatLit "0" (-0.0) then
    throw <| IO.userError "cache keys must preserve float bits even with equal literal text"
  let proc ← IO.Process.output {cmd := "python3", args := #["Tests/CheckSession.py"]}
  unless proc.exitCode == 0 do throw <| IO.userError (proc.stdout ++ proc.stderr)
  IO.print proc.stdout
  checkExamples

end Xylem.Tests
