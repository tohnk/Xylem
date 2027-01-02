import Xylem.Shell.Cli

namespace Xylem.Tests
open Xylem.Core

open Xylem.Shell

deriving instance BEq for VerifiedModuleReport

/-- Compare to verification with *no* proof projection, not just to a cold
    session that shares the projection. Include intermediate reports, actual
    theorem conclusions, contracts and each library's two trap verdicts. -/
private def compareEnvironments (root : System.FilePath) : IO (Nat × Nat × Nat × Nat) := do
  let cfg ← IO.ofExcept (← loadProjectGraph root)
  let some entry := cfg.entryPath? | throw <| IO.userError s!"no entry: {root}"
  let sources ← IO.ofExcept (← resolveImportedSources [(entry.toString, ← IO.FS.readFile entry)]
    (some root) cfg.searchDirs)
  let ps := indexProofs (← discoverSiblingProofs sources)
  let tms ← IO.ofExcept ((typeCheckModules sources).mapError (·.message))
  let judged := libraryModulesToJudge [] tms
  let mut ifaces := []
  let mut skipped := 0
  let mut defs := 0
  let mut stubs := 0
  for tm in tms do
    let policy := modulePolicy ps cfg.noTrapsInCore [] judged tm
    let (report, iface) ← IO.ofExcept ((verifySelected policy ifaces tm).mapError VerifyError.render)
    let (actual, selected) ← IO.ofExcept ((verifyWithPolicy policy ifaces tm).mapError VerifyError.render)
    unless actual == report && selected == iface do
      throw <| IO.userError s!"{root}/{tm.name}: verification changed under proof selection"
    let use := policy.proofUse tm
    for i in ifaces do
      let selected := use.select i
      skipped := skipped + (i.theorems.length - selected.theorems.length)
      defs := defs + (i.exposedDefs.length - selected.exposedDefs.length)
      stubs := stubs + (i.opaqueSigStubs.length - selected.opaqueSigStubs.length)
    ifaces := ifaces ++ [iface]
  return (tms.length, skipped, defs, stubs)

private def checkExamples : IO Unit := do
  let mut modules := 0
  let mut skipped := 0
  let mut defs := 0
  let mut stubs := 0
  for dir in ← (System.FilePath.mk "examples").readDir do
    if ← (dir.path / "xylem.toml").pathExists then
      let (count, omitted, bodies, signatures) ← compareEnvironments dir.path
      modules := modules + count
      skipped := skipped + omitted
      defs := defs + bodies
      stubs := stubs + signatures
  unless skipped > 0 && defs > 0 && stubs > 0 do throw <| IO.userError "proof selection removed nothing"
  IO.println s!"{modules} module checks matched full proof environments ({skipped} theorem, {defs} equation and {stubs} opaque entries omitted)"

/-- Ordinary and strict mode must see the same definition on either
    side of a projection, even when proof parsing is about to fail. -/
private def checkSelection : IO Unit := do
  let source := "proof M\ntheorem t : P.Q.r.inner.x = P.Q.r.inner.x by simp [P.Q.op]\n-- P.Q.other\n"
  let refs := proofReferences (some source)
  unless refs.isSome && (proofReferences (some "proof M\ntheorem #")).isNone do
    throw <| IO.userError "proof lexer lookup fallback changed"
  for auto in [true, false] do
    let use : ProofUse := ⟨refs, auto⟩
    unless use.readsDef "P.Q.r" && use.readsDef "P.Q.r.inner" && use.readsDef "P.Q.op" &&
        !use.readsDef "P.Q.o" && !use.readsDef "P.Q.other" &&
        (use.readsDef "Vec2.scale" == auto) && (ProofUse.mk none auto).readsDef "P.Q.other" do
      throw <| IO.userError "definition lookup lost a name or crossed an identifier boundary"

/-- A cold check alone is not a reference for failures: it also uses selection.
    Compare the two actual verifier paths on the same typed client. -/
private def compareClients : IO Unit := do
  let src := r#"core module A.B exposing (value, point, Cell(..), hiddenValue)
record Cell = { n : Int }
point : Cell
point = Cell { n = 42 }
value : Int
value = 42
secret : Int
secret = 7
hiddenValue : Int
hiddenValue = secret
"#
  let main := "core module Main exposing (main)\nimport A.B\nmain : Int\nmain = B.value\n"
  let some [lib, client] := (typeCheckModules [("A/B.xy", src), ("Main.xy", main)]).toOption
    | throw <| IO.userError "expected a typed two-module client"
  let cases := [(true, "main = 42 by simp [main, A.B.value]"),
                (true, "main = 42 by grind [main, A.B.answer]"),
                (true, "A.B.point.n = A.B.point.n by refl"),
                (true, "A.B.hiddenValue = A.B.hiddenValue by refl"),
                (false, "main = 0 by simp [main, A.B.value]"),
                (false, "A.B.hiddenValue = 7 by simp [A.B.hiddenValue]"),
                (false, "A.B.point.typo = 42 by refl"),
                (false, "main = 42 by exact A.B.missing"),
                (false, "A.B.value = 42 by #")]
  for strict in [false, true] do
    let policy : ModulePolicy := ⟨(some "B.hol", some "proof A.B\ntheorem answer : value = 42 by simp [value]\n"), strict, false, false⟩
    let (_, iface) ← IO.ofExcept ((verifySelected policy [] lib).mapError VerifyError.render)
    for (ok, goal) in cases do
      let p := {policy with proof := (some "Main.hol", some ("proof Main\ntheorem test : " ++ goal ++ "\n"))}
      match verifySelected p [iface] client, verifyWithPolicy p [iface] client with
      | .ok a, .ok b => if ok && a == b then continue
      | .error a, .error b => if !ok && a.render == b.render then continue
      | _, _ => pure ()
      throw <| IO.userError s!"unexpected or different result under selection: {goal} (strict={strict})"
  IO.println s!"{cases.length * 2} client checks matched full environments, including failures"

def testCheckSession : IO Unit := do
  checkSelection
  compareClients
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
