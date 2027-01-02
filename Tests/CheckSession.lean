import Xylem.Shell.CheckSession

namespace Xylem.Tests
open Xylem.Core

def testCheckSession : IO Unit := do
  let sp := Span.point {offset := 0, line := 1, col := 1}
  if TExpr.floatLit 0 sp == TExpr.floatLit (-0.0) sp ||
      TExpr.float32Lit 0 sp == TExpr.float32Lit (-0.0) sp ||
      HolTerm.floatLit "0" 0 == HolTerm.floatLit "0" (-0.0) then
    throw <| IO.userError "cache keys must preserve float bits even with equal literal text"
  let proc ← IO.Process.output {cmd := "python3", args := #["Tests/CheckSession.py"]}
  unless proc.exitCode == 0 do throw <| IO.userError (proc.stdout ++ proc.stderr)
  IO.print proc.stdout

end Xylem.Tests
