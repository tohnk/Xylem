import Xylem.Core.Span
import Xylem.Core.Layer
import Xylem.Pure.Diag
import Xylem.Pure.LlvmSmoke
import Xylem.Shell.Toolchain

open Xylem.Core
open Xylem.Pure
open Xylem.Shell

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL: {label}"

private def testSpanAndLayer : IO Unit := do
  let p1 : Pos := { offset := 0, line := 1, col := 1 }
  let p2 : Pos := { offset := 10, line := 1, col := 11 }
  let s1 := Span.point p1
  let s2 := Span.point p2
  let merged := Span.merge s1 s2
  expect "span merge start" (merged.startPos == p1)
  expect "span merge end" (merged.endPos == p2)
  expect "core imports core" (Layer.canImport .core .core)
  expect "core forbids pure" (!(Layer.canImport .core .pure))
  expect "pure imports core" (Layer.canImport .pure .core)
  expect "pure forbids shell" (!(Layer.canImport .pure .shell))
  expect "shell imports ffi" (Layer.canImport .shell .ffi)
  expect "ffi forbids core" (!(Layer.canImport .ffi .core))
  expect "ffi forbids ffi" (!(Layer.canImport .ffi .ffi))
  let d : Diag := { severity := .error, file := "demo.xy", span := merged, message := "boom" }
  expect "diag format" (d.format == "demo.xy:1:1: error: boom")

private def testLlvmSmokePipeline : IO Unit := do
  let tc <- match <- discoverToolchain with
    | .ok tc => pure tc
    | .error err => throw <| IO.userError s!"toolchain discovery failed: {err}"

  let outDir : System.FilePath := "out/m0_smoke"
  IO.FS.createDirAll outDir
  let llPath := outDir / "smoke.ll"
  let binPath := outDir / "smoke_bin"
  let rtPath : System.FilePath := "runtime/xylem_rt.c"

  IO.FS.writeFile llPath (emitSmokeModule 42)
  match <- verifyLlvmIr tc llPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError err

  match <- compileLlvmIr tc llPath [rtPath] binPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError err

  let runOut <- IO.Process.output { cmd := binPath.toString, args := #[] }
  expect s!"smoke binary exit code 42 (got {runOut.exitCode})" (runOut.exitCode == 42)

def main : IO UInt32 := do
  testSpanAndLayer
  testLlvmSmokePipeline
  IO.println "All Milestone 0 tests passed."
  return 0
