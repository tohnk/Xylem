import Xylem.Core.Parser
import Xylem.Core.ModuleGraph
import Xylem.Core.TypeCheck
import Xylem.Core.Ownership
import Xylem.Core.Totality
import Xylem.Core.HolExport
import Xylem.Core.Isar
import Xylem.Core.Lower
import Xylem.Core.DropReuse
import Xylem.Core.Eval

namespace Xylem.Core

/-!
Pure Layer 1 end-to-end multi-module frontend + ownership/lifetime + totality + HOL/Isar verification
+ lowering + drop pipeline:
`sources → parse → 4-layer DAG sort → HM typecheck/exhaustiveness → ownership/lifetimes/linearity
         → unconditional totality check → (optional HOL export / Isar LCF verification)
         → whole-program monomorphization & ANF lowering → deterministic drop insertion`.
-/

structure CompileError where
  file : String := "<input>"
  span : Span
  message : String
  deriving Repr, BEq

/-- Parse, 4-layer validate, typecheck, ownership-check, and totality-check a set of
    `(fileName, sourceText)` modules, returning them in topological order with the entry module last. -/
def typeCheckModules (sources : List (String × String)) : Except CompileError (List TModule) := do
  -- 1. Parse all files
  let parsed <-
    sources.foldlM (fun (acc : List (String × Module)) (item : String × String) =>
      let (file, src) := item
      match parse src with
      | .ok m => .ok (acc ++ [(file, m)])
      | .error e => .error { file := file, span := e.span, message := e.message }) []

  -- 2. Validate 4-layer import DAG, acyclicity, & per-layer constructs (`partial`, `foreign`, `decreases`)
  let sorted <-
    match validateAndSortModules parsed with
    | .ok s => pure s
    | .error e => throw { file := e.file, span := e.span, message := e.message }

  -- Identify entry module (prefer module defining `main`, else last module in topological order)
  let hasMainFn (m : Module) : Bool :=
    m.decls.any fun d => match d with | .fn f => f.name == "main" | _ => false
  let entryModName :=
    match sorted.find? (fun (_, m) => hasMainFn m) with
    | some (_, m) => m.name
    | none => match sorted.getLast? with | some (_, m) => m.name | none => ""

  -- 3. Typecheck + exhaustiveness + ownership/lifetime/linearity + unconditional totality
  let (_, tmods, entryTMod?) <-
    sorted.foldlM
      (fun (acc : List ModuleInterface × List TModule × Option TModule) (item : String × Module) =>
        let (ifaces, tms, entry?) := acc
        let (file, m) := item
        let isEntry := m.name == entryModName
        match typeCheckModuleWithImports file m isEntry ifaces with
        | .error e => .error { file := e.file, span := e.span, message := e.message }
        | .ok (tm, iface) =>
          match checkModuleOwnership tm with
          | .error e => .error { file := e.file, span := e.span, message := e.message }
          | .ok () =>
            match checkModuleTotality tm with
            | .error e => .error { file := e.file, span := e.span, message := e.message }
            | .ok () =>
              if isEntry then .ok (ifaces ++ [iface], tms, some tm)
              else .ok (ifaces ++ [iface], tms ++ [tm], entry?))
      ([], [], none)

  return match entryTMod? with
    | some em => tmods ++ [em]
    | none => tmods

/-- Compile a set of `(fileName, sourceText)` modules into a single monomorphic `CoreProgram`
    with deterministic drops inserted. The entry module is the module defining `main` (or the last
    module in topological order if compiling libraries). -/
def compileModulesToCore (sources : List (String × String)) : Except CompileError CoreProgram := do
  let orderedTMods <- typeCheckModules sources

  -- 4. Whole-program monomorphization + ANF lowering + in-place reuse
  let rawProg <-
    match lowerModules orderedTMods with
    | .ok p => pure p
    | .error e => throw { file := "<lowering>", span := e.span, message := e.message }

  -- 5. Deterministic scope/branch-exit affine drop insertion
  return insertProgramDrops rawProg

def compileToCore (source : String) : Except CompileError CoreProgram :=
  compileModulesToCore [("<input>", source)]

/-- Export the target (last / entry) module of `sources` to its HOL theory + automatic VCs. -/
def exportModulesToHol (sources : List (String × String)) : Except CompileError HolModuleExport := do
  let orderedTMods <- typeCheckModules sources
  match orderedTMods.getLast? with
  | none =>
    throw { file := "<input>", span := Span.point { offset := 0, line := 1, col := 1 }, message := "no modules to export to HOL" }
  | some tm =>
    match exportModuleToHol tm [] with
    | .ok exp => return exp
    | .error msg =>
      throw { file := tm.file, span := Span.point { offset := 0, line := 1, col := 1 }, message := msg }

private def extractProofHeaderName (proofSrc : String) : Option String :=
  let lines := proofSrc.splitOn "\n"
  lines.findSome? fun ln =>
    let trimmed := ln.trimAscii.toString
    if trimmed.isEmpty || trimmed.startsWith "--" then none
    else
      match (trimmed.splitOn " ").filter (fun s => !s.isEmpty) with
      | "proof" :: modName :: _ => some modName
      | _ => none

/-- Full Layer 1 (`core`) / optional Layer 2 (`pure`) formal verification pipeline:
    parse → 4-layer DAG → typecheck → ownership → totality → LCF HOL / Isar proof check. -/
def verifyModulesWithProof (sources : List (String × String)) (proofFile : String) (proofSrc : String) :
    Except String VerifiedModuleReport := do
  let orderedTMods <-
    match typeCheckModules sources with
    | .ok tms => .ok tms
    | .error e =>
      .error s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}"
  let targetMod? :=
    match extractProofHeaderName proofSrc with
    | some hdrName =>
      match orderedTMods.find? (fun tm => tm.name == hdrName) with
      | some tm => some tm
      | none => orderedTMods.getLast?
    | none => orderedTMods.getLast?
  match targetMod? with
  | none => .error "no modules to verify"
  | some tm =>
    match verifyModuleWithProof tm proofFile proofSrc with
    | .ok rep => .ok rep
    | .error e => .error s!"{e.file}:{e.line}:1: error: {e.message}"

end Xylem.Core
