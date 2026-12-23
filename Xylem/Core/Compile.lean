import Xylem.Core.Parser
import Xylem.Core.ModuleGraph
import Xylem.Core.TypeCheck
import Xylem.Core.Ownership
import Xylem.Core.Lower
import Xylem.Core.DropReuse
import Xylem.Core.Eval

namespace Xylem.Core

/-!
Pure Layer 1 end-to-end multi-module frontend + ownership/lifetime + lowering + drop pipeline:
`sources → parse → 4-layer DAG sort → HM typecheck/exhaustiveness → ownership/lifetimes/linearity
         → whole-program monomorphization & ANF lowering → deterministic drop insertion`.
-/

structure CompileError where
  file : String := "<input>"
  span : Span
  message : String
  deriving Repr, BEq

/-- Compile a set of `(fileName, sourceText)` modules into a single monomorphic `CoreProgram`
    with deterministic drops inserted. The entry module is the module defining `main` (or the last
    module in topological order if compiling libraries). -/
def compileModulesToCore (sources : List (String × String)) : Except CompileError CoreProgram := do
  -- 1. Parse all files
  let mut parsed : List (String × Module) := []
  for (file, src) in sources do
    match parse src with
    | .ok m => parsed := parsed ++ [(file, m)]
    | .error e => throw { file := file, span := e.span, message := e.message }

  -- 2. Validate 4-layer import DAG, acyclicity, & per-layer constructs (`partial`, `foreign`)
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

  -- 3. Typecheck + exhaustiveness + ownership/lifetime/linearity in topological order
  let mut ifaces : List ModuleInterface := []
  let mut tmods : List TModule := []
  let mut entryTMod? : Option TModule := none
  for (file, m) in sorted do
    let isEntry := m.name == entryModName
    let (tm, iface) <-
      match typeCheckModuleWithImports file m isEntry ifaces with
      | .ok pair => pure pair
      | .error e => throw { file := e.file, span := e.span, message := e.message }
    match checkModuleOwnership tm with
    | .ok () => pure ()
    | .error e => throw { file := e.file, span := e.span, message := e.message }
    ifaces := ifaces ++ [iface]
    if isEntry then
      entryTMod? := some tm
    else
      tmods := tmods ++ [tm]

  let orderedTMods :=
    match entryTMod? with
    | some em => tmods ++ [em]
    | none => tmods

  -- 4. Whole-program monomorphization + ANF lowering + in-place reuse
  let rawProg <-
    match lowerModules orderedTMods with
    | .ok p => pure p
    | .error e => throw { file := "<lowering>", span := e.span, message := e.message }

  -- 5. Deterministic scope/branch-exit affine drop insertion
  return insertProgramDrops rawProg

def compileToCore (source : String) : Except CompileError CoreProgram :=
  compileModulesToCore [("<input>", source)]

end Xylem.Core
