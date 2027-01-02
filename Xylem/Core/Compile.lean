import Xylem.Core.Parser
import Xylem.Core.ModuleGraph
import Xylem.Core.TypeCheck
import Xylem.Core.Prelude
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
      match parseModule src with
      | .ok m => .ok (acc ++ [(file, m)])
      | .error e => .error { file := file, span := e.span, message := e.message }) []

  -- 2. Validate 4-layer import DAG, acyclicity, & per-layer constructs (`partial`, `foreign`, `decreases`)
  let sorted <-
    match validateAndSortModules parsed with
    | .ok s => pure s
    | .error e => throw { file := e.file, span := e.span, message := e.message }

  -- Identify entry module (prefer `XylemTestRunner` when present so test harnesses can import
  -- modules that define `main`; otherwise reject duplicate `main` across modules).
  let hasMainFn (m : Module) : Bool :=
    m.decls.any fun d => match d with | .fn f => f.name == "main" | _ => false
  let hasTestRunner := sorted.any fun (_, m) => m.name == "XylemTestRunner"
  let mainMods := sorted.filter (fun (_, m) => hasMainFn m)
  if !hasTestRunner && mainMods.length > 1 then
    match mainMods with
    | (_, m1) :: (f2, m2) :: _ =>
      throw { file := f2, span := m2.span, message := s!"duplicate `main` entry point defined in both `{m1.name}` and `{m2.name}`" }
    | _ => pure ()
  let entryModName :=
    if hasTestRunner then "XylemTestRunner"
    else
      match mainMods with
      | (_, m) :: _ => m.name
      | [] => match sorted.getLast? with | some (_, m) => m.name | none => ""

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

/-- Check the actual ANF after drop hoisting. A loop self call is legal only on a
    return edge; in particular never as the RHS of a let with a pending destructor. -/
private def loopEdgesTail (fuel : Nat) (self : String) (tail : Bool) (e : CoreExpr) : Bool :=
  match fuel with
  | 0 => false
  | n+1 =>
    let go := loopEdgesTail n self tail
    match e with
    | .callDirect name .. => name != self || tail
    | .letVal _ _ rhs body => loopEdgesTail n self false rhs && go body
    | .caseBool _ yes no _ => go yes && go no
    | .caseInt _ bs other _ => bs.all (go ·.2) && go other
    | _ => true

/-- Lower the same checked modules that were used for project verification. -/
def lowerCheckedModules (orderedTMods : List TModule) : Except CompileError CoreProgram := do
  -- 4. Whole-program monomorphization + ANF lowering + in-place reuse
  let rawProg <-
    match lowerModules orderedTMods with
    | .ok p => pure p
    | .error e => throw { file := e.file, span := e.span, message := e.message }

  -- 5. Fail-closed deterministic affine drop insertion + early / pre-tail-call drop hoisting
  match insertProgramDropsChecked rawProg with
  | .ok p =>
    let result := hoistEarlyDropsProgram p
    for f in result.functions do
      if isLoopInstance f.name && !loopEdgesTail (coreExprDepth f.body + 1) f.name true f.body then
        let base := (f.name.splitOn "$$").headD f.name
        let src := orderedTMods.findSome? fun m => (m.functions.find? (·.name == base)).map (m.file, ·.span)
        let (file, span) := src.getD ("<loop>", Span.point {offset := 0, line := 1, col := 1})
        throw { file, span, message := "`recur` would leave a drop or cleanup after the call; transfer the owner or finish cleanup before continuing" }
    return result
  | .error msg => throw { file := "<drop-reuse>", span := Span.point { offset := 0, line := 1, col := 1 }, message := msg }

/-- Compile a set of `(fileName, sourceText)` modules into a single monomorphic `CoreProgram`
    with deterministic drops inserted. The entry module is the module defining `main` (or the last
    module in topological order if compiling libraries). -/
def compileModulesToCore (sources : List (String × String)) : Except CompileError CoreProgram :=
  typeCheckModules sources >>= lowerCheckedModules

def compileToCore (source : String) : Except CompileError CoreProgram :=
  compileModulesToCore [("<input>", source)]

/-- Export the target (last / entry) module of `sources` to its HOL theory + automatic VCs.
    Fails closed if non-target upstream Layer 1 `core` modules would have their mandatory VCs
    silently omitted (`SEAM-S1-2`). -/
def exportModulesToHol (sources : List (String × String)) : Except CompileError HolModuleExport := do
  let orderedTMods <- typeCheckModules sources
  match orderedTMods.getLast? with
  | none =>
    throw { file := "<input>", span := Span.point { offset := 0, line := 1, col := 1 }, message := "no modules to export to HOL" }
  | some tm =>
    let upstreamCore := orderedTMods.dropLast.filter (fun m => m.layer == .core)
    if !upstreamCore.isEmpty then
      let names := String.intercalate ", " (upstreamCore.map (·.name))
      throw { file := tm.file, span := Span.point { offset := 0, line := 1, col := 1 }
            , message := s!"HOL export: multi-module export cannot silently omit upstream Layer 1 `core` module(s) ({names}); export each `core` module explicitly" }
    match exportModuleToHol tm [] with
    | .ok exp => return exp
    | .error msg =>
      throw { file := tm.file, span := Span.point { offset := 0, line := 1, col := 1 }, message := msg }

def stripProofComments (src : String) : String :=
  let rec go (fuel : Nat) (depth : Nat) (inStr : Bool) (cs : List Char) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      match cs with
      | [] => acc.reverse
      | '\\' :: c :: rest =>
        if depth == 0 && inStr then go fuel' 0 true rest (c :: '\\' :: acc)
        else if depth == 0 then go fuel' 0 false (c :: rest) ('\\' :: acc)
        else go fuel' depth false (c :: rest) acc
      | '"' :: rest =>
        if depth == 0 then go fuel' 0 (!inStr) rest ('"' :: acc)
        else go fuel' depth false rest acc
      | '{' :: '-' :: rest =>
        if !inStr then go fuel' (depth + 1) false rest acc
        else go fuel' 0 true ('-' :: rest) ('{' :: acc)
      | '-' :: '}' :: rest =>
        if !inStr && depth > 0 then
          -- Emit a separating space on block-comment close so `proof{-c-}Math` never glues tokens (`C2-S1-7`)!
          let acc' := if depth == 1 then ' ' :: acc else acc
          go fuel' (depth - 1) false rest acc'
        else if depth == 0 then go fuel' 0 inStr ('}' :: rest) ('-' :: acc)
        else go fuel' depth false ('}' :: rest) acc
      | '-' :: '-' :: rest =>
        if depth == 0 && !inStr then
          let rec skipLine : List Char -> List Char
            | [] => []
            | '\n' :: r => '\n' :: r
            | _ :: r => skipLine r
          go fuel' 0 false (skipLine rest) (' ' :: acc)
        else if depth == 0 then go fuel' 0 true ('-' :: rest) ('-' :: acc)
        else go fuel' depth false rest acc
      | c :: rest =>
        if depth == 0 then go fuel' 0 inStr rest (c :: acc)
        else go fuel' depth false rest (if c == '\n' then '\n' :: acc else acc)
  let cs := src.toList
  String.ofList (go (cs.length + 1) 0 false cs [])

private def splitAsciiWhitespace (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc'
      else
        go rest (c :: cur) acc
  go s.toList [] []

def extractProofHeaderName (proofSrc : String) : Option String :=
  let cleaned := stripProofComments proofSrc
  match splitAsciiWhitespace cleaned with
  | "proof" :: modName :: _ => some modName
  | _ => none

/-- Full Layer 1 (`core`) / optional Layer 2 (`format`) single-module formal verification pipeline:
    parse → 4-layer DAG → typecheck → ownership → totality → LCF HOL / Isar proof check. -/
def verifyModulesWithProof (sources : List (String × String)) (proofFile : String) (proofSrc : String)
    (noTrapsInCore : Bool := true) :
    Except String VerifiedModuleReport := do
  let orderedTMods <-
    match typeCheckModules sources with
    | .ok tms => .ok tms
    | .error e =>
      .error s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}"
  let targetMod <-
    match extractProofHeaderName proofSrc with
    | some hdrName =>
      match orderedTMods.find? (fun tm => tm.name == hdrName) with
      | some tm => .ok tm
      | none =>
        match orderedTMods with
        | [single] => .ok single -- lets `verifyModuleWithProof` emit exact single-module mismatch message
        | [] => .error "no modules to verify"
        | _ => .error s!"{proofFile}:1:1: error: proof module header `{hdrName}` does not match any input Xylem module"
    | none =>
      match orderedTMods.getLast? with
      | some tm => .ok tm
      | none => .error "no modules to verify"
  match verifyModuleWithProof targetMod proofFile proofSrc noTrapsInCore with
  | .ok rep => .ok rep
  | .error e => .error e.render

/-- A library module, as opposed to one of the files being verified. -/
def isLibraryModule (explicitFiles : List String) (tm : TModule) : Bool :=
  tm.name.startsWith "Std." && !explicitFiles.contains tm.file

/-- Library modules that the project's own `core` modules reach, directly or through other library
    modules. `no_traps_in_core` judges the functions of these. `tms` lists dependencies first. -/
def libraryModulesToJudge (explicitFiles : List String) (tms : List TModule) : List String :=
  tms.reverse.foldl (fun reached tm =>
    if tm.layer == .core && (!isLibraryModule explicitFiles tm || reached.contains tm.name) then
      reached ++ ((tms.filter fun dep =>
        dep.layer == .core && dep.name != tm.name && isLibraryModule explicitFiles dep && !reached.contains dep.name &&
          tm.functions.any (fun f => (f.firstMention? (dep.functions.map (·.name))).isSome)).map (·.name))
    else reached) []

/-- The proof file for `tm`: the one next to its source, or one whose header names it. -/
def proofFor? (proofs : List (String × String × String)) (tm : TModule) : Option String × Option String :=
  let found? : Option (String × String) :=
    match proofs.find? (fun (xyFp, _, _) => xyFp == tm.file) with
    | some (_, pf, psrc) => some (pf, psrc)
    | none =>
      proofs.findSome? fun (_, pf, psrc) =>
        match extractProofHeaderName psrc with
        | some hdr => if hdr == tm.name then some (pf, psrc) else none
        | none => none
  (found?.map Prod.fst, found?.map Prod.snd)

/-- Resolve proof headers once, rather than scanning the entire contents of every proof
    for *each* module with no sibling file. Sibling priority and first-match order matter. -/
structure ProjectProofs where
  siblings : List (String × String × String)
  headers : List (String × String × String)

def indexProofs (proofs : List (String × String × String)) : ProjectProofs :=
  ⟨proofs, proofs.filterMap fun (_, pf, src) => (extractProofHeaderName src).map (·, pf, src)⟩

def ProjectProofs.resolve (ps : ProjectProofs) (tm : TModule) : Option String × Option String :=
  let found := (ps.siblings.lookup tm.file).orElse fun _ => ps.headers.lookup tm.name
  (found.map Prod.fst, found.map Prod.snd)

/-- All per-module verification inputs apart from the typed tree and the ordered upstream
    interfaces. In particular, a change in a *later* caller can change `judgeLibrary`. -/
structure ModulePolicy where
  proof : Option String × Option String
  strict : Bool
  library : Bool
  judgeLibrary : Bool
  deriving BEq

def modulePolicy (ps : ProjectProofs) (strict : Bool) (files judged : List String) (tm : TModule) : ModulePolicy :=
  ⟨ps.resolve tm, strict, isLibraryModule files tm, judged.contains tm.name⟩

/-- Analyze *all* functions before projecting to the interface. Private callees can
    block public callers, but their own verdicts are not imported functions. -/
def TrapStatus.forExports (st : TrapStatus) (names : List String) : TrapStatus :=
  { proven := st.proven.filter names.contains
    survivesAny := st.survivesAny.filter names.contains
    unproven := st.unproven.filter (fun (n, _) => names.contains n) }

/-- Imported proof lookups during checking. Search
    for new proofs (`hammer`) still gets the full unfiltered context. -/
structure ProofUse where
  explicit : Option (List String)
  automatic : Bool

def ModulePolicy.judgesTraps (p : ModulePolicy) (tm : TModule) : Bool :=
  p.strict && tm.layer == .core && (!p.library || p.judgeLibrary)

def ModulePolicy.proofUse (p : ModulePolicy) (tm : TModule) : ProofUse :=
  ⟨proofReferences p.proof.2, p.judgesTraps tm⟩

def ProofUse.keep (use : ProofUse) (item : String × Thm) : Bool :=
  use.explicit.all (·.contains item.1) || (use.automatic && (HolSteps.rangeTrigger? item.2).isSome)

/-- Isar looks up definitions and opaque signatures by literal identifier,
    including every candidate for the base of a field projection (`A.r.x`).
    Tactics unfold only named premises. The automatic pass can additionally
    unfold built-in vector operations; these are installed locally, but
    conservatively preserve those names too. Lexer failure means keep all. -/
def ProofUse.readsDef (use : ProofUse) (n : String) : Bool :=
  use.explicit.all (fun ids => ids.any fun id => id == n || id.startsWith (n ++ ".")) ||
    (use.automatic && HolSteps.rangeDefinition n)

/-- Always keep the executable checks' inputs: exported canonical names,
    contracts, container identities and both trap verdicts. A call itself
    does not inspect an imported equation. Never edit or normalize binders
    in a retained definition. Preserve order and opacity for both lookups. -/
def ProofUse.select (use : ProofUse) (i : VerifiedInterface) : VerifiedInterface :=
  { i with theorems := i.theorems.filter use.keep
           exposedDefs := i.exposedDefs.filter fun d => use.readsDef d.name
           opaqueSigStubs := i.opaqueSigStubs.filter fun d => use.readsDef d.name }

/-- Strict project modules must prove every trap check. Only judge a library's functions
    when reachable, keeping callback and ordinary trap checks distinct. -/
def verifySelected (policy : ModulePolicy) (ifaces : List VerifiedInterface) (tm : TModule) :
    Except VerifyError (VerifiedModuleReport × VerifiedInterface) := do
  let (pf?, psrc?) := policy.proof
  let mustProve := policy.strict && !policy.library
  let (rep, iface) <- verifyModuleWithInterface tm pf? psrc? mustProve ifaces mustProve mustProve
  let trapStatus? :=
    if policy.judgesTraps tm then
      some ((analyzeTrapSafety tm pf? psrc? ifaces (verified := !policy.library)).forExports iface.exportedFns)
    else none
  return (rep, { iface with trapStatus? := trapStatus? })

/-- Session checks and cold checks have exactly the same inputs. This is
    deliberately not a restriction to imports of the executable module. -/
def verifyWithPolicy (policy : ModulePolicy) (ifaces : List VerifiedInterface) (tm : TModule) :
    Except VerifyError (VerifiedModuleReport × VerifiedInterface) :=
  verifySelected policy (ifaces.map (policy.proofUse tm).select) tm

def verifyProjectModule (proofs : List (String × String × String)) (noTrapsInCore : Bool)
    (explicitFiles judged : List String) (ifaces : List VerifiedInterface) (tm : TModule) :
    Except VerifyError (VerifiedModuleReport × VerifiedInterface) :=
  verifyWithPolicy ⟨proofFor? proofs tm, noTrapsInCore, isLibraryModule explicitFiles tm,
    judged.contains tm.name⟩ ifaces tm

/-- Shared by standalone verification and compilation. The input is the checked module DAG,
    not a second parse/typecheck of the source files. -/
def verifyTypedProject (orderedTMods : List TModule) (proofs : List (String × String × String))
    (noTrapsInCore : Bool) (explicitFiles : List String) : Except String (List VerifiedModuleReport) := do
  let judged := if noTrapsInCore then libraryModulesToJudge explicitFiles orderedTMods else []
  let ps := indexProofs proofs
  let (reports, _) <-
    orderedTMods.foldlM
      (fun (acc : List VerifiedModuleReport × List VerifiedInterface) tm =>
        let (reps, ifaces) := acc
        match verifyWithPolicy (modulePolicy ps noTrapsInCore explicitFiles judged tm) ifaces tm with
        | .error e => .error e.render
        | .ok (rep, iface) => .ok (reps ++ [rep], ifaces ++ [iface]))
      ([], [])
  return reports

/-- Bottom-up multi-module project verification across the full topological DAG (Stage 8, SPEC.md Section 7):
    - `proofs` maps each `.xy` source file path (or module name via header) to `(proofFilePath, proofSrc)`.
    - Verifies every module in topological order, threading `VerifiedInterface`s bottom-up.
    - Respects `noTrapsInCore` (`false`: zero auto trap VCs; `true`: exhaustive `core` trap VCs with
      automatic LCF kernel proving of routine obligations, failing on unproven trap sites).
    - Enforces strict `requires` boundaries on unverified `format`/`shell` callers.
    - Under `noTrapsInCore`, a project `core` module may only call library functions that are proven not
      to trap (`libraryModulesToJudge`, `analyzeTrapSafety`). The rest of the library does not block it. -/
def verifyProjectModules (sources : List (String × String))
    (proofs : List (String × String × String)) -- `(xyFilePath, proofFilePath, proofSrc)`
    (noTrapsInCore : Bool := false)
    (explicitFiles : List String := []) :
    Except String (List VerifiedModuleReport) := do
  let orderedTMods <-
    match typeCheckModules sources with
    | .ok tms => .ok tms
    | .error e =>
      .error s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}"
  verifyTypedProject orderedTMods proofs noTrapsInCore explicitFiles

/-- The compilation gate. A sketch with no sibling proofs needs no HOL export. Otherwise
    check the same declarations, call-site contracts and strict obligations as `verify`,
    including dependencies with no proof file of their own. -/
def checkProject (sources : List (String × String)) (proofs : List (String × String × String))
    (noTrapsInCore : Bool) (explicitFiles : List String) : Except String (List TModule) := do
  let tms <- (typeCheckModules sources).mapError fun e =>
    s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}"
  if noTrapsInCore || !proofs.isEmpty then
    let _ <- verifyTypedProject tms proofs noTrapsInCore explicitFiles
  return tms

/-- Collect every `by hammer` placeholder and undischarged `core` obligation across a project's
    topological DAG, threading verified upstream interfaces bottom-up for Layer 3 `xylem hammer`. -/
def collectProjectHammerTargets (sources : List (String × String))
    (proofs : List (String × String × String))
    (noTrapsInCore : Bool := false)
    (explicitFiles : List String := []) :
    Except String (List HammerTarget) := do
  let orderedTMods <-
    match typeCheckModules sources with
    | .ok tms => .ok tms
    | .error e =>
      .error s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}"
  let judged := if noTrapsInCore then libraryModulesToJudge explicitFiles orderedTMods else []
  let (targets, _) <-
    orderedTMods.foldlM
      (fun (acc : List HammerTarget × List VerifiedInterface) tm => do
        let (accT, ifaces) := acc
        let (pf?, psrc?) := proofFor? proofs tm
        let mustProve := noTrapsInCore && !isLibraryModule explicitFiles tm
        let modTargets <-
          match collectHammerTargets tm pf? psrc? mustProve ifaces mustProve with
          | .ok ts => .ok ts
          | .error e => .error e.render
        let nextIfaces :=
          match verifyProjectModule proofs noTrapsInCore explicitFiles judged ifaces tm with
          | .ok (_, iface) => ifaces ++ [iface]
          | .error _ => ifaces
        .ok (accT ++ modTargets, nextIfaces))
      ([], [])
  return targets

end Xylem.Core
