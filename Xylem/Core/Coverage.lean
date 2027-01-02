import Xylem.Core.Compile

namespace Xylem.Core

/-! Coverage is a view of the strict verifier, never a source of verification evidence.
    A project's obligations include its internal functions. API counts are intentionally
    different: one entry per exported non-test function, even when many share a blocker. -/

inductive ApiCoverage where
  | unconditional
  | conditional (precondition : Option FnPrecond) (steadyCallbacks : Bool)
  | unproven (reason : TrapBlocker)
  deriving Repr

structure ModuleCoverage where
  name : String
  layer : Layer
  api : List (String × ApiCoverage) := []
  /-- Display only: optional names for projections in public preconditions. -/
  recordFields : List (String × List String) := []
  /-- Only project core modules have a strict obligation denominator. -/
  obligations : Option Nat := none
  unresolved : List (String × TrapBlocker) := []
  /-- The actual strict verifier's verdict, including non-VC errors such as callback handoffs. -/
  failure : Option VerifyError := none
  deriving Repr

private def publicCoverage (iface : VerifiedInterface) (status : TrapStatus) :
    List (String × ApiCoverage) :=
  iface.exportedFns.filterMap fun n =>
    let name := stripCanonPrefix n
    if name.startsWith "test_" then none
    else
      let result :=
        if !status.proven.contains n then
          .unproven ((status.unproven.lookup n).getD (.other "not checked"))
        else
          let pc := iface.preconds.lookup n
          let steady := !status.survivesAny.contains n
          if pc.isSome || steady then .conditional pc steady else .unconditional
      some (s!"{iface.moduleName}.{name}", result)

private def coverageError (e : VerifyError) : String :=
  s!"{e.file}:{e.line}:1: error: {e.message}"

/-- Recover the rest of a failed module's checks for diagnostics. Keep the original strict
    failure even when all local obligations close (for instance, a blocked import). -/
private def diagnoseCoverage (tm : TModule) (proofs : List (String × String × String))
    (explicitFiles : List String) (ifaces baseline : List VerifiedInterface) (failure : VerifyError) :
    Except String (ModuleCoverage × VerifiedInterface) := do
  let relaxed : Except VerifyError VerifiedInterface := match baseline.find? (·.moduleName == tm.name) with
    | some iface => .ok iface
    | none => (verifyProjectModule proofs false explicitFiles [] ifaces tm).map Prod.snd
  let row : ModuleCoverage := { name := tm.name, layer := tm.layer, failure := some failure }
  if tm.layer != .core then return (row, <- relaxed.mapError (fun _ => coverageError failure))
  let (pf?, src?) := proofFor? proofs tm
  let file := pf?.getD tm.file
  let checks := collectTrapChecks tm file src? ifaces false
  let iface <- match relaxed with
    | .ok iface => pure iface
    | .error _ => do
      -- A strict-only `obligation` cannot be replayed in relaxed mode. If it checked,
      -- continue diagnostics with signatures only, never proofs or unfoldable definitions
      -- from a failed verification. A malformed or invalid script is still a hard error.
      let some (thy, pcs) := checks.toOption.bind (·.checkedSignatures)
        | throw (coverageError failure)
      let i <- (buildVerifiedInterface tm thy pcs []).mapError coverageError
      let stubs := i.exposedDefs.map fun d =>
        { d with body := .const s!"__opaque_{d.name}" d.retTy, precond? := none }
      pure { i with exposedDefs := [], opaqueSigStubs := i.opaqueSigStubs ++ stubs
                    containerMakers := tm.ownContainerMakers (ifaces.flatMap (·.containerMakers)) }
  let bad := trapFailures tm (checks.map (·.unresolved)) (upstreamFailures ifaces (·.proven))
  let status := finishTrapAnalysis tm file src? ifaces bad
  let missing := (checks.toOption.map (·.unresolved)).getD []
  return ({ row with
    api := publicCoverage iface status
    obligations := checks.toOption.map (·.total)
    unresolved := missing.map fun vc => (vc.name, .check tm.file vc.span.startPos vc.fnName vc.kind) },
    { iface with trapStatus? := some status })

/-- Measure strict readiness without changing the project's policy. For a relaxed project
    validate the configured proof obligations first: the preview must not hide a broken proof
    or silently auto-prove a mandatory `requires` check. For the library, judge every module
    as a dependency, not as project code that has to prove all of its private checks. -/
def verificationCoverage (sources : List (String × String))
    (proofs : List (String × String × String)) (noTrapsInCore : Bool)
    (explicitFiles : List String) (stdlib := false) : Except String (List ModuleCoverage) := do
  let tms <- (typeCheckModules sources).mapError fun e =>
    s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}"
  let baseline <- if stdlib || noTrapsInCore then pure [] else
    tms.foldlM (fun ifaces tm => do
      let (_, iface) <- (verifyProjectModule proofs false explicitFiles [] ifaces tm).mapError coverageError
      pure (ifaces ++ [iface])) []
  let files := if stdlib then [] else explicitFiles
  let judged := if stdlib then tms.map (·.name) else libraryModulesToJudge files tms
  let (rows, _) <- tms.foldlM (fun (acc : List ModuleCoverage × List VerifiedInterface) tm => do
    let (rows, ifaces) := acc
    let library := isLibraryModule files tm
    let (row, iface) <- match verifyProjectModule proofs true files judged ifaces tm with
      | .error e =>
        if library || stdlib then throw (coverageError e)
        else diagnoseCoverage tm proofs files ifaces baseline e
      | .ok (rep, iface) =>
        let api := (iface.trapStatus?.map (publicCoverage iface)).getD []
        let total := if !library && tm.layer == .core then some rep.obligationsTotal else none
        pure ({ name := tm.name, layer := tm.layer, api := api, obligations := total : ModuleCoverage }, iface)
    let showRow := if stdlib then library && tm.layer == .core else !library
    let fields := tm.records.map fun r => (r.displayName, r.fields.map Prod.fst)
    pure (if showRow then {row with recordFields := fields} :: rows else rows, ifaces ++ [iface])) ([], [])
  if stdlib && rows.isEmpty then throw "no core Std.* modules found in the standard library"
  return if stdlib then rows.mergeSort (fun a b => a.name <= b.name) else rows.reverse

end Xylem.Core
