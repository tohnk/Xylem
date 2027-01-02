import Xylem.Core.Compile
import Xylem.Pure.Diag

namespace Xylem.Shell

open Xylem.Core Xylem.Pure

/-! In-process `check` only. The loader resolves imports, rereads manifests and discovers
    sibling proofs on every request. No serialized interfaces or theorem constructors.
    Build, run and ordinary one-shot checking still use `checkProject`. -/

/-- One measurement per stage, on stderr only. -/
def timedCheck {α : Type} (enabled : Bool) (label : String) (work : IO α) : IO α := do
  if !enabled then return ← work
  let start ← IO.monoNanosNow
  let result ← work
  let us := ((← IO.monoNanosNow) - start) / 1000
  IO.eprintln s!"check: {us} us {label}"
  return result

/-- Passing a precomputed value as `pure result` would time only the IO wrapper. -/
@[noinline] private def timePure {α β : Type} (enabled : Bool) (label : String)
    (f : α → β) (x : α) : IO β := do
  if !enabled then return f x
  let start ← IO.monoNanosNow
  let result := f x
  let us := ((← IO.monoNanosNow) - start) / 1000
  IO.eprintln s!"check: {us} us {label}"
  return result

section
-- Exact syntax (including binders, spans, substitutions, opacity, hypotheses and trap
-- status), NOT alpha equivalence, display text or value equality. Distinguish even ±0.
local instance : BEq Float := ⟨fun a b => a.toBits == b.toBits⟩
local instance : BEq Float32 := ⟨fun a b => a.toBits == b.toBits⟩
deriving instance BEq for HolTerm, HolFnDef, Thm, FnPrecond, TrapStatus, VerifiedInterface
deriving instance BEq for CtorInfo, AdtInfo, RecordInfo, ResolvedFieldStep
deriving instance BEq for TExpr, TPat, TLetBind, TGuardBranch, TCaseArm
deriving instance BEq for TFn, TForeignFn, TModule
end

private structure CheckedNode where
  tm : TModule
  policy : ModulePolicy
  iface : VerifiedInterface

/-- Only the most recent typechecked graph and its successful verification prefix.
    An error can never create an entry for the failing module or any of its successors. -/
structure CheckSession where
  private mk ::
  private sources : List (String × String)
  private typed : Option (List TModule)
  private checked : List CheckedNode

def CheckSession.empty : CheckSession := ⟨[], none, []⟩

/-- The old and new prefixes have the same length; only retain pairs of
    changed interfaces. A fresh check also selects by `theoremUse`. Compare
    *both* projections to catch additions as well as deletions and changes. -/
private def sameInputs (policy : ModulePolicy) (tm : TModule)
    (changed : List (VerifiedInterface × VerifiedInterface)) : Bool :=
  if changed.isEmpty then true else
  let use := policy.theoremUse tm
  changed.all fun (before, after) => use.select before == use.select after

/-- On any source/path/order edit, rerun all frontend checks, including ownership and
    totality. Keep walking the old graph at the same positions. Even when an earlier
    module changed, a later module can have identical verification inputs. -/
def CheckSession.check (prev : CheckSession) (sources : List (String × String))
    (proofs : List (String × String × String)) (strict : Bool) (files : List String)
    (timings := false) : IO (CheckSession × Except String CoreProgram) := do
  let typed ← match prev.typed with
    | some tms =>
      if prev.sources == sources then
        if timings then IO.eprintln "check: reuse frontend"
        pure (.ok tms)
      else timePure timings "frontend" typeCheckModules sources
    | none => timePure timings "frontend" typeCheckModules sources
  let tms ← match typed with
    | .error e => return (prev, .error s!"{e.file}:{e.span.startPos.line}:{e.span.startPos.col}: error: {e.message}")
    | .ok ms => pure ms
  let mut next := []
  if strict || !proofs.isEmpty then
    let judged ← if strict then timePure timings "library-selection" (libraryModulesToJudge files) tms else pure []
    let ps ← timePure timings "proof-index" indexProofs proofs
    let mut old := prev.checked
    let mut ifaces := []
    let mut changed := []
    for tm in tms do
      let policy := modulePolicy ps strict files judged tm
      if let prior :: rest := old then
        if prior.policy == policy && prior.tm == tm && sameInputs policy tm changed then
          if timings then IO.eprintln s!"check: reuse verify {tm.name}"
          next := prior :: next
          ifaces := ifaces ++ [prior.iface]
          old := rest
          continue
      match ← timePure timings s!"verify {tm.name}" (verifyWithPolicy policy ifaces) tm with
      | .error e =>
        return (⟨sources, some tms, next.reverse⟩, .error e.render)
      | .ok (_, iface) =>
        if let prior :: rest := old then
          if prior.iface != iface then changed := (prior.iface, iface) :: changed
          old := rest
        next := { tm, policy, iface } :: next
        ifaces := ifaces ++ [iface]
  -- Deliberately repeat the whole-program checks (including the `recur` tail edge).
  let result ← timePure timings "lower" lowerCheckedModules tms
  return (⟨sources, some tms, next.reverse⟩, result.mapError fun e =>
    Diag.format { severity := .error, file := e.file, span := e.span, message := e.message })

end Xylem.Shell
