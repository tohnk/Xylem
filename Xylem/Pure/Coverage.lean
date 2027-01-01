import Xylem.Core.Coverage

namespace Xylem.Pure.Coverage

open Xylem.Core

private def ratio (proved total : Nat) : String :=
  if total == 0 then "0/0 (n/a)"
  else
    let tenths := (1000 * proved + total / 2) / total
    s!"{proved}/{total} ({tenths / 10}.{tenths % 10}%)"

private def pad (width : Nat) (s : String) : String :=
  s ++ String.ofList (List.replicate (width - s.length) ' ')

private def apiColumns (api : List (String × ApiCoverage)) : String :=
  let plain := api.countP fun (_, a) => a matches .unconditional
  let cond := api.countP fun (_, a) => a matches .conditional ..
  let openCount := api.length - plain - cond
  pad 20 (ratio (plain + cond) api.length) ++ pad 15 (toString plain) ++ pad 13 (toString cond) ++ toString openCount

private def obligationRatio (rows : List ModuleCoverage) : String :=
  let core := rows.filter (·.layer == .core)
  if core.isEmpty then "-"
  else if core.any (·.obligations.isNone) then "unavailable"
  else
    let total := (core.filterMap (·.obligations)).sum
    let missing := (core.map (·.unresolved.length)).sum
    ratio (total - missing) total

private def condition (fn : String) (pc : Option FnPrecond) (steady : Bool) : String :=
  let parts := match pc with
    | some c => [(if c.trapOnly then "traps_unless " else "requires ") ++ c.prop.render]
    | none => []
  let parts := if steady then parts ++ ["requires steady callbacks"] else parts
  "  " ++ fn ++ ": " ++ String.intercalate "; " parts

private def category : TrapBlocker -> String
  | .check _ _ _ k => if k.startsWith "precondition_" then "precondition" else k
  | .other _ => "analysis"

private def describe : TrapBlocker -> String
  | .check file pos fn kind => s!"{file}:{pos.line}:{pos.col}  {fn} [{kind}]"
  | .other msg => msg

private def summary (heading : String) (items : List (String × TrapBlocker)) : List String :=
  if items.isEmpty then []
  else
    let kinds := items.map (category ∘ Prod.snd)
    let counts := kinds.eraseDups.map fun k => (k, kinds.count k)
    let byCount := counts.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 <= b.1)
    ["", s!"{heading} ({items.length})", "  " ++ String.intercalate ", " (byCount.map fun (k, n) => s!"{k}: {n}")]

/-- Print each source location once, even when it blocks several public entry points. -/
private def details (vcs api : List (String × TrapBlocker)) : List String :=
  let reasons := ((vcs ++ api).map Prod.snd).eraseDups
  let names (reason : TrapBlocker) (items : List (String × TrapBlocker)) (label : String) :=
    match (items.filter (·.2 == reason)).map Prod.fst with
    | [] => []
    | ns => ["    " ++ label ++ String.intercalate ", " ns]
  if reasons.isEmpty then [] else
    [""] ++ reasons.flatMap fun r =>
      ["  " ++ describe r] ++ names r vcs "obligation: " ++ names r api "blocks: "

/-- The API and VC denominators are independent. A completed local VC count alone is
    deliberately never used as the verdict for a project. -/
def render (rows : List ModuleCoverage) (stdlib strict : Bool) : String :=
  let title := if stdlib then "Standard library" else if strict then "Project (strict)" else "Project (strict preview)"
  let nameWidth := rows.foldl (fun n r => max n (r.name.length + 2)) 10
  let header := pad nameWidth "Module" ++ (if stdlib then "" else pad 9 "Layer" ++ pad 20 "Obligations") ++
    pad 20 "Public core API" ++ pad 15 "Unconditional" ++ pad 13 "Conditional" ++ "Unproven"
  let table := rows.map fun r =>
    let label := pad nameWidth r.name ++ (if stdlib then "" else pad 9 r.layer.name)
    if r.layer != .core then label ++ "not subject to trap proofs"
    else label ++ (if stdlib then "" else pad 20 (obligationRatio [r])) ++ apiColumns r.api
  let api := rows.flatMap (·.api)
  let total := pad nameWidth "Total" ++ (if stdlib then "" else pad 9 "" ++ pad 20 (obligationRatio rows)) ++ apiColumns api
  let conditional := api.filterMap fun (fn, a) => match a with
    | .conditional pc steady => some (condition fn pc steady)
    | _ => none
  let unproven := api.filterMap fun (fn, a) => match a with
    | .unproven reason => some (fn, reason)
    | _ => none
  let unresolved := rows.flatMap (·.unresolved)
  let verdict := if stdlib then
      ["", "Strict-compatible public core API: " ++ ratio (api.length - unproven.length) api.length]
    else if rows.any (·.failure.isSome) then ["", "Strict verification: blocked"]
    else if rows.any (·.layer == .core) then ["", "Strict verification: passed"]
    else ["", "No core modules to check for trap freedom."]
  String.intercalate "\n" <|
    ["Verification coverage - " ++ title, "", header] ++ table ++ [total] ++
    (if conditional.isEmpty then [] else ["", "Conditional public functions"] ++ conditional) ++
    summary "Unresolved core obligations" unresolved ++
    summary "First blocker per unproven public function" unproven ++
    details unresolved unproven ++ verdict

end Xylem.Pure.Coverage
