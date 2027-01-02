import Xylem.Core.Isar

namespace Xylem.Pure

open Xylem.Core

/-- An offline Isar proof, without its surrounding declaration. A tactic and a
    sequence of proof steps have different insertion points in existing proofs. -/
inductive HammerProof where
  | tactic (call : String)
  | steps (body : String)
  deriving Repr, BEq

def indentProof (text : String) : String := "  " ++ text.replace "\n" "\n  "

def HammerProof.render : HammerProof -> String
  | .tactic call => "by " ++ call
  | .steps body => "proof\n" ++ indentProof body ++ "\nqed"

/-- `induction` consumes successive `case` arms irrespective of indentation.
    Fence a nested plan before a sibling arm with the existing `show` syntax. -/
def HammerProof.asSteps (p : HammerProof) (goal : HolTerm) (beforeCase := false) : String :=
  match p with
  | .tactic _ => p.render
  | .steps body => if beforeCase then s!"show {goal.render}\n{p.render}" else body

structure HammerSuggestion where
  target : HammerTarget
  solver : String
  proof : HammerProof

/-- A whole `theorem ... by hammer` can supply a lemma to later targets
    in this module. Replay the exact script; a branch, VC or open proof is
    never a premise. The driver still verifies the complete edited module. -/
def HammerSuggestion.checkedLemma? (s : HammerSuggestion) : Option (String × Thm) := do
  let t := s.target
  guard (t.kind == "theorem" && t.hyps.isEmpty)
  let th <- (replayHammerProof t s.proof.render).toOption
  guard th.hyps.isEmpty
  return (t.name, <- (forAllIdentities t.goal th).toOption)

private def HammerSuggestion.obligation (s : HammerSuggestion) : String :=
  s!"obligation {s.target.name} : {s.proof.render}"

private def tryThis (loc text : String) : String :=
  loc ++ ": Try this:" ++ (if text.contains '\n' then "\n" else " ") ++ text

/-- Only the indicated source range may be replaced. Implicit obligations need a
    complete declaration. A single `discharge_all` may need distinct tactics, or
    structured proofs that can't follow `discharge_all by`. -/
def renderHammerProof (source : String) (suggestions : List HammerSuggestion) :
    Except String (String × List String) := do
  let mut cursor := 0
  let mut rendered := ""
  let mut appended := ""
  let mut messages := []
  for s in suggestions do
    let t := s.target
    let location := s!"[{s.solver}] {t.file}:{t.line} ({t.name})"
    match t.edit? with
    | none =>
      appended := appended ++ "\n" ++ s.obligation ++ "\n"
      messages := tryThis location s.obligation :: messages
    | some (start, stop) =>
      if start > stop || stop > source.length then throw "invalid hammer edit range"
      let original := ((source.drop start).take (stop - start)).toString
      if t.kind == "discharge_all" then
        if !(original.startsWith "discharge_all" && original.endsWith "hammer") then
          throw "stale discharge_all edit"
        if stop == cursor then continue
        let group := suggestions.filter (·.target.edit? == t.edit?)
        let text := if (s.proof matches .tactic _) && group.all (·.proof == s.proof) then
            s!"discharge_all {s.proof.render}"
          else String.intercalate "\n" (group.map (·.obligation))
        if start < cursor then throw "overlapping discharge_all edits"
        rendered := rendered ++ ((source.drop cursor).take (start - cursor)).toString ++ text
        messages := tryThis s!"{t.file}:{t.line} (discharge_all)" text :: messages
      else
        if !(original.startsWith "by" && original.endsWith "hammer") || start < cursor then
          throw "invalid or overlapping hammer edits"
        let text := match t.stepBeforeCase? with
          | some beforeCase => s.proof.asSteps t.goal beforeCase
          | none => s.proof.render
        -- Retain comments between the tokens, including multi-line placeholders.
        let gap := ((original.drop 2).dropEnd 6).toString
        let replacement := match s.proof with
          | .tactic call => "by" ++ gap ++ call
          | .steps _ => if gap.trimAscii.isEmpty then text else gap ++ text
        rendered := rendered ++ ((source.drop cursor).take (start - cursor)).toString ++ replacement
        messages := tryThis location text :: messages
      cursor := stop
  return (rendered ++ (source.drop cursor).toString ++ appended, messages.reverse)

end Xylem.Pure
