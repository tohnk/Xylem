import Xylem.Core.Parser
import Xylem.Core.TypeCheck

namespace Xylem.Pure.Fmt

open Xylem.Core

/-! Format the concrete token stream, not a pretty-printed AST: the parser already
    expands pipes, argument threading and puns, and the AST does not contain comments.
    Keep the original spelling of each literal, including escapes and numeric bases. -/
private structure Piece where
  kind : TokKind
  span : Span
  gap : String := ""  -- whitespace and comments before this source token
  text : String := ""

private def virtualKind : TokKind -> Bool
  | .vOpen | .vClose | .vSemi => true
  | _ => false

private def tokens (src : String) : Except ParseError (List Token) :=
  (lex src).mapError fun e => { span := e.span, message := e.message }

private def pieces (src : String) (ts : List Token) : List Piece :=
  let slice (a b : Nat) := String.Pos.Raw.extract src ⟨a⟩ ⟨b⟩
  let step (st : Nat × List Piece) (t : Token) :=
    let (pos, acc) := st
    let a := t.span.startPos.offset
    let b := t.span.endPos.offset
    if virtualKind t.kind then (pos, { kind := t.kind, span := t.span } :: acc)
    else (b, ⟨t.kind, t.span, slice pos a, slice a b⟩ :: acc)
  ((insertLayout ts).foldl step (0, [])).2.reverse

private def verbatim (ps : List Piece) : String :=
  String.join (ps.map fun p => p.gap ++ p.text)

/-- In particular, moving a virtual separator changes the program even if all real
    tokens are identical. Compare the *entire* intended layout and reparse the result. -/
private def validate (ps : List Piece) (out : String) : Except ParseError String := do
  let ts <- tokens out
  if (insertLayout ts).map (·.kind) != ps.map (·.kind) then
    let pos : Pos := ⟨0, 1, 1⟩
    throw { span := Span.point pos, message := "formatting would change tokens or indentation; refusing to rewrite" }
  let _ <- parseTokens ts
  return out

/-- The sole compatibility path for `case subject of`. Only the block immediately
    opened by `of` gets bars, not a nested let, record update, or guard block. -/
private structure Migration where
  blocks : List Bool := []
  afterOf : Bool := false
  armStart : Bool := false
  trivia : String := ""
  rev : List Piece := []

private def migrateStep (s : Migration) (p : Piece) : Migration :=
  match p.kind with
  | .kwOf => { s with afterOf := true, trivia := if p.gap.trimAscii.isEmpty then "" else p.gap }
  | .vOpen => { s with blocks := s.afterOf :: s.blocks, armStart := s.afterOf, afterOf := false, rev := p :: s.rev }
  | .vClose => { s with blocks := s.blocks.drop 1, armStart := false, rev := p :: s.rev }
  | .vSemi => { s with armStart := s.blocks.headD false, rev := p :: s.rev }
  | _ =>
    if s.armStart then
      let bar : Piece := ⟨.pipe, Span.point p.span.startPos, s.trivia ++ p.gap, "|"⟩
      { s with armStart := false, trivia := "", rev := { p with gap := " " } :: bar :: s.rev }
    else { s with rev := p :: s.rev }

def migrate (src : String) : Except ParseError String := do
  let ts <- tokens src
  if !ts.any (·.kind == .kwOf) then return src
  let ps := ((pieces src ts).foldl migrateStep {}).rev.reverse
  validate ps (verbatim ps)

/-- Only exact two-arm, unguarded matches on *values* of type Bool can be written
    as decisions. `case` can also inspect `&Bool`, but a guard must not do so. -/
private structure Decision where
  start : Nat
  first : Nat
  second : Nat
  positive : Bool

private inductive Hint where
  | decision (d : Decision)
  | attach (offset : Nat)

private def hints (fuel : Nat) (e : TExpr) : List Hint :=
  match fuel with
  | 0 => []
  | n + 1 =>
    let go := hints n
    let guards (gs : List TGuardBranch) := gs.flatMap fun g => g.cond.toList.flatMap go ++ go g.body
    match e with
    | .caseOf x _ viaBorrow arms _ sp =>
      let here := match arms with
        | [a, b] => match a.pat, b.pat with
          | .boolLit v s, .boolLit w t =>
            if !viaBorrow && v != w && a.body.isSome && b.body.isSome then
              [Hint.decision ⟨sp.startPos.offset, s.startPos.offset, t.startPos.offset, v⟩]
            else []
          | _, _ => []
        | _ => []
      -- Only a direct pattern-arm result can donate its guard block. A
      -- lambda body, let body, or the result of another guard cannot.
      let body (b : TExpr) :=
        let nested := go b
        match b with
        | .caseOf _ _ _ _ _ bsp | .caseGuards _ _ bsp =>
          if here.isEmpty then .attach bsp.startPos.offset :: nested else nested
        | _ => nested
      here ++ go x ++ arms.flatMap fun a => guards a.guards ++ a.body.toList.flatMap body
    | .caseGuards gs .. => guards gs
    | .letIn bs body .. => bs.flatMap (go ·.rhs) ++ go body
    | .call f xs .. => go f ++ xs.flatMap go
    | .binary _ a b .. => go a ++ go b
    | .recordLit _ _ fs .. => fs.flatMap (go ·.2)
    | .recordUpdate x _ _ fs .. => go x ++ fs.flatMap (go ·.2)
    | .tupleLit xs .. | .arrayLit xs .. | .ctorVal _ _ _ xs .. => xs.flatMap go
    | .borrow x .. | .copyExpr x .. | .fieldAccess x .. | .unary _ x .. | .lambda _ x .. => go x
    | _ => []

/-- Move the first bar in front of the condition. Keep the bodies in source order
    (including comments); negate a False-first test as a single parenthesized unit.
    Don't move `try` or a nested layout block across a guard boundary. -/
private def guardEdits (ps : List Piece) (d : Decision) : Option (List Piece × List Piece) := do
  let (subject, arms) := ps.span (fun p => p.kind != .vOpen)
  let openP :: bar :: lit :: arrow :: rest := arms | none
  if subject.isEmpty || bar.kind != .pipe || lit.span.startPos.offset != d.first ||
      arrow.kind != .arrow || !lit.gap.trimAscii.isEmpty || subject.any (·.kind == .kwTry) then none
  let (before, after) := rest.span fun p => p.span.startPos.offset < d.second
  let other :: next :: _ := after | none
  if next.kind != .arrow || other.span.startPos.offset != d.second ||
      other.kind != (if d.positive then .kwFalse else .kwTrue) then none
  let cond := if d.positive then subject else
    let arg := if subject.length == 1 then subject else
      ⟨.lParen, lit.span, " ", "("⟩ :: subject ++ [⟨.rParen, lit.span, "", ")"⟩]
    ⟨.kwNot, lit.span, " ", "not"⟩ :: arg
  return (openP :: bar :: cond, arrow :: before ++ { other with kind := .kwOtherwise, text := "otherwise" } :: after.drop 1)

private def guards (ps : List Piece) (ds : List Decision) : List Piece :=
  let rec go (fuel : Nat) (xs acc : List Piece) : List Piece :=
    match fuel, xs with
    | _, [] => acc.reverse
    | 0, _ => acc.reverse ++ xs
    | n + 1, p :: rest =>
      if p.kind == .kwCase then
        match (ds.find? (·.start == p.span.startPos.offset)).bind (guardEdits rest) with
        | some (head, tail) => go n tail (head.reverse ++ p :: acc)
        | none => go n rest (p :: acc)
      else go n rest (p :: acc)
  go ps.length ps []

/-- After the Boolean rewrite, `| Just x -> case ...` can be printed as
    `| Just x` followed by its own guard block. Don't delete trivia or turn
    an inline expression into an ambiguous sequence of bars. -/
private def attach (ps : List Piece) (offsets : List Nat) : List Piece :=
  let rec go (xs acc : List Piece) : List Piece :=
    match xs with
    | [] => acc.reverse
    | p :: rest =>
      match acc, rest with
      | arrow :: tail, block :: bar :: _ =>
        if p.kind == .kwCase && arrow.kind == .arrow && block.kind == .vOpen && bar.kind == .pipe &&
            p.gap.trimAscii.isEmpty && arrow.gap.trimAscii.isEmpty && bar.gap.contains '\n' &&
            offsets.contains p.span.startPos.offset then go rest tail
        else go rest (p :: acc)
      | _, _ => go rest (p :: acc)
  go ps []

private def endOperand : TokKind -> Bool
  | .lowerIdent _ | .upperIdent _ | .intLit _ | .fixedIntLit .. | .floatLit .. | .float32Lit ..
  | .charLit _ | .stringLit _ | .kwTrue | .kwFalse | .rParen | .rBracket | .rBrace | .hole _ => true
  | _ => false

/-- A hanging list starts with `( first` or `[ first` and continues with `, next`.
    A tuple or parenthesized expression at the start of a line is not by itself a list. -/
private def hangingComma : Nat -> List Piece -> Bool
  | _, [] => false
  | depth, p :: rest =>
    if p.gap.contains '\n' then depth == 0 && p.kind == .comma
    else match p.kind with
    | .lParen | .lBracket | .lBrace => hangingComma (depth + 1) rest
    | .rParen | .rBracket | .rBrace => depth > 0 && hangingComma (depth - 1) rest
    | _ => hangingComma depth rest

private def space (prev : TokKind) (p : Piece) (rest : List Piece) (unaryMinus : Bool) : String :=
  let cur := p.kind
  let next := (rest.head?.map (·.kind)).getD .eof
  if cur == .lParen && next == .dotDot then "" -- export `Type(..)`
  else if (prev == .lParen || prev == .lBracket) && hangingComma 0 (p :: rest) then " "
  else match prev, cur with
  | .eof, _ | _, .comma | _, .rParen | _, .rBracket | _, .dot | .dot, _ => ""
  | .lParen, _ | .lBracket, _ | .backslash, _ | .bang, _ => ""
  | .amp, .amp | .minus, .minus => " "
  | .amp, _ => ""
  | .minus, _ => if unaryMinus then "" else " "
  | _, _ => " "

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- A comment may share a gap with the next arm or let binding. Keep the text,
    but shift that token and any aligned whole-line comments along with its block. -/
private def commentGap (gap : String) (original target : Nat) : String :=
  if original == target then gap else
  match (gap.splitOn "\n").reverse with
  | [] | [_] => gap
  | last :: rest =>
    let shift (line : String) :=
      if !gap.contains "{-" && line.startsWith (spaces original ++ "--") then
        spaces target ++ (line.drop original).toString
      else line
    let leading := rest.reverse
    let lines := leading.take 1 ++ (leading.drop 1).map shift
    let tail := if last.trimAscii.isEmpty then spaces target else last
    String.intercalate "\n" (lines ++ [tail])

private structure PrintState where
  prev : TokKind := .eof
  unaryMinus : Bool := false
  col : Nat := 0
  indent : Nat := 0
  -- Original and printed indentation of each open block, zero-based.
  frames : List (Nat × Nat) := []
  opening : Bool := false
  rev : List String := []

private def printStep (eol : String) (s : PrintState) (p : Piece) (rest : List Piece) : PrintState :=
  match p.kind with
  | .vOpen => { s with opening := true }
  | .vClose => if s.opening then { s with opening := false } else { s with frames := s.frames.drop 1 }
  | .vSemi => s
  | .eof => { s with rev := (p.gap.trimAsciiEnd.toString ++ eol) :: s.rev }
  | k =>
    let original := p.span.startPos.col - 1
    let (old, now) := s.frames.headD (0, 0)
    let newLine := p.gap.contains '\n'
    let hasComment := !p.gap.trimAscii.isEmpty
    let target :=
      if s.opening && newLine && k == .pipe then max s.indent now + 2
      else original + now - old
    let gap :=
      if hasComment then commentGap p.gap original target
      else if newLine then
        (if (p.gap.splitOn "\n").length > 2 then eol ++ eol else eol) ++ spaces target
      else space s.prev p rest s.unaryMinus
    let start := if newLine then (gap.splitOn "\n").getLast?.getD "" |>.length else s.col + gap.length
    let frames := if s.opening then (original, start) :: s.frames else s.frames
    { prev := k, unaryMinus := k == .minus && !endOperand s.prev, col := start + p.text.length,
      indent := if newLine then start else s.indent, frames, rev := p.text :: gap :: s.rev }

private def render (ps : List Piece) (eol : String) : String :=
  let rec go : List Piece -> PrintState -> String
    | [], s => String.join s.rev.reverse
    | p :: rest, s => go rest (printStep eol s p rest)
  go ps {}

/-- Skip dependency resolution if there are no Boolean or nested case candidates. -/
def needsTypes (src : String) : Bool :=
  let rec scan : List Token -> Bool
    | p :: b :: rest => (p.kind == .pipe && (b.kind == .kwTrue || b.kind == .kwFalse)) ||
        (p.kind == .arrow && b.kind == .kwCase) || scan (b :: rest)
    | _ => false
  ((tokens src).toOption.map scan).getD false

/-- Format a syntax-migrated source. Missing type information never licenses a
    Boolean rewrite. Parse errors, unlike unresolved imports, prevent writing. -/
def style (src : String) (typed : Option TModule) : Except ParseError String := do
  let ts <- tokens src
  let _ <- parseTokens ts
  let ds := typed.toList.flatMap fun m => m.functions.flatMap fun f =>
    hints 512 f.body ++ f.decreases.toList.flatMap (hints 512)
  let bools := ds.filterMap fun h => match h with | .decision d => some d | _ => none
  let arms := ds.filterMap fun h => match h with | .attach pos => some pos | _ => none
  let ps := attach (guards (pieces src ts) bools) arms
  let eol := if src.contains "\r\n" then "\r\n" else "\n"
  validate ps (render ps eol)

end Xylem.Pure.Fmt
