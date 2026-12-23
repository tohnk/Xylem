import Xylem.Core.Span

namespace Xylem.Core

/-!
Lexer for Xylem v1 (Milestone 1).
Pure, total (structurally bounded by remaining input characters), tracking exact spans.
Rejects tab characters so indentation column math is unambiguous.
-/

inductive TokKind where
  -- Keywords
  | kwCore
  | kwPure
  | kwShell
  | kwFfi
  | kwModule
  | kwExposing
  | kwLet
  | kwIn
  | kwCase
  | kwOf
  | kwOtherwise
  | kwNot
  | kwTrue
  | kwFalse
  -- Identifiers & literals
  | lowerIdent (name : String)
  | upperIdent (name : String)
  | intLit (val : Nat)
  | wildcard
  | hole (label : Option String)
  -- Delimiters & punctuation
  | lParen
  | rParen
  | comma
  | colon
  | dot
  | eq
  | arrow
  | pipe
  | pipeGt
  -- Operators
  | plus
  | minus
  | star
  | slash
  | percent
  | eqEq
  | bangEq
  | lt
  | ltEq
  | gt
  | gtEq
  | ampAmp
  | pipePipe
  -- Virtual layout tokens (inserted by Layout.lean)
  | vOpen
  | vSemi
  | vClose
  | eof
  deriving Repr, BEq, DecidableEq

def TokKind.describe : TokKind -> String
  | .kwCore => "`core`"
  | .kwPure => "`pure`"
  | .kwShell => "`shell`"
  | .kwFfi => "`ffi`"
  | .kwModule => "`module`"
  | .kwExposing => "`exposing`"
  | .kwLet => "`let`"
  | .kwIn => "`in`"
  | .kwCase => "`case`"
  | .kwOf => "`of`"
  | .kwOtherwise => "`otherwise`"
  | .kwNot => "`not`"
  | .kwTrue => "`True`"
  | .kwFalse => "`False`"
  | .lowerIdent s => s!"identifier `{s}`"
  | .upperIdent s => s!"type/constructor `{s}`"
  | .intLit n => s!"integer `{n}`"
  | .wildcard => "`_`"
  | .hole none => "`_?`"
  | .hole (some s) => s!"`_?{s}`"
  | .lParen => "`(`"
  | .rParen => "`)`"
  | .comma => "`,`"
  | .colon => "`:`"
  | .dot => "`.`"
  | .eq => "`=`"
  | .arrow => "`->`"
  | .pipe => "`|`"
  | .pipeGt => "`|>`"
  | .plus => "`+`"
  | .minus => "`-`"
  | .star => "`*`"
  | .slash => "`/`"
  | .percent => "`%`"
  | .eqEq => "`==`"
  | .bangEq => "`!=`"
  | .lt => "`<`"
  | .ltEq => "`<=`"
  | .gt => "`>`"
  | .gtEq => "`>=`"
  | .ampAmp => "`&&`"
  | .pipePipe => "`||`"
  | .vOpen => "block start"
  | .vSemi => "block item separator"
  | .vClose => "block end"
  | .eof => "end of file"

structure Token where
  kind : TokKind
  span : Span
  deriving Repr, BEq

structure LexError where
  span : Span
  message : String
  deriving Repr, BEq

private def isLowerStart (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || c == '_'

private def isUpperStart (c : Char) : Bool :=
  'A' <= c && c <= 'Z'

private def isIdentCont (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_'

private def isDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def hexVal? (c : Char) : Option Nat :=
  if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
  else if 'a' <= c && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' <= c && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def advancePos (p : Pos) (c : Char) : Pos :=
  if c == '\n' then
    { offset := p.offset + 1, line := p.line + 1, col := 1 }
  else
    { offset := p.offset + 1, line := p.line, col := p.col + 1 }

private def skipLineComment : List Char -> Pos -> List Char × Pos
  | [], p => ([], p)
  | '\n' :: cs, p => ('\n' :: cs, p)
  | c :: cs, p => skipLineComment cs (advancePos p c)

private def skipBlockComment (depth : Nat) (startSpan : Span) :
    List Char -> Pos -> Except LexError (List Char × Pos)
  | [], p =>
    .error { span := { startPos := startSpan.startPos, endPos := p }, message := "unterminated block comment `{-`" }
  | '{' :: '-' :: cs, p =>
    let p' := advancePos (advancePos p '{') '-'
    skipBlockComment (depth + 1) startSpan cs p'
  | '-' :: '}' :: cs, p =>
    let p' := advancePos (advancePos p '-') '}'
    if depth <= 1 then .ok (cs, p')
    else skipBlockComment (depth - 1) startSpan cs p'
  | c :: cs, p =>
    skipBlockComment depth startSpan cs (advancePos p c)

private def takeIdent (cs : List Char) (p : Pos) (acc : List Char) :
    String × List Char × Pos :=
  match cs with
  | c :: rest =>
    if isIdentCont c then
      takeIdent rest (advancePos p c) (c :: acc)
    else
      (String.ofList acc.reverse, cs, p)
  | [] =>
    (String.ofList acc.reverse, [], p)

private def takeDecDigits (cs : List Char) (p : Pos) (val : Nat) :
    Nat × List Char × Pos :=
  match cs with
  | c :: rest =>
    if isDigit c then
      takeDecDigits rest (advancePos p c) (val * 10 + (c.toNat - '0'.toNat))
    else if c == '_' then
      takeDecDigits rest (advancePos p c) val
    else
      (val, cs, p)
  | [] => (val, [], p)

private def takeHexDigits (cs : List Char) (p : Pos) (val : Nat) (count : Nat) :
    Nat × Nat × List Char × Pos :=
  match cs with
  | c :: rest =>
    match hexVal? c with
    | some d => takeHexDigits rest (advancePos p c) (val * 16 + d) (count + 1)
    | none =>
      if c == '_' then
        takeHexDigits rest (advancePos p c) val count
      else
        (val, count, cs, p)
  | [] => (val, count, [], p)

private def keywordOrLower (s : String) : TokKind :=
  match s with
  | "core" => .kwCore
  | "pure" => .kwPure
  | "shell" => .kwShell
  | "ffi" => .kwFfi
  | "module" => .kwModule
  | "exposing" => .kwExposing
  | "let" => .kwLet
  | "in" => .kwIn
  | "case" => .kwCase
  | "of" => .kwOf
  | "otherwise" => .kwOtherwise
  | "not" => .kwNot
  | "_" => .wildcard
  | _ => .lowerIdent s

private def keywordOrUpper (s : String) : TokKind :=
  match s with
  | "True" => .kwTrue
  | "False" => .kwFalse
  | _ => .upperIdent s

private def lexLoop (fuel : Nat) (cs : List Char) (p : Pos) (acc : List Token) :
    Except LexError (List Token) :=
  match fuel with
  | 0 =>
    .error { span := Span.point p, message := "internal lexer fuel exhausted" }
  | fuel' + 1 =>
    match cs with
    | [] =>
      .ok ((Token.mk .eof (Span.point p) :: acc).reverse)
    | ' ' :: rest =>
      lexLoop fuel' rest (advancePos p ' ') acc
    | '\n' :: rest =>
      lexLoop fuel' rest (advancePos p '\n') acc
    | '\r' :: rest =>
      lexLoop fuel' rest (advancePos p '\r') acc
    | '\t' :: _ =>
      let p' := advancePos p '\t'
      .error { span := { startPos := p, endPos := p' }, message := "tab characters are not allowed; use spaces for indentation" }
    | '-' :: '-' :: rest =>
      let (rest', p') := skipLineComment rest (advancePos (advancePos p '-') '-')
      lexLoop fuel' rest' p' acc
    | '{' :: '-' :: rest =>
      let p' := advancePos (advancePos p '{') '-'
      match skipBlockComment 1 { startPos := p, endPos := p' } rest p' with
      | .error e => .error e
      | .ok (rest', p'') => lexLoop fuel' rest' p'' acc
    | '_' :: '?' :: rest =>
      let p1 := advancePos (advancePos p '_') '?'
      let (lbl, rest', p2) := takeIdent rest p1 []
      let kind := if lbl.isEmpty then TokKind.hole none else TokKind.hole (some lbl)
      lexLoop fuel' rest' p2 (Token.mk kind { startPos := p, endPos := p2 } :: acc)
    | '-' :: '>' :: rest =>
      let p' := advancePos (advancePos p '-') '>'
      lexLoop fuel' rest p' (Token.mk .arrow { startPos := p, endPos := p' } :: acc)
    | '|' :: '>' :: rest =>
      let p' := advancePos (advancePos p '|') '>'
      lexLoop fuel' rest p' (Token.mk .pipeGt { startPos := p, endPos := p' } :: acc)
    | '|' :: '|' :: rest =>
      let p' := advancePos (advancePos p '|') '|'
      lexLoop fuel' rest p' (Token.mk .pipePipe { startPos := p, endPos := p' } :: acc)
    | '&' :: '&' :: rest =>
      let p' := advancePos (advancePos p '&') '&'
      lexLoop fuel' rest p' (Token.mk .ampAmp { startPos := p, endPos := p' } :: acc)
    | '=' :: '=' :: rest =>
      let p' := advancePos (advancePos p '=') '='
      lexLoop fuel' rest p' (Token.mk .eqEq { startPos := p, endPos := p' } :: acc)
    | '!' :: '=' :: rest =>
      let p' := advancePos (advancePos p '!') '='
      lexLoop fuel' rest p' (Token.mk .bangEq { startPos := p, endPos := p' } :: acc)
    | '<' :: '=' :: rest =>
      let p' := advancePos (advancePos p '<') '='
      lexLoop fuel' rest p' (Token.mk .ltEq { startPos := p, endPos := p' } :: acc)
    | '>' :: '=' :: rest =>
      let p' := advancePos (advancePos p '>') '='
      lexLoop fuel' rest p' (Token.mk .gtEq { startPos := p, endPos := p' } :: acc)
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest =>
      let p1 := advancePos (advancePos p '0') 'x'
      let (val, count, rest', p2) := takeHexDigits rest p1 0 0
      if count == 0 then
        .error { span := { startPos := p, endPos := p2 }, message := "expected hex digits after `0x`" }
      else
        lexLoop fuel' rest' p2 (Token.mk (.intLit val) { startPos := p, endPos := p2 } :: acc)
    | c :: rest =>
      let p1 := advancePos p c
      match c with
      | '(' => lexLoop fuel' rest p1 (Token.mk .lParen { startPos := p, endPos := p1 } :: acc)
      | ')' => lexLoop fuel' rest p1 (Token.mk .rParen { startPos := p, endPos := p1 } :: acc)
      | ',' => lexLoop fuel' rest p1 (Token.mk .comma { startPos := p, endPos := p1 } :: acc)
      | ':' => lexLoop fuel' rest p1 (Token.mk .colon { startPos := p, endPos := p1 } :: acc)
      | '.' => lexLoop fuel' rest p1 (Token.mk .dot { startPos := p, endPos := p1 } :: acc)
      | '=' => lexLoop fuel' rest p1 (Token.mk .eq { startPos := p, endPos := p1 } :: acc)
      | '|' => lexLoop fuel' rest p1 (Token.mk .pipe { startPos := p, endPos := p1 } :: acc)
      | '+' => lexLoop fuel' rest p1 (Token.mk .plus { startPos := p, endPos := p1 } :: acc)
      | '-' => lexLoop fuel' rest p1 (Token.mk .minus { startPos := p, endPos := p1 } :: acc)
      | '*' => lexLoop fuel' rest p1 (Token.mk .star { startPos := p, endPos := p1 } :: acc)
      | '/' => lexLoop fuel' rest p1 (Token.mk .slash { startPos := p, endPos := p1 } :: acc)
      | '%' => lexLoop fuel' rest p1 (Token.mk .percent { startPos := p, endPos := p1 } :: acc)
      | '<' => lexLoop fuel' rest p1 (Token.mk .lt { startPos := p, endPos := p1 } :: acc)
      | '>' => lexLoop fuel' rest p1 (Token.mk .gt { startPos := p, endPos := p1 } :: acc)
      | _ =>
        if isDigit c then
          let (val, rest', p2) := takeDecDigits rest p1 (c.toNat - '0'.toNat)
          lexLoop fuel' rest' p2 (Token.mk (.intLit val) { startPos := p, endPos := p2 } :: acc)
        else if isLowerStart c then
          let (ident, rest', p2) := takeIdent rest p1 [c]
          lexLoop fuel' rest' p2 (Token.mk (keywordOrLower ident) { startPos := p, endPos := p2 } :: acc)
        else if isUpperStart c then
          let (ident, rest', p2) := takeIdent rest p1 [c]
          lexLoop fuel' rest' p2 (Token.mk (keywordOrUpper ident) { startPos := p, endPos := p2 } :: acc)
        else
          .error { span := { startPos := p, endPos := p1 }, message := s!"unexpected character `{c}`" }

def lex (input : String) : Except LexError (List Token) :=
  let chars := input.toList
  let startPos : Pos := { offset := 0, line := 1, col := 1 }
  lexLoop (chars.length + 2) chars startPos []

end Xylem.Core
