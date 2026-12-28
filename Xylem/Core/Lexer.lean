import Xylem.Core.Span
import Xylem.Core.Int64

namespace Xylem.Core

/-!
Lexer for Xylem v1 (Milestone 3).
Pure, total, tracking exact spans. Rejects tabs for unambiguous indentation.
Adds string literals `"..."`, `[` `]`, `&` borrow, `'a` lifetime, `copy`,
`linear`, `import`, `as`, `partial`, and `foreign`.
-/

inductive TokKind where
  -- Keywords
  | kwCore
  | kwFormat
  | kwShell
  | kwFfi
  | kwModule
  | kwExposing
  | kwImport
  | kwAs
  | kwData
  | kwRecord
  | kwLinear
  | kwDeriving
  | kwPartial
  | kwDecreases
  | kwForeign
  | kwCopy
  | kwForall
  | kwLet
  | kwIn
  | kwTry
  | kwDefer
  | kwErrdefer
  | kwCase
  | kwOf
  | kwOtherwise
  | kwNot
  | kwTrue
  | kwFalse
  -- Identifiers & literals
  | lowerIdent (name : String)
  | upperIdent (name : String)
  | lifetime (name : String) -- `'a`, `'b`
  | intLit (val : Nat)
  | fixedIntLit (val : Nat) (width : IntWidth)
  | floatLit (raw : String) (val : Float)
  | float32Lit (raw : String) (val : Float32)
  | charLit (val : Char)
  | stringLit (val : String)
  | wildcard
  | hole (label : Option String)
  -- Delimiters & punctuation
  | lParen
  | rParen
  | lBrace
  | rBrace
  | lBracket
  | rBracket
  | comma
  | colon
  | dot
  | dotDot
  | backslash
  | amp
  | eq
  | arrow
  | fatArrow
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
  | bang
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
  deriving Repr, BEq

def TokKind.describe : TokKind -> String
  | .kwCore => "`core`"
  | .kwFormat => "`format`"
  | .kwShell => "`shell`"
  | .kwFfi => "`ffi`"
  | .kwModule => "`module`"
  | .kwExposing => "`exposing`"
  | .kwImport => "`import`"
  | .kwAs => "`as`"
  | .kwData => "`data`"
  | .kwRecord => "`record`"
  | .kwLinear => "`linear`"
  | .kwDeriving => "`deriving`"
  | .kwPartial => "`partial`"
  | .kwDecreases => "`decreases`"
  | .kwForeign => "`foreign`"
  | .kwCopy => "`copy`"
  | .kwForall => "`forall`"
  | .kwLet => "`let`"
  | .kwIn => "`in`"
  | .kwTry => "`try`"
  | .kwDefer => "`defer`"
  | .kwErrdefer => "`errdefer`"
  | .kwCase => "`case`"
  | .kwOf => "`of`"
  | .kwOtherwise => "`otherwise`"
  | .kwNot => "`not`"
  | .kwTrue => "`True`"
  | .kwFalse => "`False`"
  | .lowerIdent s => s!"identifier `{s}`"
  | .upperIdent s => s!"type/constructor `{s}`"
  | .lifetime s => s!"lifetime `'{s}`"
  | .intLit n => s!"integer `{n}`"
  | .fixedIntLit n w => s!"integer `{n}{w.suffix}`"
  | .floatLit raw _ => s!"float `{raw}`"
  | .float32Lit raw _ => s!"float32 `{raw}`"
  | .charLit c => s!"char `'{c}'`"
  | .stringLit _ => "string literal"
  | .wildcard => "`_`"
  | .hole none => "`_?`"
  | .hole (some s) => s!"`_?{s}`"
  | .lParen => "`(`"
  | .rParen => "`)`"
  | .lBrace => "`{`"
  | .rBrace => "`}`"
  | .lBracket => "`[`"
  | .rBracket => "`]`"
  | .comma => "`,`"
  | .colon => "`:`"
  | .dot => "`.`"
  | .dotDot => "`..`"
  | .backslash => "`\\`"
  | .amp => "`&`"
  | .eq => "`=`"
  | .arrow => "`->`"
  | .fatArrow => "`=>`"
  | .pipe => "`|`"
  | .pipeGt => "`|>`"
  | .plus => "`+`"
  | .minus => "`-`"
  | .star => "`*`"
  | .slash => "`/`"
  | .percent => "`%`"
  | .eqEq => "`==`"
  | .bangEq => "`!=`"
  | .bang => "`!`"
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
  let step := c.utf8Size
  if c == '\n' then
    { offset := p.offset + step, line := p.line + 1, col := 1 }
  else
    { offset := p.offset + step, line := p.line, col := p.col + 1 }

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

private def takeDecDigitsChars (p0 : Pos) (saturateAt? : Option Nat) (cs : List Char) (p : Pos)
    (val : Nat) (chars : List Char) :
    Except LexError (Nat × List Char × List Char × Pos) :=
  match cs with
  | c :: rest =>
    if isDigit c then
      let d := c.toNat - '0'.toNat
      let nextVal :=
        match saturateAt? with
        | some cap => if val > cap then cap + 1 else val * 10 + d
        | none => val * 10 + d
      takeDecDigitsChars p0 saturateAt? rest (advancePos p c) nextVal (c :: chars)
    else if c == '_' then
      let p1 := advancePos p '_'
      match rest with
      | d :: rest' =>
        if isDigit d then
          let dv := d.toNat - '0'.toNat
          let nextVal :=
            match saturateAt? with
            | some cap => if val > cap then cap + 1 else val * 10 + dv
            | none => val * 10 + dv
          takeDecDigitsChars p0 saturateAt? rest' (advancePos p1 d) nextVal (d :: chars)
        else
          .error { span := { startPos := p0, endPos := p1 }, message := "malformed underscore in numeric literal" }
      | [] =>
        .error { span := { startPos := p0, endPos := p1 }, message := "trailing underscore in numeric literal" }
    else
      .ok (val, chars, cs, p)
  | [] => .ok (val, chars, [], p)

private def takeHexDigits (p0 : Pos) (cs : List Char) (p : Pos) (val : Nat) (count : Nat) :
    Except LexError (Nat × Nat × List Char × Pos) :=
  match cs with
  | c :: rest =>
    match hexVal? c with
    | some d => takeHexDigits p0 rest (advancePos p c) (val * 16 + d) (count + 1)
    | none =>
      if c == '_' then
        let p1 := advancePos p '_'
        if count == 0 then
          .error { span := { startPos := p0, endPos := p1 }, message := "leading underscore is not allowed after `0x`" }
        else
          match rest with
          | d :: rest' =>
            match hexVal? d with
            | some dv => takeHexDigits p0 rest' (advancePos p1 d) (val * 16 + dv) (count + 1)
            | none =>
              .error { span := { startPos := p0, endPos := p1 }, message := "malformed underscore in hex literal" }
          | [] =>
            .error { span := { startPos := p0, endPos := p1 }, message := "trailing underscore in hex literal" }
      else
        .ok (val, count, cs, p)
  | [] => .ok (val, count, [], p)

private def buildFloat (intPart : Nat) (intDigitCount : Nat) (fracDigits : List Nat)
    (expSign : Int) (expVal : Nat) : Float :=
  let (mantissa, fracLen) :=
    fracDigits.foldl (fun (m, k) d => (m * 10 + d, k + 1)) (intPart, 0)
  if mantissa == 0 then
    0.0
  else
    let totalExp : Int := expSign * (Int.ofNat expVal) - (Int.ofNat fracLen)
    -- Guard against extreme exponents (IEEE-754 double finite range is ~10^[-324, 308])
    if totalExp > 400 then
      1.0 / 0.0
    else if totalExp + Int.ofNat (intDigitCount + fracLen) < -400 then
      0.0
    else if totalExp >= 0 then
      Float.ofScientific mantissa false totalExp.toNat
    else
      Float.ofScientific mantissa true (-totalExp).toNat

private def takeFracDigits (p0 : Pos) (cs : List Char) (p : Pos) (acc : List Nat) (chars : List Char) :
    Except LexError (List Nat × List Char × List Char × Pos) :=
  match cs with
  | c :: rest =>
    if isDigit c then
      takeFracDigits p0 rest (advancePos p c) ((c.toNat - '0'.toNat) :: acc) (c :: chars)
    else if c == '_' then
      let p1 := advancePos p '_'
      match rest with
      | d :: rest' =>
        if isDigit d then
          takeFracDigits p0 rest' (advancePos p1 d) ((d.toNat - '0'.toNat) :: acc) (d :: chars)
        else
          .error { span := { startPos := p0, endPos := p1 }, message := "malformed underscore in float literal" }
      | [] =>
        .error { span := { startPos := p0, endPos := p1 }, message := "trailing underscore in float literal" }
    else
      .ok (acc.reverse, chars, cs, p)
  | [] => .ok (acc.reverse, chars, [], p)

private def parseFloatSuffix (p0 pEnd : Pos) (raw : String) (f : Float) (rest : List Char) :
    Except LexError (TokKind × List Char × Pos) :=
  match rest with
  | c :: r =>
    if isIdentCont c then
      let (suf, rFinal, pFinal) := takeIdent r (advancePos pEnd c) [c]
      if suf == "f32" then
        let f32 := f.toFloat32
        if f.isNaN || f.isInf || f32.isNaN || f32.isInf then
          .error { span := { startPos := p0, endPos := pFinal }, message := s!"float32 literal `{raw}f32` is not finite" }
        else
          .ok (.float32Lit (raw ++ "f32") f32, rFinal, pFinal)
      else
        .error { span := { startPos := p0, endPos := pFinal }, message := s!"unknown numeric literal suffix `{suf}` on float literal `{raw}{suf}` (valid float suffix: `f32`)" }
    else
      if f.isNaN || f.isInf then
        .error { span := { startPos := p0, endPos := pEnd }, message := s!"float literal `{raw}` is not finite" }
      else
        .ok (.floatLit raw f, rest, pEnd)
  | [] =>
    if f.isNaN || f.isInf then
      .error { span := { startPos := p0, endPos := pEnd }, message := s!"float literal `{raw}` is not finite" }
    else
      .ok (.floatLit raw f, [], pEnd)

private def parseIntSuffix (p0 pEnd : Pos) (val : Nat) (allowFloat32 : Bool) (rest : List Char) :
    Except LexError (TokKind × List Char × Pos) :=
  match rest with
  | c :: r =>
    if isIdentCont c then
      if allowFloat32 && (c == 'e' || c == 'E') then
        .error { span := { startPos := p0, endPos := advancePos pEnd c }, message := "float literals with an exponent require a decimal fractional part (e.g. `1.0e2`)" }
      else
        let (suf, rFinal, pFinal) := takeIdent r (advancePos pEnd c) [c]
        match suf with
        | "i32" => .ok (.fixedIntLit val .i32, rFinal, pFinal)
        | "u32" => .ok (.fixedIntLit val .u32, rFinal, pFinal)
        | "u64" => .ok (.fixedIntLit val .u64, rFinal, pFinal)
        | "u8" => .ok (.fixedIntLit val .u8, rFinal, pFinal)
        | "f32" =>
          if !allowFloat32 then
            .error { span := { startPos := p0, endPos := pFinal }, message := "`f32` suffix is only valid on decimal literals, not hex literals" }
          else
            let f := Float.ofNat val
            let f32 := f.toFloat32
            if f.isNaN || f.isInf || f32.isNaN || f32.isInf then
              .error { span := { startPos := p0, endPos := pFinal }, message := s!"float32 literal `{val}f32` is not finite" }
            else
              .ok (.float32Lit s!"{val}f32" f32, rFinal, pFinal)
        | _ =>
          .error { span := { startPos := p0, endPos := pFinal }, message := s!"unknown numeric literal suffix `{suf}` (valid suffixes: `i32`, `u32`, `u64`, `u8`, `f32`)" }
    else
      .ok (.intLit val, rest, pEnd)
  | [] => .ok (.intLit val, [], pEnd)

private def parseNumber (firstChar : Char) (rest0 : List Char) (p0 p1 : Pos) :
    Except LexError (TokKind × List Char × Pos) := do
  let (intVal, intChars, rest1, p2) <-
    takeDecDigitsChars p0 none rest0 p1 (firstChar.toNat - '0'.toNat) [firstChar]
  let intDigitCount := intChars.length
  let (hasDot, fracDigits, chars2, rest2, p3) <-
    match rest1 with
    | '.' :: d :: r =>
      if isDigit d then
        let pd := advancePos p2 '.'
        let pd1 := advancePos pd d
        let (fdigs, fchars, r', p') <-
          takeFracDigits p0 r pd1 [d.toNat - '0'.toNat] (d :: '.' :: intChars)
        .ok (true, fdigs, fchars, r', p')
      else
        .ok (false, [], intChars, rest1, p2)
    | _ => .ok (false, [], intChars, rest1, p2)
  if hasDot then
    match rest2 with
    | eChar :: r =>
      if eChar == 'e' || eChar == 'E' then
        let pe := advancePos p3 eChar
        let (expSign, chars3, rAfterSign, pSign) :=
          match r with
          | '+' :: r' => (1, '+' :: eChar :: chars2, r', advancePos pe '+')
          | '-' :: r' => (-1, '-' :: eChar :: chars2, r', advancePos pe '-')
          | _ => (1, eChar :: chars2, r, pe)
        match rAfterSign with
        | d :: r' =>
          if isDigit d then
            let pd := advancePos pSign d
            let expCap := max 1000000 (intDigitCount + fracDigits.length + 1000)
            let (expVal, expChars, rFinal, pFinal) <-
              takeDecDigitsChars p0 (some expCap) r' pd (d.toNat - '0'.toNat) (d :: chars3)
            let raw := String.ofList expChars.reverse
            let f := buildFloat intVal intDigitCount fracDigits expSign expVal
            parseFloatSuffix p0 pFinal raw f rFinal
          else
            .error { span := { startPos := p0, endPos := pSign }, message := "expected exponent digits in float literal" }
        | [] =>
          .error { span := { startPos := p0, endPos := pSign }, message := "expected exponent digits in float literal" }
      else
        let raw := String.ofList chars2.reverse
        let f := buildFloat intVal intDigitCount fracDigits 1 0
        parseFloatSuffix p0 p3 raw f rest2
    | [] =>
      let raw := String.ofList chars2.reverse
      let f := buildFloat intVal intDigitCount fracDigits 1 0
      parseFloatSuffix p0 p3 raw f []
  else
    parseIntSuffix p0 p3 intVal true rest2

private def parseCharOrLifetime (cs : List Char) (p0 p1 : Pos) :
    Except LexError (TokKind × List Char × Pos) :=
  match cs with
  | '\\' :: esc :: '\'' :: rest =>
    let p2 := advancePos (advancePos (advancePos p1 '\\') esc) '\''
    match esc with
    | 'n' => .ok (.charLit '\n', rest, p2)
    | 'r' => .ok (.charLit '\r', rest, p2)
    | 't' => .ok (.charLit '\t', rest, p2)
    | '\\' => .ok (.charLit '\\', rest, p2)
    | '\'' => .ok (.charLit '\'', rest, p2)
    | '"' => .ok (.charLit '"', rest, p2)
    | '0' => .ok (.charLit (Char.ofNat 0), rest, p2)
    | other =>
      .error { span := { startPos := p0, endPos := p2 }, message := s!"unknown character escape `\\{other}`" }
  | c :: '\'' :: rest =>
    if c == '\n' || c == '\'' then
      .error { span := { startPos := p0, endPos := advancePos p1 c }, message := "invalid character literal" }
    else
      let p2 := advancePos (advancePos p1 c) '\''
      .ok (.charLit c, rest, p2)
  | c :: rest =>
    -- Lifetime token `'a`, `'b`, `'arena` (when NOT followed by closing `'`)
    if 'a' <= c && c <= 'z' then
      let (ident, rest', p2) := takeIdent rest (advancePos p1 c) [c]
      .ok (.lifetime ident, rest', p2)
    else
      .error { span := { startPos := p0, endPos := p1 }, message := "unterminated or malformed character literal" }
  | [] =>
    .error { span := { startPos := p0, endPos := p1 }, message := "unterminated character literal" }

private def parseStringLit (p0 : Pos) : List Char -> Pos -> List Char ->
    Except LexError (String × List Char × Pos)
  | [], p, _ =>
    .error { span := { startPos := p0, endPos := p }, message := "unterminated string literal" }
  | '"' :: rest, p, acc =>
    .ok (String.ofList acc.reverse, rest, advancePos p '"')
  | '\n' :: _, p, _ =>
    .error { span := { startPos := p0, endPos := p }, message := "unterminated string literal (newline in string)" }
  | '\\' :: esc :: rest, p, acc =>
    let p2 := advancePos (advancePos p '\\') esc
    match esc with
    | 'n' => parseStringLit p0 rest p2 ('\n' :: acc)
    | 'r' => parseStringLit p0 rest p2 ('\r' :: acc)
    | 't' => parseStringLit p0 rest p2 ('\t' :: acc)
    | '\\' => parseStringLit p0 rest p2 ('\\' :: acc)
    | '"' => parseStringLit p0 rest p2 ('"' :: acc)
    | '\'' => parseStringLit p0 rest p2 ('\'' :: acc)
    | '0' => parseStringLit p0 rest p2 (Char.ofNat 0 :: acc)
    | other =>
      .error { span := { startPos := p, endPos := p2 }, message := s!"unknown string escape `\\{other}`" }
  | ['\\'], p, _ =>
    .error { span := { startPos := p0, endPos := advancePos p '\\' }, message := "unterminated escape in string literal" }
  | c :: rest, p, acc =>
    parseStringLit p0 rest (advancePos p c) (c :: acc)

private def keywordOrLower (s : String) : TokKind :=
  match s with
  | "core" => .kwCore
  | "format" => .kwFormat
  | "shell" => .kwShell
  | "ffi" => .kwFfi
  | "module" => .kwModule
  | "exposing" => .kwExposing
  | "import" => .kwImport
  | "as" => .kwAs
  | "data" => .kwData
  | "record" => .kwRecord
  | "linear" => .kwLinear
  | "deriving" => .kwDeriving
  | "partial" => .kwPartial
  | "decreases" => .kwDecreases
  | "foreign" => .kwForeign
  | "copy" => .kwCopy
  | "forall" => .kwForall
  | "let" => .kwLet
  | "in" => .kwIn
  | "try" => .kwTry
  | "defer" => .kwDefer
  | "errdefer" => .kwErrdefer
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
    | '.' :: '.' :: rest =>
      let p' := advancePos (advancePos p '.') '.'
      lexLoop fuel' rest p' (Token.mk .dotDot { startPos := p, endPos := p' } :: acc)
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
    | '=' :: '>' :: rest =>
      let p' := advancePos (advancePos p '=') '>'
      lexLoop fuel' rest p' (Token.mk .fatArrow { startPos := p, endPos := p' } :: acc)
    | '=' :: '=' :: rest =>
      let p' := advancePos (advancePos p '=') '='
      lexLoop fuel' rest p' (Token.mk .eqEq { startPos := p, endPos := p' } :: acc)
    | '!' :: '=' :: rest =>
      let p' := advancePos (advancePos p '!') '='
      lexLoop fuel' rest p' (Token.mk .bangEq { startPos := p, endPos := p' } :: acc)
    | '!' :: rest =>
      let p' := advancePos p '!'
      lexLoop fuel' rest p' (Token.mk .bang { startPos := p, endPos := p' } :: acc)
    | '<' :: '=' :: rest =>
      let p' := advancePos (advancePos p '<') '='
      lexLoop fuel' rest p' (Token.mk .ltEq { startPos := p, endPos := p' } :: acc)
    | '>' :: '=' :: rest =>
      let p' := advancePos (advancePos p '>') '='
      lexLoop fuel' rest p' (Token.mk .gtEq { startPos := p, endPos := p' } :: acc)
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest =>
      let p1 := advancePos (advancePos p '0') 'x'
      match takeHexDigits p rest p1 0 0 with
      | .error e => .error e
      | .ok (val, count, rest', p2) =>
        if count == 0 then
          .error { span := { startPos := p, endPos := p2 }, message := "expected hex digits after `0x`" }
        else
          match parseIntSuffix p p2 val false rest' with
          | .error e => .error e
          | .ok (tokK, rFinal, pFinal) =>
            lexLoop fuel' rFinal pFinal (Token.mk tokK { startPos := p, endPos := pFinal } :: acc)
    | '\'' :: rest =>
      let p1 := advancePos p '\''
      match parseCharOrLifetime rest p p1 with
      | .error e => .error e
      | .ok (tokK, rest', p2) =>
        lexLoop fuel' rest' p2 (Token.mk tokK { startPos := p, endPos := p2 } :: acc)
    | '"' :: rest =>
      let p1 := advancePos p '"'
      match parseStringLit p rest p1 [] with
      | .error e => .error e
      | .ok (strVal, rest', p2) =>
        lexLoop fuel' rest' p2 (Token.mk (.stringLit strVal) { startPos := p, endPos := p2 } :: acc)
    | c :: rest =>
      let p1 := advancePos p c
      match c with
      | '(' => lexLoop fuel' rest p1 (Token.mk .lParen { startPos := p, endPos := p1 } :: acc)
      | ')' => lexLoop fuel' rest p1 (Token.mk .rParen { startPos := p, endPos := p1 } :: acc)
      | '{' => lexLoop fuel' rest p1 (Token.mk .lBrace { startPos := p, endPos := p1 } :: acc)
      | '}' => lexLoop fuel' rest p1 (Token.mk .rBrace { startPos := p, endPos := p1 } :: acc)
      | '[' => lexLoop fuel' rest p1 (Token.mk .lBracket { startPos := p, endPos := p1 } :: acc)
      | ']' => lexLoop fuel' rest p1 (Token.mk .rBracket { startPos := p, endPos := p1 } :: acc)
      | ',' => lexLoop fuel' rest p1 (Token.mk .comma { startPos := p, endPos := p1 } :: acc)
      | ':' => lexLoop fuel' rest p1 (Token.mk .colon { startPos := p, endPos := p1 } :: acc)
      | '.' => lexLoop fuel' rest p1 (Token.mk .dot { startPos := p, endPos := p1 } :: acc)
      | '\\' => lexLoop fuel' rest p1 (Token.mk .backslash { startPos := p, endPos := p1 } :: acc)
      | '&' => lexLoop fuel' rest p1 (Token.mk .amp { startPos := p, endPos := p1 } :: acc)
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
          match parseNumber c rest p p1 with
          | .error e => .error e
          | .ok (tokK, rest', p2) =>
            lexLoop fuel' rest' p2 (Token.mk tokK { startPos := p, endPos := p2 } :: acc)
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
