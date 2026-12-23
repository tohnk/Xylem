import Xylem.Core.Ast
import Xylem.Core.Int64
import Xylem.Core.Layout

namespace Xylem.Core

/-!
Recursive-descent + precedence-climbing parser for Xylem v1 (Milestone 1).
Pure and total (explicit fuel proportional to token count; zero `partial`).
Enforces:
  - Fixed operator precedence (SPEC.md Section 1)
  - Non-associative comparison operators (`a == b == c` rejected)
  - Single branching construct (`case <expr> of` + scrutinee-less `case | ...`)
  - Exact `Int` literal bounds (`i64Min` via unary `-9223372036854775808`)
  - Data-first syntactic `|>` desugaring
-/

structure ParseError where
  span : Span
  message : String
  deriving Repr, BEq

private structure PState where
  tokens : Array Token
  pos : Nat

private abbrev PResult (α : Type) := Except ParseError (α × PState)

private def PState.peek (st : PState) : Token :=
  if h : st.pos < st.tokens.size then
    st.tokens[st.pos]
  else
    let fallbackPos : Pos := { offset := 0, line := 1, col := 1 }
    Token.mk .eof (Span.point fallbackPos)

private def PState.peekAt (st : PState) (delta : Nat) : Token :=
  let idx := st.pos + delta
  if h : idx < st.tokens.size then
    st.tokens[idx]
  else
    st.peek

private def PState.advance (st : PState) : Token × PState :=
  (st.peek, { st with pos := st.pos + 1 })

private def expectTok (k : TokKind) (st : PState) : PResult Token :=
  let tok := st.peek
  if tok.kind == k then
    .ok (tok, { st with pos := st.pos + 1 })
  else
    .error { span := tok.span, message := s!"expected {k.describe}, got {tok.kind.describe}" }

private def skipSemis (fuel : Nat) (st : PState) : PState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    if st.peek.kind == .vSemi then
      skipSemis fuel' { st with pos := st.pos + 1 }
    else
      st

private def parseTyAtom (fuel : Nat) (st : PState) : PResult TyExpr :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    let tok := st.peek
    match tok.kind with
    | .upperIdent name =>
      .ok (.name name tok.span, { st with pos := st.pos + 1 })
    | .lParen =>
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == .rParen then
        let rp := st1.peek
        .ok (.unit (Span.merge tok.span rp.span), { st1 with pos := st1.pos + 1 })
      else
        match parseTyExpr fuel' st1 with
        | .error e => .error e
        | .ok (ty, st2) =>
          match expectTok .rParen st2 with
          | .error e => .error e
          | .ok (_, st3) => .ok (ty, st3)
    | _ =>
      .error { span := tok.span, message := s!"expected type, got {tok.kind.describe}" }
where
  parseTyExpr (fuel : Nat) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseTyAtom fuel' st with
      | .error e => .error e
      | .ok (lhs, st1) =>
        if st1.peek.kind == .arrow then
          let st2 := { st1 with pos := st1.pos + 1 }
          match parseTyExpr fuel' st2 with
          | .error e => .error e
          | .ok (rhs, st3) =>
            .ok (.arrow lhs rhs (Span.merge lhs.span rhs.span), st3)
        else
          .ok (lhs, st1)

private def parsePat (st : PState) : PResult Pat :=
  let tok := st.peek
  match tok.kind with
  | .wildcard => .ok (.wild tok.span, { st with pos := st.pos + 1 })
  | .lowerIdent name => .ok (.var name tok.span, { st with pos := st.pos + 1 })
  | .kwTrue => .ok (.boolLit true tok.span, { st with pos := st.pos + 1 })
  | .kwFalse => .ok (.boolLit false tok.span, { st with pos := st.pos + 1 })
  | .intLit n =>
    if Int.ofNat n <= i64Max then
      .ok (.intLit (Int.ofNat n) tok.span, { st with pos := st.pos + 1 })
    else
      .error { span := tok.span, message := s!"integer pattern `{n}` exceeds signed 64-bit range" }
  | .minus =>
    let st1 := { st with pos := st.pos + 1 }
    match st1.peek.kind with
    | .intLit n =>
      let negVal : Int := -(Int.ofNat n)
      if inI64Range negVal then
        .ok (.intLit negVal (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
      else
        .error { span := Span.merge tok.span st1.peek.span, message := s!"integer pattern `-{n}` exceeds signed 64-bit range" }
    | _ =>
      .error { span := st1.peek.span, message := s!"expected integer literal after `-` in pattern, got {st1.peek.kind.describe}" }
  | .lParen =>
    let st1 := { st with pos := st.pos + 1 }
    if st1.peek.kind == .rParen then
      let rp := st1.peek
      .ok (.unitLit (Span.merge tok.span rp.span), { st1 with pos := st1.pos + 1 })
    else
      .error { span := st1.peek.span, message := s!"expected `)` for unit pattern `()`, got {st1.peek.kind.describe}" }
  | _ =>
    .error { span := tok.span, message := s!"expected pattern, got {tok.kind.describe}" }

private def canStartAtom (k : TokKind) : Bool :=
  match k with
  | .intLit _ | .kwTrue | .kwFalse | .lowerIdent _ | .hole _ | .lParen => true
  | _ => false

/-- Precedence and associativity table from SPEC.md Section 1.
    Returns `(prec, isRightAssoc, isNonAssoc, binOp)`. -/
private def binOpInfo? : TokKind -> Option (Nat × Bool × Bool × BinOp)
  | .pipePipe => some (1, true, false, .or)
  | .ampAmp => some (2, true, false, .and)
  | .eqEq => some (3, false, true, .eq)
  | .bangEq => some (3, false, true, .neq)
  | .lt => some (3, false, true, .lt)
  | .ltEq => some (3, false, true, .le)
  | .gt => some (3, false, true, .gt)
  | .gtEq => some (3, false, true, .ge)
  | .pipeGt => some (4, false, false, .pipe)
  | .plus => some (5, false, false, .add)
  | .minus => some (5, false, false, .sub)
  | .star => some (6, false, false, .mul)
  | .slash => some (6, false, false, .div)
  | .percent => some (6, false, false, .mod)
  | _ => none

/-- Syntactic data-first `|>` desugaring (SPEC.md Section 2.3):
    `lhs |> f a b` => `f lhs a b`, `lhs |> f` => `f lhs`, `lhs |> not` => `not lhs`. -/
private def desugarPipe (lhs rhs : Expr) (span : Span) : Expr :=
  let rec collectApp (e : Expr) (acc : List Expr) : Expr × List Expr :=
    match e with
    | .app f a _ => collectApp f (a :: acc)
    | other => (other, acc)
  let (head, args) := collectApp rhs []
  match head, args with
  | .var "not" _, [] => Expr.unary .not lhs span
  | _, [] => Expr.app head lhs span
  | _, _ =>
    let firstApp := Expr.app head lhs (Span.merge head.span lhs.span)
    args.foldl (fun acc arg => Expr.app acc arg (Span.merge acc.span arg.span)) firstApp

mutual
  private def parseExpr (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .kwLet => parseLet fuel' st
      | .kwCase => parseCase fuel' st
      | _ => parseBinExpr fuel' 1 st

  private def parseLet (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let letTok := st.peek
      let st1 := { st with pos := st.pos + 1 }
      match expectTok .vOpen st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        match parseLetBinds fuel' st2 [] with
        | .error e => .error e
        | .ok (binds, st3) =>
          if binds.isEmpty then
            .error { span := letTok.span, message := "`let` block must contain at least one binding" }
          else
            match expectTok .kwIn st3 with
            | .error e => .error e
            | .ok (_, st4) =>
              match parseExpr fuel' st4 with
              | .error e => .error e
              | .ok (body, st5) =>
                .ok (.letIn binds body (Span.merge letTok.span body.span), st5)

  private def parseLetBinds (fuel : Nat) (st : PState) (acc : List LetBind) : PResult (List LetBind) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let st1 := skipSemis fuel' st
      if st1.peek.kind == .vClose then
        .ok (acc.reverse, { st1 with pos := st1.pos + 1 })
      else
        match parsePat st1 with
        | .error e => .error e
        | .ok (pat, st2) =>
          match expectTok .eq st2 with
          | .error e => .error e
          | .ok (_, st3) =>
            match parseExpr fuel' st3 with
            | .error e => .error e
            | .ok (rhs, st4) =>
              let bind : LetBind := { pat := pat, rhs := rhs, span := Span.merge pat.span rhs.span }
              parseLetBinds fuel' st4 (bind :: acc)

  private def parseCase (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let caseTok := st.peek
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == .vOpen then
        -- Scrutinee-less `case | cond -> expr | otherwise -> expr`
        let st2 := { st1 with pos := st1.pos + 1 }
        match parseGuardBlock fuel' st2 [] with
        | .error e => .error e
        | .ok (guards, st3) =>
          match expectTok .vClose st3 with
          | .error e => .error e
          | .ok (closeTok, st4) =>
            if guards.isEmpty then
              .error { span := caseTok.span, message := "guard `case` must contain at least one branch" }
            else
              let endSpan := match guards.getLast? with | some g => g.span | none => closeTok.span
              .ok (.caseGuards guards (Span.merge caseTok.span endSpan), st4)
      else
        match parseExpr fuel' st1 with
        | .error e => .error e
        | .ok (scrut, st2) =>
          match expectTok .kwOf st2 with
          | .error e => .error e
          | .ok (_, st3) =>
            match expectTok .vOpen st3 with
            | .error e => .error e
            | .ok (_, st4) =>
              match parseCaseArms fuel' st4 [] with
              | .error e => .error e
              | .ok (arms, st5) =>
                if arms.isEmpty then
                  .error { span := caseTok.span, message := "`case` expression must contain at least one arm" }
                else
                  let endSpan := match arms.getLast? with | some a => a.span | none => scrut.span
                  .ok (.caseOf scrut arms (Span.merge caseTok.span endSpan), st5)

  private def parseCaseArms (fuel : Nat) (st : PState) (acc : List CaseArm) : PResult (List CaseArm) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let st1 := skipSemis fuel' st
      if st1.peek.kind == .vClose then
        .ok (acc.reverse, { st1 with pos := st1.pos + 1 })
      else
        match parsePat st1 with
        | .error e => .error e
        | .ok (pat, st2) =>
          if st2.peek.kind == .arrow then
            let st3 := { st2 with pos := st2.pos + 1 }
            match parseExpr fuel' st3 with
            | .error e => .error e
            | .ok (body, st4) =>
              let arm : CaseArm :=
                { pat := pat, guards := [], body := some body, span := Span.merge pat.span body.span }
              parseCaseArms fuel' st4 (arm :: acc)
          else if st2.peek.kind == .pipe then
            match parseGuardBlock fuel' st2 [] with
            | .error e => .error e
            | .ok (guards, st3) =>
              let endSpan := match guards.getLast? with | some g => g.span | none => pat.span
              let arm : CaseArm :=
                { pat := pat, guards := guards, body := none, span := Span.merge pat.span endSpan }
              parseCaseArms fuel' st3 (arm :: acc)
          else
            .error { span := st2.peek.span, message := s!"expected `->` or `|` guard in `case` arm, got {st2.peek.kind.describe}" }

  private def parseGuardBlock (fuel : Nat) (st : PState) (acc : List GuardBranch) :
      PResult (List GuardBranch) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let st1 := skipSemis fuel' st
      if st1.peek.kind != .pipe then
        .ok (acc.reverse, st1)
      else
        let pipeTok := st1.peek
        let st2 := { st1 with pos := st1.pos + 1 }
        if st2.peek.kind == .kwOtherwise then
          let st3 := { st2 with pos := st2.pos + 1 }
          match expectTok .arrow st3 with
          | .error e => .error e
          | .ok (_, st4) =>
            match parseExpr fuel' st4 with
            | .error e => .error e
            | .ok (body, st5) =>
              let br : GuardBranch := { cond := none, body := body, span := Span.merge pipeTok.span body.span }
              parseGuardBlock fuel' st5 (br :: acc)
        else
          match parseExpr fuel' st2 with
          | .error e => .error e
          | .ok (cond, st3) =>
            match expectTok .arrow st3 with
            | .error e => .error e
            | .ok (_, st4) =>
              match parseExpr fuel' st4 with
              | .error e => .error e
              | .ok (body, st5) =>
                let br : GuardBranch := { cond := some cond, body := body, span := Span.merge pipeTok.span body.span }
                parseGuardBlock fuel' st5 (br :: acc)

  private def parseBinExpr (fuel : Nat) (minPrec : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseUnary fuel' st with
      | .error e => .error e
      | .ok (lhs, st1) =>
        parseBinLoop fuel' minPrec false lhs st1

  private def parseBinLoop (fuel : Nat) (minPrec : Nat) (sawNonAssocAtMin : Bool)
      (lhs : Expr) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match binOpInfo? st.peek.kind with
      | none => .ok (lhs, st)
      | some (prec, isRight, isNonAssoc, op) =>
        if prec < minPrec then
          .ok (lhs, st)
        else if isNonAssoc && sawNonAssocAtMin && prec == minPrec then
          .error { span := st.peek.span, message := s!"comparison operator {st.peek.kind.describe} is non-associative; use parentheses or `&&`" }
        else
          let opTok := st.peek
          let st1 := { st with pos := st.pos + 1 }
          let nextMin :=
            if isRight then prec
            else if isNonAssoc then prec + 1
            else prec + 1
          match parseBinExpr fuel' nextMin st1 with
          | .error e => .error e
          | .ok (rhs, st2) =>
            let combinedSpan := Span.merge lhs.span rhs.span
            let nextExpr :=
              match op with
              | .pipe => desugarPipe lhs rhs combinedSpan
              | _ => Expr.binary op lhs rhs combinedSpan
            -- If this operator was non-associative, forbid chaining another operator of the same precedence.
            if isNonAssoc then
              match binOpInfo? st2.peek.kind with
              | some (p2, _, true, _) =>
                if p2 == prec then
                  .error { span := st2.peek.span, message := s!"comparison operator {st2.peek.kind.describe} is non-associative after {opTok.kind.describe}" }
                else
                  parseBinLoop fuel' minPrec false nextExpr st2
              | _ => parseBinLoop fuel' minPrec false nextExpr st2
            else
              parseBinLoop fuel' minPrec sawNonAssocAtMin nextExpr st2

  private def parseUnary (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let tok := st.peek
      match tok.kind with
      | .minus =>
        let st1 := { st with pos := st.pos + 1 }
        -- Special-case `-9223372036854775808` (`i64Min`) directly so it does not overflow positive `i64Max`.
        match st1.peek.kind with
        | .intLit n =>
          let nextAfter := st1.peekAt 1
          if !canStartAtom nextAfter.kind then
            let negVal : Int := -(Int.ofNat n)
            if inI64Range negVal then
              .ok (.intLit negVal (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
            else
              .error { span := Span.merge tok.span st1.peek.span, message := s!"integer literal `-{n}` exceeds signed 64-bit range" }
          else
            match parseUnary fuel' st1 with
            | .error e => .error e
            | .ok (arg, st2) => .ok (.unary .neg arg (Span.merge tok.span arg.span), st2)
        | _ =>
          match parseUnary fuel' st1 with
          | .error e => .error e
          | .ok (arg, st2) => .ok (.unary .neg arg (Span.merge tok.span arg.span), st2)
      | _ => parseApp fuel' st

  private def parseApp (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == .kwNot then
        let notTok := st.peek
        let st1 := { st with pos := st.pos + 1 }
        if canStartAtom st1.peek.kind then
          match parseAtom fuel' st1 with
          | .error e => .error e
          | .ok (arg, st2) => .ok (.unary .not arg (Span.merge notTok.span arg.span), st2)
        else
          -- Allow `flag |> not` as a bare pipe target (desugared by `desugarPipe`)
          .ok (.var "not" notTok.span, st1)
      else
        match parseAtom fuel' st with
        | .error e => .error e
        | .ok (fn, st1) => parseAppLoop fuel' fn st1

  private def parseAppLoop (fuel : Nat) (fn : Expr) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if canStartAtom st.peek.kind then
        match parseAtom fuel' st with
        | .error e => .error e
        | .ok (arg, st1) =>
          parseAppLoop fuel' (.app fn arg (Span.merge fn.span arg.span)) st1
      else
        .ok (fn, st)

  private def parseAtom (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let tok := st.peek
      match tok.kind with
      | .intLit n =>
        if Int.ofNat n <= i64Max then
          .ok (.intLit (Int.ofNat n) tok.span, { st with pos := st.pos + 1 })
        else
          .error { span := tok.span, message := s!"integer literal `{n}` exceeds signed 64-bit range (max {i64Max})" }
      | .kwTrue => .ok (.boolLit true tok.span, { st with pos := st.pos + 1 })
      | .kwFalse => .ok (.boolLit false tok.span, { st with pos := st.pos + 1 })
      | .lowerIdent name => .ok (.var name tok.span, { st with pos := st.pos + 1 })
      | .hole lbl => .ok (.hole lbl tok.span, { st with pos := st.pos + 1 })
      | .lParen =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == .rParen then
          let rp := st1.peek
          .ok (.unitLit (Span.merge tok.span rp.span), { st1 with pos := st1.pos + 1 })
        else
          match parseExpr fuel' st1 with
          | .error e => .error e
          | .ok (e, st2) =>
            match expectTok .rParen st2 with
            | .error err => .error err
            | .ok (_, st3) => .ok (e, st3)
      | _ =>
        .error { span := tok.span, message := s!"expected expression, got {tok.kind.describe}" }
end

private def parseModuleName (fuel : Nat) (st : PState) (acc : List String) : PResult String :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    match st.peek.kind with
    | .upperIdent seg =>
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == .dot then
        parseModuleName fuel' { st1 with pos := st1.pos + 1 } (seg :: acc)
      else
        .ok (String.intercalate "." (seg :: acc).reverse, st1)
    | _ =>
      .error { span := st.peek.span, message := s!"expected module name segment, got {st.peek.kind.describe}" }

private def parseExportList (fuel : Nat) (st : PState) (acc : List ExportItem) : PResult (List ExportItem) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    if st.peek.kind == .rParen then
      .ok (acc.reverse, { st with pos := st.pos + 1 })
    else
      match st.peek.kind with
      | .lowerIdent name =>
        let item : ExportItem := { name := name, span := st.peek.span }
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == .comma then
          parseExportList fuel' { st1 with pos := st1.pos + 1 } (item :: acc)
        else
          match expectTok .rParen st1 with
          | .error e => .error e
          | .ok (_, st2) => .ok ((item :: acc).reverse, st2)
      | _ =>
        .error { span := st.peek.span, message := s!"expected exported name, got {st.peek.kind.describe}" }

private def parseParams (fuel : Nat) (st : PState) (acc : List Pat) : PResult (List Pat) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    if st.peek.kind == .eq then
      .ok (acc.reverse, { st with pos := st.pos + 1 })
    else
      match parsePat st with
      | .error e => .error e
      | .ok (pat, st1) => parseParams fuel' st1 (pat :: acc)

private def parseDecl (fuel : Nat) (st : PState) : PResult Decl :=
  let tok := st.peek
  match tok.kind with
  | .lowerIdent name =>
    let st1 := { st with pos := st.pos + 1 }
    if st1.peek.kind == .colon then
      let st2 := { st1 with pos := st1.pos + 1 }
      match parseTyAtom.parseTyExpr fuel st2 with
      | .error e => .error e
      | .ok (ty, st3) =>
        .ok (.sig { name := name, ty := ty, span := Span.merge tok.span ty.span }, st3)
    else
      match parseParams fuel st1 [] with
      | .error e => .error e
      | .ok (params, st2) =>
        match parseExpr fuel st2 with
        | .error e => .error e
        | .ok (body, st3) =>
          .ok (.fn { name := name, params := params, body := body, span := Span.merge tok.span body.span }, st3)
  | _ =>
    .error { span := tok.span, message := s!"expected top-level declaration, got {tok.kind.describe}" }

private def parseDecls (fuel : Nat) (st : PState) (acc : List Decl) : PResult (List Decl) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    let st1 := skipSemis fuel' st
    if st1.peek.kind == .eof then
      .ok (acc.reverse, st1)
    else
      match parseDecl fuel' st1 with
      | .error e => .error e
      | .ok (d, st2) => parseDecls fuel' st2 (d :: acc)

def parseTokens (tokens : List Token) : Except ParseError Module := do
  let laidOut := insertLayout tokens
  let arr := laidOut.toArray
  let fuel := arr.size * 6 + 64
  let st0 : PState := { tokens := arr, pos := 0 }
  let st0 := skipSemis fuel st0
  let layerTok := st0.peek
  let (layer, st1) <-
    match layerTok.kind with
    | .kwCore => .ok (Layer.core, { st0 with pos := st0.pos + 1 })
    | .kwPure => .ok (Layer.pure, { st0 with pos := st0.pos + 1 })
    | .kwShell => .ok (Layer.shell, { st0 with pos := st0.pos + 1 })
    | .kwFfi => .ok (Layer.ffi, { st0 with pos := st0.pos + 1 })
    | _ => .error { span := layerTok.span, message := s!"module must begin with a layer keyword (`core`, `pure`, `shell`, or `ffi`), got {layerTok.kind.describe}" }
  let (_, st2) <- expectTok .kwModule st1
  let (modName, st3) <- parseModuleName fuel st2 []
  let (_, st4) <- expectTok .kwExposing st3
  let (_, st5) <- expectTok .lParen st4
  let (exports, st6) <- parseExportList fuel st5 []
  let (decls, st7) <- parseDecls fuel st6 []
  let endSpan := st7.peek.span
  return {
    layer := layer
    name := modName
    exports := exports
    decls := decls
    span := Span.merge layerTok.span endSpan
  }

def parse (source : String) : Except ParseError Module :=
  match lex source with
  | .error e => .error { span := e.span, message := e.message }
  | .ok toks => parseTokens toks

end Xylem.Core
