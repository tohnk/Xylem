import Xylem.Core.Ast
import Xylem.Core.Int64
import Xylem.Core.Layout

namespace Xylem.Core

/-!
Recursive-descent + precedence-climbing parser for Xylem v1 (Milestone 2).
Pure and total (explicit fuel proportional to token count; zero `partial`).
Supports:
  - `data` ADT declarations & `record` nominal record declarations with `deriving (Eq, Ord)`
  - Generic type expressions (`Maybe a`, `(a, b)`, `(a -> b) -> a -> b`)
  - Nested patterns (constructors, nominal records with punning & `..`, tuples, literals)
  - Explicit lambdas `\x y -> expr`, tuples, record literals/updates (nested paths), field access
  - Qualified calls (`Float.add`, `Point.compare`), finite `Float` & `Char` literals
  - Fixed SPEC precedence, non-associative comparisons, data-first `|>`, single branching `case`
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
    if st.peek.kind == TokKind.vSemi then
      skipSemis fuel' { st with pos := st.pos + 1 }
    else
      st

private def canStartTyAtom (k : TokKind) : Bool :=
  match k with
  | .upperIdent _ | .lowerIdent _ | .lParen => true
  | _ => false

mutual
  private def parseTyAtom (fuel : Nat) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let tok := st.peek
      match tok.kind with
      | .upperIdent name =>
        .ok (.con name [] tok.span, { st with pos := st.pos + 1 })
      | .lowerIdent name =>
        .ok (.var name tok.span, { st with pos := st.pos + 1 })
      | .lParen =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.rParen then
          let rp := st1.peek
          .ok (.unit (Span.merge tok.span rp.span), { st1 with pos := st1.pos + 1 })
        else
          match parseTyExpr fuel' st1 with
          | .error e => .error e
          | .ok (firstTy, st2) =>
            if st2.peek.kind == TokKind.comma then
              parseTyTupleRest fuel' tok.span [firstTy] { st2 with pos := st2.pos + 1 }
            else
              match expectTok .rParen st2 with
              | .error e => .error e
              | .ok (rp, st3) => .ok (.paren firstTy (Span.merge tok.span rp.span), st3)
      | _ =>
        .error { span := tok.span, message := s!"expected type, got {tok.kind.describe}" }

  private def parseTyTupleRest (fuel : Nat) (startSpan : Span) (acc : List TyExpr) (st : PState) :
      PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseTyExpr fuel' st with
      | .error e => .error e
      | .ok (t, st1) =>
        let acc' := t :: acc
        if st1.peek.kind == TokKind.comma then
          parseTyTupleRest fuel' startSpan acc' { st1 with pos := st1.pos + 1 }
        else
          match expectTok .rParen st1 with
          | .error e => .error e
          | .ok (rp, st2) => .ok (.tuple acc'.reverse (Span.merge startSpan rp.span), st2)

  private def parseTyApp (fuel : Nat) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .upperIdent name =>
        let startSp := st.peek.span
        let st1 := { st with pos := st.pos + 1 }
        parseTyConArgs fuel' name startSp [] st1
      | _ => parseTyAtom fuel' st

  private def parseTyConArgs (fuel : Nat) (name : String) (startSp : Span)
      (acc : List TyExpr) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if canStartTyAtom st.peek.kind then
        match parseTyAtom fuel' st with
        | .error e => .error e
        | .ok (arg, st1) => parseTyConArgs fuel' name startSp (arg :: acc) st1
      else
        let args := acc.reverse
        let endSp := match args.getLast? with | some a => a.span | none => startSp
        .ok (.con name args (Span.merge startSp endSp), st)

  private def parseTyExpr (fuel : Nat) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseTyApp fuel' st with
      | .error e => .error e
      | .ok (lhs, st1) =>
        if st1.peek.kind == TokKind.arrow then
          let st2 := { st1 with pos := st1.pos + 1 }
          match parseTyExpr fuel' st2 with
          | .error e => .error e
          | .ok (rhs, st3) =>
            .ok (.arrow lhs rhs (Span.merge lhs.span rhs.span), st3)
        else
          .ok (lhs, st1)
end

private def canStartPatAtom (k : TokKind) : Bool :=
  match k with
  | .wildcard | .lowerIdent _ | .upperIdent _ | .kwTrue | .kwFalse
  | .intLit _ | .charLit _ | .lParen => true
  | _ => false

mutual
  private def parsePatAtom (fuel : Nat) (st : PState) : PResult Pat :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let tok := st.peek
      match tok.kind with
      | .wildcard => .ok (.wild tok.span, { st with pos := st.pos + 1 })
      | .lowerIdent name => .ok (.var name tok.span, { st with pos := st.pos + 1 })
      | .kwTrue => .ok (.boolLit true tok.span, { st with pos := st.pos + 1 })
      | .kwFalse => .ok (.boolLit false tok.span, { st with pos := st.pos + 1 })
      | .charLit c => .ok (.charLit c tok.span, { st with pos := st.pos + 1 })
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
      | .upperIdent name =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.lBrace then
          parseRecordPat fuel' name tok.span { st1 with pos := st1.pos + 1 } []
        else
          .ok (.ctor name [] tok.span, st1)
      | .lParen =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.rParen then
          let rp := st1.peek
          .ok (.unitLit (Span.merge tok.span rp.span), { st1 with pos := st1.pos + 1 })
        else
          match parsePat fuel' st1 with
          | .error e => .error e
          | .ok (firstP, st2) =>
            if st2.peek.kind == TokKind.comma then
              parsePatTupleRest fuel' tok.span [firstP] { st2 with pos := st2.pos + 1 }
            else
              match expectTok .rParen st2 with
              | .error e => .error e
              | .ok (_, st3) => .ok (firstP, st3)
      | _ =>
        .error { span := tok.span, message := s!"expected pattern, got {tok.kind.describe}" }

  private def parsePatTupleRest (fuel : Nat) (startSpan : Span) (acc : List Pat) (st : PState) :
      PResult Pat :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parsePat fuel' st with
      | .error e => .error e
      | .ok (p, st1) =>
        let acc' := p :: acc
        if st1.peek.kind == TokKind.comma then
          parsePatTupleRest fuel' startSpan acc' { st1 with pos := st1.pos + 1 }
        else
          match expectTok .rParen st1 with
          | .error e => .error e
          | .ok (rp, st2) => .ok (.tuple acc'.reverse (Span.merge startSpan rp.span), st2)

  private def parseRecordPat (fuel : Nat) (typeName : String) (startSpan : Span) (st : PState)
      (acc : List (String × Pat)) : PResult Pat :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.rBrace then
        let rb := st.peek
        .ok (.record typeName acc.reverse false (Span.merge startSpan rb.span), { st with pos := st.pos + 1 })
      else if st.peek.kind == TokKind.dotDot then
        let st1 := { st with pos := st.pos + 1 }
        match expectTok .rBrace st1 with
        | .error e => .error e
        | .ok (rb, st2) =>
          .ok (.record typeName acc.reverse true (Span.merge startSpan rb.span), st2)
      else
        match st.peek.kind with
        | .lowerIdent fieldName =>
          let fTok := st.peek
          let st1 := { st with pos := st.pos + 1 }
          let patRes : PResult Pat :=
            if st1.peek.kind == TokKind.eq then
              parsePat fuel' { st1 with pos := st1.pos + 1 }
            else
              -- Field punning: `User { name }` == `User { name = name }`
              .ok (.var fieldName fTok.span, st1)
          match patRes with
          | .error e => .error e
          | .ok (fPat, st2) =>
            let acc' := (fieldName, fPat) :: acc
            if st2.peek.kind == TokKind.comma then
              parseRecordPat fuel' typeName startSpan { st2 with pos := st2.pos + 1 } acc'
            else
              match expectTok .rBrace st2 with
              | .error e => .error e
              | .ok (rb, st3) =>
                .ok (.record typeName acc'.reverse false (Span.merge startSpan rb.span), st3)
        | _ =>
          .error { span := st.peek.span, message := s!"expected record field name or `..`, got {st.peek.kind.describe}" }

  private def parsePat (fuel : Nat) (st : PState) : PResult Pat :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .upperIdent name =>
        let startSp := st.peek.span
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.lBrace then
          parseRecordPat fuel' name startSp { st1 with pos := st1.pos + 1 } []
        else
          parseCtorPatArgs fuel' name startSp [] st1
      | _ => parsePatAtom fuel' st

  private def parseCtorPatArgs (fuel : Nat) (name : String) (startSp : Span)
      (acc : List Pat) (st : PState) : PResult Pat :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if canStartPatAtom st.peek.kind then
        match parsePatAtom fuel' st with
        | .error e => .error e
        | .ok (arg, st1) => parseCtorPatArgs fuel' name startSp (arg :: acc) st1
      else
        let args := acc.reverse
        let endSp := match args.getLast? with | some a => a.span | none => startSp
        .ok (.ctor name args (Span.merge startSp endSp), st)
end

private def canStartAtom (k : TokKind) : Bool :=
  match k with
  | .intLit _ | .floatLit _ _ | .charLit _ | .kwTrue | .kwFalse
  | .lowerIdent _ | .upperIdent _ | .hole _ | .lParen | .lBrace => true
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

private def parseFieldPath (fuel : Nat) (st : PState) (acc : List String) : PResult (List String) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    match st.peek.kind with
    | .lowerIdent seg =>
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == TokKind.dot then
        parseFieldPath fuel' { st1 with pos := st1.pos + 1 } (seg :: acc)
      else
        .ok ((seg :: acc).reverse, st1)
    | _ =>
      .error { span := st.peek.span, message := s!"expected field name in record update path, got {st.peek.kind.describe}" }

mutual
  private def parseExpr (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .kwLet => parseLet fuel' st
      | .kwCase => parseCase fuel' st
      | .backslash => parseLambda fuel' st
      | _ => parseBinExpr fuel' 1 st

  private def parseLambda (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let bsTok := st.peek
      let st1 := { st with pos := st.pos + 1 }
      match parseLambdaParams fuel' st1 [] with
      | .error e => .error e
      | .ok (params, st2) =>
        if params.isEmpty then
          .error { span := bsTok.span, message := "lambda must have at least one parameter before `->`" }
        else
          match parseExpr fuel' st2 with
          | .error e => .error e
          | .ok (body, st3) =>
            .ok (.lambda params body (Span.merge bsTok.span body.span), st3)

  private def parseLambdaParams (fuel : Nat) (st : PState) (acc : List Pat) : PResult (List Pat) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.arrow then
        .ok (acc.reverse, { st with pos := st.pos + 1 })
      else
        match parsePatAtom fuel' st with
        | .error e => .error e
        | .ok (p, st1) => parseLambdaParams fuel' st1 (p :: acc)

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
      if st1.peek.kind == TokKind.vClose then
        .ok (acc.reverse, { st1 with pos := st1.pos + 1 })
      else
        match parsePat fuel' st1 with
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
      if st1.peek.kind == TokKind.vOpen then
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
      if st1.peek.kind == TokKind.vClose then
        .ok (acc.reverse, { st1 with pos := st1.pos + 1 })
      else
        match parsePat fuel' st1 with
        | .error e => .error e
        | .ok (pat, st2) =>
          if st2.peek.kind == TokKind.arrow then
            let st3 := { st2 with pos := st2.pos + 1 }
            match parseExpr fuel' st3 with
            | .error e => .error e
            | .ok (body, st4) =>
              let arm : CaseArm :=
                { pat := pat, guards := [], body := some body, span := Span.merge pat.span body.span }
              parseCaseArms fuel' st4 (arm :: acc)
          else if st2.peek.kind == TokKind.pipe then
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
      if st1.peek.kind != TokKind.pipe then
        .ok (acc.reverse, st1)
      else
        let pipeTok := st1.peek
        let st2 := { st1 with pos := st1.pos + 1 }
        if st2.peek.kind == TokKind.kwOtherwise then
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
            else prec + 1
          match parseBinExpr fuel' nextMin st1 with
          | .error e => .error e
          | .ok (rhs, st2) =>
            let combinedSpan := Span.merge lhs.span rhs.span
            let nextExpr :=
              match op with
              | .pipe => desugarPipe lhs rhs combinedSpan
              | _ => Expr.binary op lhs rhs combinedSpan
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
        match st1.peek.kind with
        | .intLit n =>
          let nextAfter := st1.peekAt 1
          if !canStartAtom nextAfter.kind && nextAfter.kind != TokKind.dot then
            let negVal : Int := -(Int.ofNat n)
            if inI64Range negVal then
              .ok (.intLit negVal (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
            else
              .error { span := Span.merge tok.span st1.peek.span, message := s!"integer literal `-{n}` exceeds signed 64-bit range" }
          else
            match parseUnary fuel' st1 with
            | .error e => .error e
            | .ok (arg, st2) => .ok (.unary .neg arg (Span.merge tok.span arg.span), st2)
        | .floatLit _ f =>
          let nextAfter := st1.peekAt 1
          if !canStartAtom nextAfter.kind && nextAfter.kind != TokKind.dot then
            .ok (.floatLit (-f) (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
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
      if st.peek.kind == TokKind.kwNot then
        let notTok := st.peek
        let st1 := { st with pos := st.pos + 1 }
        if canStartAtom st1.peek.kind then
          match parsePostfix fuel' st1 with
          | .error e => .error e
          | .ok (arg, st2) => .ok (.unary .not arg (Span.merge notTok.span arg.span), st2)
        else
          .ok (.var "not" notTok.span, st1)
      else
        match parsePostfix fuel' st with
        | .error e => .error e
        | .ok (fn, st1) => parseAppLoop fuel' fn st1

  private def parseAppLoop (fuel : Nat) (fn : Expr) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if canStartAtom st.peek.kind then
        match parsePostfix fuel' st with
        | .error e => .error e
        | .ok (arg, st1) =>
          parseAppLoop fuel' (.app fn arg (Span.merge fn.span arg.span)) st1
      else
        .ok (fn, st)

  private def parsePostfix (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseAtom fuel' st with
      | .error e => .error e
      | .ok (base, st1) => parsePostfixLoop fuel' base st1

  private def parsePostfixLoop (fuel : Nat) (e : Expr) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.dot then
        let st1 := { st with pos := st.pos + 1 }
        match st1.peek.kind with
        | .lowerIdent fieldName =>
          let fTok := st1.peek
          parsePostfixLoop fuel' (.fieldAccess e fieldName (Span.merge e.span fTok.span))
            { st1 with pos := st1.pos + 1 }
        | _ =>
          .error { span := st1.peek.span, message := s!"expected field name after `.`, got {st1.peek.kind.describe}" }
      else
        .ok (e, st)

  private def parseRecordFields (fuel : Nat) (typeName : String) (startSpan : Span)
      (st : PState) (acc : List (String × Expr)) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.rBrace then
        let rb := st.peek
        .ok (.recordLit typeName acc.reverse (Span.merge startSpan rb.span), { st with pos := st.pos + 1 })
      else
        match st.peek.kind with
        | .lowerIdent fieldName =>
          let fTok := st.peek
          let st1 := { st with pos := st.pos + 1 }
          let valRes : PResult Expr :=
            if st1.peek.kind == TokKind.eq then
              parseExpr fuel' { st1 with pos := st1.pos + 1 }
            else
              -- Field punning: `User { name }` == `User { name = name }`
              .ok (.var fieldName fTok.span, st1)
          match valRes with
          | .error e => .error e
          | .ok (fVal, st2) =>
            let acc' := (fieldName, fVal) :: acc
            if st2.peek.kind == TokKind.comma then
              parseRecordFields fuel' typeName startSpan { st2 with pos := st2.pos + 1 } acc'
            else
              match expectTok .rBrace st2 with
              | .error e => .error e
              | .ok (rb, st3) =>
                .ok (.recordLit typeName acc'.reverse (Span.merge startSpan rb.span), st3)
        | _ =>
          .error { span := st.peek.span, message := s!"expected record field name, got {st.peek.kind.describe}" }

  private def parseRecordUpdates (fuel : Nat) (base : Expr) (startSpan : Span) (st : PState)
      (acc : List (List String × Expr)) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseFieldPath fuel' st [] with
      | .error e => .error e
      | .ok (path, st1) =>
        match expectTok .eq st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          match parseExpr fuel' st2 with
          | .error e => .error e
          | .ok (val, st3) =>
            let acc' := (path, val) :: acc
            if st3.peek.kind == TokKind.comma then
              parseRecordUpdates fuel' base startSpan { st3 with pos := st3.pos + 1 } acc'
            else
              match expectTok .rBrace st3 with
              | .error e => .error e
              | .ok (rb, st4) =>
                .ok (.recordUpdate base acc'.reverse (Span.merge startSpan rb.span), st4)

  private def parseTupleExprRest (fuel : Nat) (startSpan : Span) (acc : List Expr) (st : PState) :
      PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseExpr fuel' st with
      | .error e => .error e
      | .ok (e, st1) =>
        let acc' := e :: acc
        if st1.peek.kind == TokKind.comma then
          parseTupleExprRest fuel' startSpan acc' { st1 with pos := st1.pos + 1 }
        else
          match expectTok .rParen st1 with
          | .error err => .error err
          | .ok (rp, st2) => .ok (.tuple acc'.reverse (Span.merge startSpan rp.span), st2)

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
      | .floatLit _ f => .ok (.floatLit f tok.span, { st with pos := st.pos + 1 })
      | .charLit c => .ok (.charLit c tok.span, { st with pos := st.pos + 1 })
      | .kwTrue => .ok (.boolLit true tok.span, { st with pos := st.pos + 1 })
      | .kwFalse => .ok (.boolLit false tok.span, { st with pos := st.pos + 1 })
      | .lowerIdent name => .ok (.var name tok.span, { st with pos := st.pos + 1 })
      | .upperIdent name =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.lBrace then
          -- Nominal record construction: `User { name = "Ada", age }`
          parseRecordFields fuel' name tok.span { st1 with pos := st1.pos + 1 } []
        else if st1.peek.kind == TokKind.dot then
          let st2 := { st1 with pos := st1.pos + 1 }
          match st2.peek.kind with
          | .lowerIdent member =>
            let mTok := st2.peek
            .ok (.qualVar name member (Span.merge tok.span mTok.span), { st2 with pos := st2.pos + 1 })
          | .upperIdent ctorName =>
            let cTok := st2.peek
            .ok (.ctor ctorName (Span.merge tok.span cTok.span), { st2 with pos := st2.pos + 1 })
          | _ =>
            .error { span := st2.peek.span, message := s!"expected member name after `{name}.`, got {st2.peek.kind.describe}" }
        else
          .ok (.ctor name tok.span, st1)
      | .hole lbl => .ok (.hole lbl tok.span, { st with pos := st.pos + 1 })
      | .lBrace =>
        -- Elm-style record update: `{ state | player.score = ... }`
        let st1 := { st with pos := st.pos + 1 }
        match parseExpr fuel' st1 with
        | .error e => .error e
        | .ok (base, st2) =>
          match expectTok .pipe st2 with
          | .error e => .error e
          | .ok (_, st3) =>
            parseRecordUpdates fuel' base tok.span st3 []
      | .lParen =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.rParen then
          let rp := st1.peek
          .ok (.unitLit (Span.merge tok.span rp.span), { st1 with pos := st1.pos + 1 })
        else
          match parseExpr fuel' st1 with
          | .error e => .error e
          | .ok (e, st2) =>
            if st2.peek.kind == TokKind.comma then
              parseTupleExprRest fuel' tok.span [e] { st2 with pos := st2.pos + 1 }
            else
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
      if st1.peek.kind == TokKind.dot then
        parseModuleName fuel' { st1 with pos := st1.pos + 1 } (seg :: acc)
      else
        .ok (String.intercalate "." (seg :: acc).reverse, st1)
    | _ =>
      .error { span := st.peek.span, message := s!"expected module name segment, got {st.peek.kind.describe}" }

private def parseExportList (fuel : Nat) (st : PState) (acc : List ExportItem) : PResult (List ExportItem) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    if st.peek.kind == TokKind.rParen then
      .ok (acc.reverse, { st with pos := st.pos + 1 })
    else
      let itemRes : PResult ExportItem :=
        match st.peek.kind with
        | .lowerIdent name =>
          .ok ({ name := name, kind := .value, span := st.peek.span }, { st with pos := st.pos + 1 })
        | .upperIdent name =>
          let sp0 := st.peek.span
          let st1 := { st with pos := st.pos + 1 }
          if st1.peek.kind == TokKind.lParen then
            let st2 := { st1 with pos := st1.pos + 1 }
            match expectTok .dotDot st2 with
            | .error e => .error e
            | .ok (_, st3) =>
              match expectTok .rParen st3 with
              | .error e => .error e
              | .ok (rp, st4) =>
                .ok ({ name := name, kind := .openType, span := Span.merge sp0 rp.span }, st4)
          else
            .ok ({ name := name, kind := .opaqueType, span := sp0 }, st1)
        | _ =>
          .error { span := st.peek.span, message := s!"expected exported value or type name, got {st.peek.kind.describe}" }
      match itemRes with
      | .error e => .error e
      | .ok (item, st1) =>
        if st1.peek.kind == TokKind.comma then
          parseExportList fuel' { st1 with pos := st1.pos + 1 } (item :: acc)
        else
          match expectTok .rParen st1 with
          | .error e => .error e
          | .ok (_, st2) => .ok ((item :: acc).reverse, st2)

private def parseTypeParamNames (fuel : Nat) (st : PState) (acc : List String) : PResult (List String) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    match st.peek.kind with
    | .lowerIdent tv => parseTypeParamNames fuel' { st with pos := st.pos + 1 } (tv :: acc)
    | _ => .ok (acc.reverse, st)

private def parseDerivingItems (fuel : Nat) (st : PState) (acc : List DerivingItem) :
    PResult (List DerivingItem) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    match st.peek.kind with
    | .upperIdent "Eq" =>
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == TokKind.comma then
        parseDerivingItems fuel' { st1 with pos := st1.pos + 1 } (.eq :: acc)
      else
        match expectTok .rParen st1 with
        | .error e => .error e
        | .ok (_, st2) => .ok ((.eq :: acc).reverse, st2)
    | .upperIdent "Ord" =>
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == TokKind.comma then
        parseDerivingItems fuel' { st1 with pos := st1.pos + 1 } (.ord :: acc)
      else
        match expectTok .rParen st1 with
        | .error e => .error e
        | .ok (_, st2) => .ok ((.ord :: acc).reverse, st2)
    | .upperIdent other =>
      .error { span := st.peek.span, message := s!"unknown deriving target `{other}` (supported: `Eq`, `Ord`)" }
    | _ =>
      .error { span := st.peek.span, message := s!"expected `Eq` or `Ord` in `deriving (...)`, got {st.peek.kind.describe}" }

private def parseOptionalDeriving (fuel : Nat) (st : PState) : PResult (List DerivingItem) :=
  if st.peek.kind == TokKind.kwDeriving then
    let st1 := { st with pos := st.pos + 1 }
    match expectTok .lParen st1 with
    | .error e => .error e
    | .ok (_, st2) => parseDerivingItems fuel st2 []
  else
    .ok ([], st)

private def parseCtorFieldTys (fuel : Nat) (st : PState) (acc : List TyExpr) : PResult (List TyExpr) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    if canStartTyAtom st.peek.kind then
      match parseTyAtom fuel' st with
      | .error e => .error e
      | .ok (t, st1) => parseCtorFieldTys fuel' st1 (t :: acc)
    else
      .ok (acc.reverse, st)

private def parseCtorDecls (fuel : Nat) (st : PState) (acc : List CtorDecl) : PResult (List CtorDecl) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    match st.peek.kind with
    | .upperIdent cname =>
      let cSp := st.peek.span
      let st1 := { st with pos := st.pos + 1 }
      match parseCtorFieldTys fuel' st1 [] with
      | .error e => .error e
      | .ok (fields, st2) =>
        let endSp := match fields.getLast? with | some f => f.span | none => cSp
        let ctor : CtorDecl := { name := cname, fields := fields, span := Span.merge cSp endSp }
        let acc' := ctor :: acc
        if st2.peek.kind == TokKind.pipe then
          parseCtorDecls fuel' { st2 with pos := st2.pos + 1 } acc'
        else
          .ok (acc'.reverse, st2)
    | _ =>
      .error { span := st.peek.span, message := s!"expected constructor name in `data` declaration, got {st.peek.kind.describe}" }

private def parseRecordFieldDecls (fuel : Nat) (st : PState) (acc : List RecordFieldDecl) :
    PResult (List RecordFieldDecl) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    if st.peek.kind == TokKind.rBrace then
      .ok (acc.reverse, { st with pos := st.pos + 1 })
    else
      match st.peek.kind with
      | .lowerIdent fname =>
        let fSp := st.peek.span
        let st1 := { st with pos := st.pos + 1 }
        match expectTok .colon st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          match parseTyExpr fuel' st2 with
          | .error e => .error e
          | .ok (fty, st3) =>
            let fd : RecordFieldDecl := { name := fname, ty := fty, span := Span.merge fSp fty.span }
            let acc' := fd :: acc
            if st3.peek.kind == TokKind.comma then
              parseRecordFieldDecls fuel' { st3 with pos := st3.pos + 1 } acc'
            else
              match expectTok .rBrace st3 with
              | .error e => .error e
              | .ok (_, st4) => .ok (acc'.reverse, st4)
      | _ =>
        .error { span := st.peek.span, message := s!"expected record field name, got {st.peek.kind.describe}" }

private def parseParams (fuel : Nat) (st : PState) (acc : List Pat) : PResult (List Pat) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    if st.peek.kind == TokKind.eq then
      .ok (acc.reverse, { st with pos := st.pos + 1 })
    else
      match parsePatAtom fuel' st with
      | .error e => .error e
      | .ok (pat, st1) => parseParams fuel' st1 (pat :: acc)

private def parseDecl (fuel : Nat) (st : PState) : PResult Decl :=
  let tok := st.peek
  match tok.kind with
  | .kwData =>
    let st1 := { st with pos := st.pos + 1 }
    match st1.peek.kind with
    | .upperIdent tname =>
      let st2 := { st1 with pos := st1.pos + 1 }
      match parseTypeParamNames fuel st2 [] with
      | .error e => .error e
      | .ok (tparams, st3) =>
        match expectTok .eq st3 with
        | .error e => .error e
        | .ok (_, st4) =>
          match parseCtorDecls fuel st4 [] with
          | .error e => .error e
          | .ok (ctors, st5) =>
            match parseOptionalDeriving fuel st5 with
            | .error e => .error e
            | .ok (derivs, st6) =>
              let endSp := match ctors.getLast? with | some c => c.span | none => tok.span
              .ok (.dataDecl {
                name := tname
                typeParams := tparams
                ctors := ctors
                derivings := derivs
                span := Span.merge tok.span endSp
              }, st6)
    | _ =>
      .error { span := st1.peek.span, message := s!"expected type name after `data`, got {st1.peek.kind.describe}" }
  | .kwRecord =>
    let st1 := { st with pos := st.pos + 1 }
    match st1.peek.kind with
    | .upperIdent tname =>
      let st2 := { st1 with pos := st1.pos + 1 }
      match parseTypeParamNames fuel st2 [] with
      | .error e => .error e
      | .ok (tparams, st3) =>
        match expectTok .eq st3 with
        | .error e => .error e
        | .ok (_, st4) =>
          match expectTok .lBrace st4 with
          | .error e => .error e
          | .ok (_, st5) =>
            match parseRecordFieldDecls fuel st5 [] with
            | .error e => .error e
            | .ok (fields, st6) =>
              match parseOptionalDeriving fuel st6 with
              | .error e => .error e
              | .ok (derivs, st7) =>
                let endSp := match fields.getLast? with | some f => f.span | none => tok.span
                .ok (.recordDecl {
                  name := tname
                  typeParams := tparams
                  fields := fields
                  derivings := derivs
                  span := Span.merge tok.span endSp
                }, st7)
    | _ =>
      .error { span := st1.peek.span, message := s!"expected record type name after `record`, got {st1.peek.kind.describe}" }
  | .lowerIdent name =>
    let st1 := { st with pos := st.pos + 1 }
    if st1.peek.kind == TokKind.colon then
      let st2 := { st1 with pos := st1.pos + 1 }
      match parseTyExpr fuel st2 with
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
    if st1.peek.kind == TokKind.eof then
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
