import Xylem.Core.Ast
import Xylem.Core.Int64
import Xylem.Core.Layout

namespace Xylem.Core

/-!
Recursive-descent + precedence-climbing parser for Xylem v1 (Milestone 3).
Pure and total (explicit fuel; zero `partial`).
Adds:
  - `import Mod [as Alias] [exposing (...)]`
  - `linear data`, `linear record`, `linear a` type variables
  - `&'a T` and elided `&T` borrow types; tight prefix `&expr` and `copy expr`
  - String literals `"..."` and Array literals `[e1, e2, ...]`
  - `partial` functions and `foreign name "c_sym" : Ty` declarations
-/

structure ParseError where
  span : Span
  message : String
  deriving Repr, BEq

structure PState where
  tokens : Array Token
  pos : Nat

abbrev PResult (α : Type) := Except ParseError (α × PState)

def PState.peek (st : PState) : Token :=
  if h : st.pos < st.tokens.size then
    st.tokens[st.pos]
  else
    let fallbackPos : Pos := { offset := 0, line := 1, col := 1 }
    Token.mk .eof (Span.point fallbackPos)

def PState.peekAt (st : PState) (delta : Nat) : Token :=
  let idx := st.pos + delta
  if h : idx < st.tokens.size then
    st.tokens[idx]
  else
    st.peek

def expectTok (k : TokKind) (st : PState) : PResult Token :=
  let tok := st.peek
  if tok.kind == k then
    .ok (tok, { st with pos := st.pos + 1 })
  else
    .error { span := tok.span, message := s!"expected {k.describe}, got {tok.kind.describe}" }

def skipSemis (fuel : Nat) (st : PState) : PState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    if st.peek.kind == TokKind.vSemi then
      skipSemis fuel' { st with pos := st.pos + 1 }
    else
      st

def canStartTyAtom (k : TokKind) : Bool :=
  match k with
  | .upperIdent _ | .lowerIdent _ | .kwLinear | .lParen | .amp => true
  | _ => false

mutual
  def parseTyAtom (fuel : Nat) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let tok := st.peek
      match tok.kind with
      | .upperIdent name =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.dot then
          let st2 := { st1 with pos := st1.pos + 1 }
          match st2.peek.kind with
          | .upperIdent tname =>
            .ok (.con s!"{name}.{tname}" [] [] (Span.merge tok.span st2.peek.span), { st2 with pos := st2.pos + 1 })
          | _ =>
            .error { span := st2.peek.span, message := s!"expected type name after `{name}.`, got {st2.peek.kind.describe}" }
        else
          .ok (.con name [] [] tok.span, st1)
      | .lowerIdent name =>
        .ok (.var name false tok.span, { st with pos := st.pos + 1 })
      | .kwLinear =>
        let st1 := { st with pos := st.pos + 1 }
        match st1.peek.kind with
        | .lowerIdent name =>
          .ok (.var name true (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
        | _ =>
          .error { span := st1.peek.span, message := s!"expected type variable after `linear`, got {st1.peek.kind.describe}" }
      | .amp =>
        let st1 := { st with pos := st.pos + 1 }
        let (lt?, st2) :=
          match st1.peek.kind with
          | .lifetime lt => (some lt, { st1 with pos := st1.pos + 1 })
          | _ => (none, st1)
        match parseTyAtom fuel' st2 with
        | .error e => .error e
        | .ok (inner, st3) =>
          .ok (.borrow lt? inner (Span.merge tok.span inner.span), st3)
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

  def parseTyTupleRest (fuel : Nat) (startSpan : Span) (acc : List TyExpr) (st : PState) :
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

  def parseTyApp (fuel : Nat) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .amp =>
        let tok := st.peek
        let st1 := { st with pos := st.pos + 1 }
        let (lt?, st2) :=
          match st1.peek.kind with
          | .lifetime lt => (some lt, { st1 with pos := st1.pos + 1 })
          | _ => (none, st1)
        match parseTyApp fuel' st2 with
        | .error e => .error e
        | .ok (inner, st3) =>
          .ok (.borrow lt? inner (Span.merge tok.span inner.span), st3)
      | .upperIdent name =>
        let startSp := st.peek.span
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.dot then
          let st2 := { st1 with pos := st1.pos + 1 }
          match st2.peek.kind with
          | .upperIdent tname =>
            let qSp := Span.merge startSp st2.peek.span
            parseTyConArgs fuel' s!"{name}.{tname}" qSp [] [] { st2 with pos := st2.pos + 1 }
          | _ =>
            .error { span := st2.peek.span, message := s!"expected type name after `{name}.`, got {st2.peek.kind.describe}" }
        else
          parseTyConArgs fuel' name startSp [] [] st1
      | _ => parseTyAtom fuel' st

  def parseTyConArgs (fuel : Nat) (name : String) (startSp : Span)
      (ltsAcc : List String) (acc : List TyExpr) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .lifetime lt =>
        parseTyConArgs fuel' name startSp (lt :: ltsAcc) acc { st with pos := st.pos + 1 }
      | k =>
        if canStartTyAtom k then
          match parseTyAtom fuel' st with
          | .error e => .error e
          | .ok (arg, st1) => parseTyConArgs fuel' name startSp ltsAcc (arg :: acc) st1
        else
          let args := acc.reverse
          let endSp := match args.getLast? with | some a => a.span | none => startSp
          .ok (.con name ltsAcc.reverse args (Span.merge startSp endSp), st)

  def parseForallLts (fuel : Nat) (startSp : Span) (ltsAcc : List String) (st : PState) :
      PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .lifetime lt =>
        parseForallLts fuel' startSp (lt :: ltsAcc) { st with pos := st.pos + 1 }
      | .dot =>
        if ltsAcc.isEmpty then
          .error { span := st.peek.span, message := "expected at least one lifetime parameter after `forall` (e.g. `forall 'a. ...`)" }
        else
          match parseTyExpr fuel' { st with pos := st.pos + 1 } with
          | .error e => .error e
          | .ok (body, st2) =>
            .ok (.forallLt ltsAcc.reverse body (Span.merge startSp body.span), st2)
      | k =>
        .error { span := st.peek.span, message := s!"expected lifetime `'a` or `.` in `forall` type, got {k.describe}" }

  def parseTyExpr (fuel : Nat) (st : PState) : PResult TyExpr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.kwForall then
        parseForallLts fuel' st.peek.span [] { st with pos := st.pos + 1 }
      else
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

def canStartPatAtom (k : TokKind) : Bool :=
  match k with
  | .wildcard | .lowerIdent _ | .upperIdent _ | .kwTrue | .kwFalse
  | .intLit _ | .fixedIntLit _ _ | .charLit _ | .lParen => true
  | _ => false

def checkFixedIntExpr (n : Nat) (w : IntWidth) (sp : Span) : Except ParseError Expr :=
  match w with
  | .i64 =>
    if Int.ofNat n <= i64Max then .ok (.intLit (Int.ofNat n) sp)
    else .error { span := sp, message := s!"integer literal `{n}` exceeds signed 64-bit range (max {i64Max})" }
  | .i32 =>
    if Int.ofNat n <= i32Max then .ok (.int32Lit (Int.ofNat n) sp)
    else .error { span := sp, message := s!"Int32 literal `{n}i32` exceeds signed 32-bit range ({i32Min}..{i32Max})" }
  | .u32 =>
    if n <= u32Max then .ok (.uint32Lit n sp)
    else .error { span := sp, message := s!"UInt32 literal `{n}u32` exceeds unsigned 32-bit range (0..{u32Max})" }
  | .u64 =>
    if n <= u64Max then .ok (.uint64Lit n sp)
    else .error { span := sp, message := s!"UInt64 literal `{n}u64` exceeds unsigned 64-bit range (0..{u64Max})" }
  | .u8 =>
    if n <= 255 then .ok (.byteLit n sp)
    else .error { span := sp, message := s!"Byte literal `{n}u8` exceeds unsigned 8-bit range (0..255)" }

def checkFixedIntPat (n : Nat) (w : IntWidth) (sp : Span) : Except ParseError Pat :=
  match w with
  | .i64 =>
    if Int.ofNat n <= i64Max then .ok (.intLit (Int.ofNat n) sp)
    else .error { span := sp, message := s!"integer pattern `{n}` exceeds signed 64-bit range" }
  | .i32 =>
    if Int.ofNat n <= i32Max then .ok (.fixedIntLit .i32 (Int.ofNat n) sp)
    else .error { span := sp, message := s!"Int32 pattern `{n}i32` exceeds signed 32-bit range ({i32Min}..{i32Max})" }
  | .u32 =>
    if n <= u32Max then .ok (.fixedIntLit .u32 (Int.ofNat n) sp)
    else .error { span := sp, message := s!"UInt32 pattern `{n}u32` exceeds unsigned 32-bit range (0..{u32Max})" }
  | .u64 =>
    if n <= u64Max then .ok (.fixedIntLit .u64 (Int.ofNat n) sp)
    else .error { span := sp, message := s!"UInt64 pattern `{n}u64` exceeds unsigned 64-bit range (0..{u64Max})" }
  | .u8 =>
    if n <= 255 then .ok (.fixedIntLit .u8 (Int.ofNat n) sp)
    else .error { span := sp, message := s!"Byte pattern `{n}u8` exceeds unsigned 8-bit range (0..255)" }

mutual
  def parsePatAtom (fuel : Nat) (st : PState) : PResult Pat :=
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
      | .fixedIntLit n w =>
        match checkFixedIntPat n w tok.span with
        | .ok p => .ok (p, { st with pos := st.pos + 1 })
        | .error e => .error e
      | .minus =>
        let st1 := { st with pos := st.pos + 1 }
        match st1.peek.kind with
        | .intLit n =>
          let negVal : Int := -(Int.ofNat n)
          if inI64Range negVal then
            .ok (.intLit negVal (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
          else
            .error { span := Span.merge tok.span st1.peek.span, message := s!"integer pattern `-{n}` exceeds signed 64-bit range" }
        | .fixedIntLit n .i32 =>
          let negVal : Int := -(Int.ofNat n)
          let sp := Span.merge tok.span st1.peek.span
          if inI32Range negVal then
            .ok (.fixedIntLit .i32 negVal sp, { st1 with pos := st1.pos + 1 })
          else
            .error { span := sp, message := s!"Int32 pattern `-{n}i32` exceeds signed 32-bit range ({i32Min}..{i32Max})" }
        | .fixedIntLit n w =>
          .error { span := Span.merge tok.span st1.peek.span, message := s!"cannot negate unsigned pattern literal `-{n}{w.suffix}`" }
        | _ =>
          .error { span := st1.peek.span, message := s!"expected integer literal after `-` in pattern, got {st1.peek.kind.describe}" }
      | .upperIdent name =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.dot then
          let st2 := { st1 with pos := st1.pos + 1 }
          match st2.peek.kind with
          | .upperIdent member =>
            let qSp := Span.merge tok.span st2.peek.span
            let st3 := { st2 with pos := st2.pos + 1 }
            if st3.peek.kind == TokKind.lBrace then
              parseRecordPat fuel' s!"{name}.{member}" qSp { st3 with pos := st3.pos + 1 } []
            else
              .ok (.ctor s!"{name}.{member}" [] qSp, st3)
          | _ =>
            .error { span := st2.peek.span, message := s!"expected constructor or record name after `{name}.`, got {st2.peek.kind.describe}" }
        else if st1.peek.kind == TokKind.lBrace then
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

  def parsePatTupleRest (fuel : Nat) (startSpan : Span) (acc : List Pat) (st : PState) :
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

  def parseRecordPat (fuel : Nat) (typeName : String) (startSpan : Span) (st : PState)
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

  def parsePat (fuel : Nat) (st : PState) : PResult Pat :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .upperIdent name =>
        let startSp := st.peek.span
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.dot then
          let st2 := { st1 with pos := st1.pos + 1 }
          match st2.peek.kind with
          | .upperIdent member =>
            let qSp := Span.merge startSp st2.peek.span
            let st3 := { st2 with pos := st2.pos + 1 }
            if st3.peek.kind == TokKind.lBrace then
              parseRecordPat fuel' s!"{name}.{member}" qSp { st3 with pos := st3.pos + 1 } []
            else
              parseCtorPatArgs fuel' s!"{name}.{member}" qSp [] st3
          | _ =>
            .error { span := st2.peek.span, message := s!"expected constructor or record name after `{name}.`, got {st2.peek.kind.describe}" }
        else if st1.peek.kind == TokKind.lBrace then
          parseRecordPat fuel' name startSp { st1 with pos := st1.pos + 1 } []
        else
          parseCtorPatArgs fuel' name startSp [] st1
      | _ => parsePatAtom fuel' st

  def parseCtorPatArgs (fuel : Nat) (name : String) (startSp : Span)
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

def canStartAtom (k : TokKind) : Bool :=
  match k with
  | .intLit _ | .fixedIntLit _ _ | .floatLit _ _ | .float32Lit _ _ | .charLit _ | .stringLit _ | .kwTrue | .kwFalse
  | .lowerIdent _ | .upperIdent _ | .hole _ | .lParen | .lBrace | .lBracket | .amp | .kwCopy => true
  | _ => false

def binOpInfo? : TokKind -> Option (Nat × Bool × Bool × BinOp)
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

def desugarPipe (lhs rhs : Expr) (span : Span) : Expr :=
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

/-- Scan the current `let` item at nesting depth 0 to check whether it has a `pat = rhs`
    separator before the item ends (`;`, `}`, `in`, or EOF). -/
def hasTopLevelEqInLetItem (st : PState) : Bool :=
  let rec go (fuel : Nat) (pos : Nat) (depth : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match st.tokens[pos]? with
      | none => false
      | some tok =>
        match tok.kind with
        | .eof => false
        | .eq => if depth == 0 then true else go fuel' (pos + 1) depth
        | .vSemi | .kwIn => if depth == 0 then false else go fuel' (pos + 1) depth
        | .lParen | .lBracket | .lBrace | .vOpen => go fuel' (pos + 1) (depth + 1)
        | .rParen | .rBracket | .rBrace | .vClose =>
          if depth == 0 then false else go fuel' (pos + 1) (depth - 1)
        | _ => go fuel' (pos + 1) depth
  go (st.tokens.size - st.pos + 1) st.pos 0

/-- Scan the current `let` item RHS to check whether `!var` threading appears at top-level
    or inside plain parenthesized call-argument wrappers (excluding `let`/`case`/`\`/brackets/braces). -/
def hasTopLevelBangInLetItem (st : PState) : Bool :=
  let rec go (fuel : Nat) (pos : Nat) (ctxStack : List Bool) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match st.tokens[pos]? with
      | none => false
      | some tok =>
        match tok.kind with
        | .eof => false
        | .bang => if ctxStack.all id then true else go fuel' (pos + 1) ctxStack
        | .vSemi | .kwIn => if ctxStack.isEmpty then false else go fuel' (pos + 1) ctxStack
        | .kwLet | .kwCase | .backslash =>
          if ctxStack.isEmpty then false else go fuel' (pos + 1) ctxStack
        | .lParen =>
          let nextIsCtrl :=
            match st.tokens[pos + 1]? with
            | some nt => nt.kind == TokKind.kwLet || nt.kind == TokKind.kwCase || nt.kind == TokKind.backslash
            | none => false
          go fuel' (pos + 1) ((!nextIsCtrl) :: ctxStack)
        | .lBracket | .lBrace | .vOpen => go fuel' (pos + 1) (false :: ctxStack)
        | .rParen | .rBracket | .rBrace | .vClose =>
          match ctxStack with
          | [] => false
          | _ :: rest => go fuel' (pos + 1) rest
        | _ => go fuel' (pos + 1) ctxStack
  go (st.tokens.size - st.pos + 1) st.pos []

/-- Check whether a parenthesized subexpression starting at `(` (`st.pos`) is a plain single-expression
    wrapper (not a tuple, `let`, `case`, or lambda) containing a hoistable `!var` call. -/
def hasBangInsideParens (st : PState) : Bool :=
  if st.peek.kind != TokKind.lParen then false
  else
    let startPos := st.pos + 1
    let firstIsCtrl :=
      match st.tokens[startPos]? with
      | some nt => nt.kind == TokKind.kwLet || nt.kind == TokKind.kwCase || nt.kind == TokKind.backslash || nt.kind == TokKind.rParen
      | none => true
    if firstIsCtrl then false
    else
      let rec go (fuel : Nat) (pos : Nat) (ctxStack : List Bool) (sawBang : Bool) : Bool :=
        match fuel with
        | 0 => false
        | fuel' + 1 =>
          match st.tokens[pos]? with
          | none => false
          | some tok =>
            match tok.kind with
            | .eof => false
            | .comma => if ctxStack.isEmpty then false else go fuel' (pos + 1) ctxStack sawBang
            | .bang => go fuel' (pos + 1) ctxStack (sawBang || ctxStack.all id)
            | .lParen =>
              let nextIsCtrl :=
                match st.tokens[pos + 1]? with
                | some nt => nt.kind == TokKind.kwLet || nt.kind == TokKind.kwCase || nt.kind == TokKind.backslash
                | none => false
              go fuel' (pos + 1) ((!nextIsCtrl) :: ctxStack) sawBang
            | .lBracket | .lBrace | .vOpen => go fuel' (pos + 1) (false :: ctxStack) sawBang
            | .rParen =>
              match ctxStack with
              | [] => sawBang
              | _ :: rest => go fuel' (pos + 1) rest sawBang
            | .rBracket | .rBrace | .vClose =>
              match ctxStack with
              | [] => false
              | _ :: rest => go fuel' (pos + 1) rest sawBang
            | _ => go fuel' (pos + 1) ctxStack sawBang
      go (st.tokens.size - startPos + 1) startPos [] false

def parseBangVar (st : PState) : PResult (String × Span) :=
  let bangTok := st.peek
  let st1 := { st with pos := st.pos + 1 }
  match st1.peek.kind with
  | .lowerIdent name =>
    let fullSpan := Span.merge bangTok.span st1.peek.span
    if name.startsWith "_" then
      .error { span := fullSpan, message := s!"cannot thread ignored binding `!{name}`" }
    else
      .ok ((name, fullSpan), { st1 with pos := st1.pos + 1 })
  | other =>
    .error { span := st1.peek.span, message := s!"expected lowercase variable name after `!`, got {other.describe}" }

def addThreadedVar (toks : List (String × Span)) (tv : String × Span) :
    Except ParseError (List (String × Span)) :=
  if toks.any (fun (n, _) => n == tv.1) then
    .error { span := tv.2, message := s!"duplicate threaded variable `!{tv.1}` in the same call" }
  else
    .ok (toks ++ [tv])

def buildThreadedPat (pat? : Option Pat) (toks : List (String × Span)) (rhsSpan : Span) :
    Except ParseError Pat :=
  let tokPats := toks.map fun (n, sp) => Pat.var n sp
  match pat?, tokPats with
  | none, [] =>
    .error { span := rhsSpan, message := "expected `=` in `let` binding (or use `!var` for a token-threading statement)" }
  | none, [p] => .ok p
  | none, p :: ps =>
    let endSp := match ps.getLast? with | some last => last.span | none => p.span
    .ok (.tuple (p :: ps) (Span.merge p.span endSp))
  | some p, [] => .ok p
  | some p, tp :: tps =>
    .ok (.tuple ((tp :: tps) ++ [p]) (Span.merge tp.span p.span))

def parseFieldPath (fuel : Nat) (st : PState) (acc : List String) : PResult (List String) :=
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
  def parseExpr (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .lowerIdent "loop" =>
        match (st.peekAt 1).kind, (st.peekAt 2).kind with
        | .vOpen, _ => parseLoop fuel' st.peek.span none { st with pos := st.pos + 2 } []
        | .lowerIdent label, .vOpen => parseLoop fuel' st.peek.span (some label) { st with pos := st.pos + 3 } []
        | _, _ => parseBinExpr fuel' 1 st
      | .kwLet => parseLet fuel' st
      | .kwCase => parseCase fuel' st
      | .backslash => parseLambda fuel' st
      | .kwTry =>
        let tryTok := st.peek
        let st1 := { st with pos := st.pos + 1 }
        match parseExpr fuel' st1 with
        | .error e => .error e
        | .ok (inner, st2) =>
          .ok (.tryExpr inner (Span.merge tryTok.span inner.span), st2)
      | _ => parseBinExpr fuel' 1 st

  def parseLambda (fuel : Nat) (st : PState) : PResult Expr :=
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

  def parseLambdaParams (fuel : Nat) (st : PState) (acc : List Pat) : PResult (List Pat) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.arrow then
        .ok (acc.reverse, { st with pos := st.pos + 1 })
      else
        match parsePatAtom fuel' st with
        | .error e => .error e
        | .ok (p, st1) => parseLambdaParams fuel' st1 (p :: acc)

  def parseLoop (fuel : Nat) (start : Span) (label : Option String) (st : PState)
      (acc : List (String × LetBind)) : Except ParseError (Expr × PState) :=
    match fuel with
    | 0 => .error { span := start, message := "internal parser fuel exhausted" }
    | fuel' + 1 => do
      let s := skipSemis fuel' st
      match s.peek.kind with
      | .lowerIdent name =>
        if acc.any (·.1 == name) then
          throw { span := s.peek.span, message := s!"duplicate loop binding `{name}`" }
        let (_, rhs) <- expectTok .eq { s with pos := s.pos + 1 }
        let (init, next) <- parseExpr fuel' rhs
        let b : LetBind := { pat := .var name s.peek.span, rhs := init, span := Span.merge s.peek.span init.span }
        parseLoop fuel' start label next ((name, b) :: acc)
      | .kwDecreases | .vClose =>
        let (measure, after) <- if s.peek.kind == .kwDecreases then do
            let (d, after) <- parseExpr fuel' { s with pos := s.pos + 1 }
            pure (some d, after)
          else pure (none, s)
        let (_, close) <- expectTok .vClose after
        let (_, bodyStart) <- expectTok .kwIn close
        let (body, next) <- parseExpr fuel' bodyStart
        let sp := Span.merge start body.span
        let (names, binds) := acc.reverse.unzip
        return (.letIn binds (.loopIn label names measure body sp) sp, next)
      | _ => throw { span := s.peek.span, message := "expected loop binding, `decreases`, or `in`" }

  def parseLet (fuel : Nat) (st : PState) : PResult Expr :=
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

  def parseLetBinds (fuel : Nat) (st : PState) (acc : List LetBind) : PResult (List LetBind) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let st1 := skipSemis fuel' st
      if st1.peek.kind == TokKind.vClose then
        .ok (acc.reverse, { st1 with pos := st1.pos + 1 })
      else if st1.peek.kind == TokKind.kwDefer || st1.peek.kind == TokKind.kwErrdefer then
        let kwTok := st1.peek
        let kind : LetBindKind := if kwTok.kind == TokKind.kwErrdefer then .errdeferStmt else .deferStmt
        let st2 := { st1 with pos := st1.pos + 1 }
        match parseExpr fuel' st2 with
        | .error e => .error e
        | .ok (cleanExpr, st3) =>
          let sp := Span.merge kwTok.span cleanExpr.span
          let bind : LetBind := { pat := .wild sp, rhs := cleanExpr, kind := kind, span := sp }
          parseLetBinds fuel' st3 (bind :: acc)
      else if st1.peek.kind == TokKind.kwTry then
        -- Bare `try expr` statement (e.g. `try File.write !f &"hi"` or `try Result.mapErr AppIo (File.write !f &"hi")`), expecting `Unit` payload.
        let tryTok := st1.peek
        let st2 := { st1 with pos := st1.pos + 1 }
        let rhsRes : PResult (Expr × List (String × Span) × List LetBind) :=
          if hasTopLevelBangInLetItem st2 then parseLetRhs fuel' st2
          else
            match parseExpr fuel' st2 with
            | .ok (e, stNext) => .ok ((e, [], []), stNext)
            | .error e => .error e
        match rhsRes with
        | .error e => .error e
        | .ok ((rhs, toks, hoisted), st3) =>
          let sp := Span.merge tryTok.span rhs.span
          let accH := hoisted.reverse ++ acc
          if toks.isEmpty then
            let bind : LetBind := { pat := .unitLit tryTok.span, rhs := rhs, kind := .tryBind, span := sp }
            parseLetBinds fuel' st3 (bind :: accH)
          else
            let tmpName := s!"tryVal${tryTok.span.startPos.offset}"
            let tmpPat := Pat.var tmpName tryTok.span
            match buildThreadedPat (some tmpPat) toks rhs.span with
            | .error e => .error e
            | .ok fullPat =>
              let step1 : LetBind := { pat := fullPat, rhs := rhs, kind := .normal, span := sp }
              let step2 : LetBind := { pat := .unitLit tryTok.span, rhs := .var tmpName tryTok.span, kind := .tryBind, span := sp }
              parseLetBinds fuel' st3 (step2 :: step1 :: accH)
      else if hasTopLevelEqInLetItem st1 then
        match parsePat fuel' st1 with
        | .error e => .error e
        | .ok (pat, st2) =>
          match expectTok .eq st2 with
          | .error e => .error e
          | .ok (_, st3) =>
            if st3.peek.kind == TokKind.kwTry then
              let tryTok := st3.peek
              let st4 := { st3 with pos := st3.pos + 1 }
              let rhsRes : PResult (Expr × List (String × Span) × List LetBind) :=
                if hasTopLevelBangInLetItem st4 then parseLetRhs fuel' st4
                else
                  match parseExpr fuel' st4 with
                  | .ok (e, stNext) => .ok ((e, [], []), stNext)
                  | .error e => .error e
              match rhsRes with
              | .error e => .error e
              | .ok ((rhs, toks, hoisted), st5) =>
                let sp := Span.merge pat.span rhs.span
                let accH := hoisted.reverse ++ acc
                if toks.isEmpty then
                  let bind : LetBind := { pat := pat, rhs := rhs, kind := .tryBind, span := sp }
                  parseLetBinds fuel' st5 (bind :: accH)
                else
                  let tmpName := s!"tryVal${tryTok.span.startPos.offset}"
                  let tmpPat := Pat.var tmpName tryTok.span
                  match buildThreadedPat (some tmpPat) toks rhs.span with
                  | .error e => .error e
                  | .ok fullPat =>
                    let step1 : LetBind := { pat := fullPat, rhs := rhs, kind := .normal, span := sp }
                    let step2 : LetBind := { pat := pat, rhs := .var tmpName tryTok.span, kind := .tryBind, span := sp }
                    parseLetBinds fuel' st5 (step2 :: step1 :: accH)
            else
              let rhsRes : PResult (Expr × List (String × Span) × List LetBind) :=
                if hasTopLevelBangInLetItem st3 then
                  parseLetRhs fuel' st3
                else
                  match parseExpr fuel' st3 with
                  | .ok (e, stNext) => .ok ((e, [], []), stNext)
                  | .error e => .error e
              match rhsRes with
              | .error e => .error e
              | .ok ((rhs, toks, hoisted), st4) =>
                let accH := hoisted.reverse ++ acc
                match buildThreadedPat (some pat) toks rhs.span with
                | .error e => .error e
                | .ok fullPat =>
                  let bind : LetBind := { pat := fullPat, rhs := rhs, span := Span.merge pat.span rhs.span }
                  parseLetBinds fuel' st4 (bind :: accH)
      else
        -- Bare `!token`-threading statement (e.g. `Console.print !c &"hi"` or `!c |> Console.print &"hi"`).
        match parseLetRhs fuel' st1 with
        | .error e => .error e
        | .ok ((rhs, toks, hoisted), st2) =>
          let accH := hoisted.reverse ++ acc
          match buildThreadedPat none toks rhs.span with
          | .error e => .error e
          | .ok fullPat =>
            let bind : LetBind := { pat := fullPat, rhs := rhs, span := rhs.span }
            parseLetBinds fuel' st2 (bind :: accH)

  def parseHoistedParenBang (fuel : Nat) (seenToks : List (String × Span)) (st : PState) :
      PResult (Expr × List (String × Span) × List LetBind) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let lpTok := st.peek
      let st1 := { st with pos := st.pos + 1 }
      match parseLetRhs fuel' st1 with
      | .error e => .error e
      | .ok ((innerExpr, innerToks, innerHoisted), st2) =>
        match expectTok .rParen st2 with
        | .error e => .error e
        | .ok (rpTok, st3) =>
          let fullSpan := Span.merge lpTok.span rpTok.span
          let addAll (acc : List (String × Span)) (xs : List (String × Span)) :
              Except ParseError (List (String × Span)) :=
            xs.foldlM addThreadedVar acc
          match addAll seenToks innerToks with
          | .error e => .error e
          | .ok seen' =>
            if innerToks.isEmpty then
              .ok ((innerExpr, seen', innerHoisted), st3)
            else
              let tmpName := s!"bangTmp${lpTok.span.startPos.offset}"
              let tmpPat := Pat.var tmpName fullSpan
              match buildThreadedPat (some tmpPat) innerToks innerExpr.span with
              | .error e => .error e
              | .ok fullPat =>
                let hoistBind : LetBind := { pat := fullPat, rhs := innerExpr, kind := .normal, span := fullSpan }
                .ok ((.var tmpName fullSpan, seen', innerHoisted ++ [hoistBind]), st3)

  def parseLetRhs (fuel : Nat) (st : PState) : PResult (Expr × List (String × Span) × List LetBind) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match st.peek.kind with
      | .kwLet | .kwCase | .backslash | .minus | .kwNot =>
        match parseExpr fuel' st with
        | .ok (e, st') => .ok ((e, [], []), st')
        | .error e => .error e
      | .bang =>
        match parseBangVar st with
        | .error e => .error e
        | .ok ((name, sp), st1) =>
          if st1.peek.kind != TokKind.pipeGt then
            .error { span := st1.peek.span, message := s!"expected `|>` after `!{name}` (use `not x` for boolean negation, or pass `!{name}` as an argument to a call)" }
          else
            parseThreadedPipeLoop fuel' (.var name sp) [(name, sp)] [(name, sp)] [] st1
      | _ =>
        let headRes : PResult (Expr × List (String × Span) × List LetBind) :=
          if hasBangInsideParens st then
            parseHoistedParenBang fuel' [] st
          else
            match parsePostfix fuel' st with
            | .ok (h, st1) => .ok ((h, [], []), st1)
            | .error e => .error e
        match headRes with
        | .error e => .error e
        | .ok ((head, seen0, hoisted0), st1) =>
          match parseThreadedAppLoop fuel' head [] seen0 hoisted0 st1 with
          | .error e => .error e
          | .ok ((appExpr, toks, seen1, hoisted1), st2) =>
            parseThreadedPipeLoop fuel' appExpr toks seen1 hoisted1 st2

  def parseThreadedAppLoop (fuel : Nat) (fn : Expr) (toks : List (String × Span))
      (seenToks : List (String × Span)) (hoisted : List LetBind)
      (st : PState) : PResult (Expr × List (String × Span) × List (String × Span) × List LetBind) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.bang then
        match parseBangVar st with
        | .error e => .error e
        | .ok ((name, sp), st1) =>
          match addThreadedVar seenToks (name, sp) with
          | .error e => .error e
          | .ok seen' =>
            let arg := Expr.var name sp
            parseThreadedAppLoop fuel' (.app fn arg (Span.merge fn.span sp)) (toks ++ [(name, sp)]) seen' hoisted st1
      else if hasBangInsideParens st then
        match parseHoistedParenBang fuel' seenToks st with
        | .error e => .error e
        | .ok ((arg, seen', moreHoisted), st1) =>
          parseThreadedAppLoop fuel' (.app fn arg (Span.merge fn.span arg.span)) toks seen' (hoisted ++ moreHoisted) st1
      else if canStartAtom st.peek.kind then
        match parsePostfix fuel' st with
        | .error e => .error e
        | .ok (arg, st1) =>
          parseThreadedAppLoop fuel' (.app fn arg (Span.merge fn.span arg.span)) toks seenToks hoisted st1
      else
        .ok ((fn, toks, seenToks, hoisted), st)

  def parseThreadedPipeLoop (fuel : Nat) (lhs : Expr) (toks : List (String × Span))
      (seenToks : List (String × Span)) (hoisted : List LetBind)
      (st : PState) : PResult (Expr × List (String × Span) × List LetBind) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.pipeGt then
        let st1 := { st with pos := st.pos + 1 }
        match parsePostfix fuel' st1 with
        | .error e => .error e
        | .ok (rhsHead, st2) =>
          match parseThreadedAppLoop fuel' rhsHead toks seenToks hoisted st2 with
          | .error e => .error e
          | .ok ((rhsApp, toks', seen', hoisted'), st3) =>
            let piped := desugarPipe lhs rhsApp (Span.merge lhs.span rhsApp.span)
            parseThreadedPipeLoop fuel' piped toks' seen' hoisted' st3
      else if !toks.isEmpty then
        match binOpInfo? st.peek.kind with
        | some _ =>
          .error { span := st.peek.span, message := s!"cannot combine `!var` threading with binary operator {st.peek.kind.describe}" }
        | none =>
          .ok ((lhs, toks, hoisted), st)
      else
        match parseBinLoop fuel' 1 false lhs st with
        | .ok (e, st') => .ok ((e, [], hoisted), st')
        | .error e => .error e

  def parseCase (fuel : Nat) (st : PState) : PResult Expr :=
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
          if st2.peek.kind == .kwOf then
            .error { span := st2.peek.span, message := "`of` was removed; write `case value | pattern -> ...` (or run `xylem fmt`)" }
          else if st2.peek.kind != .vOpen then
            .error { span := st2.peek.span, message := "expected `|` before the first `case` pattern" }
          else
            match parseCaseArms fuel' { st2 with pos := st2.pos + 1 } [] with
            | .error e => .error e
            | .ok (arms, st3) =>
              if arms.isEmpty then
                .error { span := caseTok.span, message := "`case` expression must contain at least one arm" }
              else
                let endSpan := match arms.getLast? with | some a => a.span | none => scrut.span
                .ok (.caseOf scrut arms (Span.merge caseTok.span endSpan), st3)

  def parseCaseArms (fuel : Nat) (st : PState) (acc : List CaseArm) : PResult (List CaseArm) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let st1 := skipSemis fuel' st
      if st1.peek.kind == TokKind.vClose then
        .ok (acc.reverse, { st1 with pos := st1.pos + 1 })
      else if st1.peek.kind != .pipe then
        .error { span := st1.peek.span, message := "expected `|` before `case` pattern" }
      else
        match parsePat fuel' { st1 with pos := st1.pos + 1 } with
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
          else if st2.peek.kind == .vOpen || st2.peek.kind == .pipe then
            show Except ParseError (List CaseArm × PState) from do
              let block := st2.peek.kind == .vOpen
              let start := if block then { st2 with pos := st2.pos + 1 } else st2
              let (guards, st3) <- parseGuardBlock fuel' start [] (!block)
              let st4 <- if block then (expectTok .vClose st3).map Prod.snd else pure st3
              let endSpan := match guards.getLast? with | some g => g.span | none => pat.span
              let arm : CaseArm :=
                { pat := pat, guards := guards, body := none, span := Span.merge pat.span endSpan }
              parseCaseArms fuel' st4 (arm :: acc)
          else
            .error { span := st2.peek.span, message := s!"expected `->` or `|` guard in `case` arm, got {st2.peek.kind.describe}" }

  def parseGuardBlock (fuel : Nat) (st : PState) (acc : List GuardBranch) (inlineGuards : Bool := false) :
      PResult (List GuardBranch) :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      -- For inline pattern guards a separator at the pattern column
      -- belongs to the next pattern, not to this guard block.
      let st1 := if inlineGuards then st else skipSemis fuel' st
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
              if inlineGuards then .ok ((br :: acc).reverse, st5)
              else parseGuardBlock fuel' st5 (br :: acc) false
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
                parseGuardBlock fuel' st5 (br :: acc) inlineGuards

  def parseBinExpr (fuel : Nat) (minPrec : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      match parseUnary fuel' st with
      | .error e => .error e
      | .ok (lhs, st1) =>
        parseBinLoop fuel' minPrec false lhs st1

  def parseBinLoop (fuel : Nat) (minPrec : Nat) (sawNonAssocAtMin : Bool)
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

  def parseUnary (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      let tok := st.peek
      match tok.kind with
      | .minus =>
        let st1 := { st with pos := st.pos + 1 }
        match st1.peek.kind with
        | .intLit n =>
          let negVal : Int := -(Int.ofNat n)
          if inI64Range negVal then
            .ok (.intLit negVal (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
          else
            .error { span := Span.merge tok.span st1.peek.span, message := s!"integer literal `-{n}` exceeds signed 64-bit range" }
        | .fixedIntLit n .i32 =>
          let negVal : Int := -(Int.ofNat n)
          let sp := Span.merge tok.span st1.peek.span
          if inI32Range negVal then
            .ok (.int32Lit negVal sp, { st1 with pos := st1.pos + 1 })
          else
            .error { span := sp, message := s!"Int32 literal `-{n}i32` exceeds signed 32-bit range ({i32Min}..{i32Max})" }
        | .fixedIntLit n w =>
          .error { span := Span.merge tok.span st1.peek.span, message := s!"cannot negate unsigned literal `-{n}{w.suffix}`" }
        | .floatLit _ f =>
          .ok (.floatLit (-f) (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
        | .float32Lit _ f =>
          .ok (.float32Lit (-f) (Span.merge tok.span st1.peek.span), { st1 with pos := st1.pos + 1 })
        | _ =>
          match parseUnary fuel' st1 with
          | .error e => .error e
          | .ok (arg, st2) => .ok (.unary .neg arg (Span.merge tok.span arg.span), st2)
      | _ => parseApp fuel' st

  def parseApp (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.kwNot then
        let notTok := st.peek
        let st1 := { st with pos := st.pos + 1 }
        if canStartAtom st1.peek.kind || st1.peek.kind == TokKind.kwNot then
          match parseApp fuel' st1 with
          | .error e => .error e
          | .ok (arg, st2) => .ok (.unary .not arg (Span.merge notTok.span arg.span), st2)
        else
          .ok (.var "not" notTok.span, st1)
      else
        match parsePostfix fuel' st with
        | .error e => .error e
        | .ok (fn, st1) => parseAppLoop fuel' fn st1

  def parseAppLoop (fuel : Nat) (fn : Expr) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.bang then
        .error { span := st.peek.span, message := "`!var` linear/state threading is only permitted in a `let` binding RHS (use `not x` for boolean negation; for linear threading write e.g. `let f !x arg` or `let res = f !x arg`)" }
      else if st.peek.kind == TokKind.kwTry then
        .error { span := st.peek.span, message := "`try` in an argument position must be parenthesized (e.g. `Ok (try expr)`) or placed in a `let` RHS / `case` arm" }
      else if canStartAtom st.peek.kind then
        match parsePostfix fuel' st with
        | .error e => .error e
        | .ok (arg, st1) =>
          parseAppLoop fuel' (.app fn arg (Span.merge fn.span arg.span)) st1
      else
        .ok (fn, st)

  def parsePostfix (fuel : Nat) (st : PState) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.amp then
        -- Tight prefix `&x`, `&u.field`, `&(expr)`
        let ampTok := st.peek
        let st1 := { st with pos := st.pos + 1 }
        match parsePostfix fuel' st1 with
        | .error e => .error e
        | .ok (target, st2) => .ok (.borrow target (Span.merge ampTok.span target.span), st2)
      else if st.peek.kind == TokKind.kwCopy then
        -- Tight prefix `copy x`, `copy u.field`, `copy (expr)` (usable in app args & heads)
        let copyTok := st.peek
        let st1 := { st with pos := st.pos + 1 }
        match parsePostfix fuel' st1 with
        | .error e => .error e
        | .ok (target, st2) => .ok (.copyExpr target (Span.merge copyTok.span target.span), st2)
      else
        match parseAtom fuel' st with
        | .error e => .error e
        | .ok (base, st1) => parsePostfixLoop fuel' base st1

  def parsePostfixLoop (fuel : Nat) (e : Expr) (st : PState) : PResult Expr :=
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

  def parseRecordFields (fuel : Nat) (typeName : String) (startSpan : Span)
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

  def parseRecordUpdates (fuel : Nat) (base : Expr) (startSpan : Span) (st : PState)
      (acc : List (List String × Expr)) : PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.rBrace && !acc.isEmpty then
        let rb := st.peek
        .ok (.recordUpdate base acc.reverse (Span.merge startSpan rb.span), { st with pos := st.pos + 1 })
      else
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

  def parseTupleExprRest (fuel : Nat) (startSpan : Span) (acc : List Expr) (st : PState) :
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

  def parseArrayElems (fuel : Nat) (startSpan : Span) (acc : List Expr) (st : PState) :
      PResult Expr :=
    match fuel with
    | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
    | fuel' + 1 =>
      if st.peek.kind == TokKind.rBracket then
        let rb := st.peek
        .ok (.arrayLit acc.reverse (Span.merge startSpan rb.span), { st with pos := st.pos + 1 })
      else
        match parseExpr fuel' st with
        | .error e => .error e
        | .ok (e, st1) =>
          let acc' := e :: acc
          if st1.peek.kind == TokKind.comma then
            parseArrayElems fuel' startSpan acc' { st1 with pos := st1.pos + 1 }
          else
            match expectTok .rBracket st1 with
            | .error err => .error err
            | .ok (rb, st2) => .ok (.arrayLit acc'.reverse (Span.merge startSpan rb.span), st2)

  def parseAtom (fuel : Nat) (st : PState) : Except ParseError (Expr × PState) :=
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
      | .fixedIntLit n w =>
        match checkFixedIntExpr n w tok.span with
        | .ok e => .ok (e, { st with pos := st.pos + 1 })
        | .error err => .error err
      | .floatLit _ f => .ok (.floatLit f tok.span, { st with pos := st.pos + 1 })
      | .float32Lit _ f => .ok (.float32Lit f tok.span, { st with pos := st.pos + 1 })
      | .charLit c => .ok (.charLit c tok.span, { st with pos := st.pos + 1 })
      | .stringLit s => .ok (.stringLit s tok.span, { st with pos := st.pos + 1 })
      | .kwTrue => .ok (.boolLit true tok.span, { st with pos := st.pos + 1 })
      | .kwFalse => .ok (.boolLit false tok.span, { st with pos := st.pos + 1 })
      | .lowerIdent name =>
        -- Leave `recur { base | ... }` available as an ordinary call with a record update.
        let fields := match (st.peekAt 2).kind, (st.peekAt 3).kind with
          | .rBrace, _ | .lowerIdent _, .eq | .lowerIdent _, .comma | .lowerIdent _, .rBrace => true
          | _, _ => false
        if name == "recur" && (st.peekAt 1).kind == .lBrace && fields then do
          let (.recordLit _ updates sp, next) <- parseRecordFields fuel' name tok.span { st with pos := st.pos + 2 } []
            | throw { span := tok.span, message := "expected named `recur` updates" }
          return (.recur updates sp, next)
        else .ok (.var name tok.span, { st with pos := st.pos + 1 })
      | .upperIdent name =>
        let st1 := { st with pos := st.pos + 1 }
        if st1.peek.kind == TokKind.lBrace then
          parseRecordFields fuel' name tok.span { st1 with pos := st1.pos + 1 } []
        else if st1.peek.kind == TokKind.dot then
          let st2 := { st1 with pos := st1.pos + 1 }
          match st2.peek.kind with
          | .lowerIdent member =>
            let mTok := st2.peek
            .ok (.qualVar name member (Span.merge tok.span mTok.span), { st2 with pos := st2.pos + 1 })
          | .upperIdent ctorName =>
            let cTok := st2.peek
            let st3 := { st2 with pos := st2.pos + 1 }
            let qSp := Span.merge tok.span cTok.span
            if st3.peek.kind == TokKind.lBrace then
              parseRecordFields fuel' s!"{name}.{ctorName}" qSp { st3 with pos := st3.pos + 1 } []
            else
              .ok (.qualCtor name ctorName qSp, st3)
          | _ =>
            .error { span := st2.peek.span, message := s!"expected member name after `{name}.`, got {st2.peek.kind.describe}" }
        else
          .ok (.ctor name tok.span, st1)
      | .hole lbl => .ok (.hole lbl tok.span, { st with pos := st.pos + 1 })
      | .lBracket =>
        parseArrayElems fuel' tok.span [] { st with pos := st.pos + 1 }
      | .lBrace =>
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
      | .bang =>
        .error { span := tok.span, message := "`!var` linear/state threading is only permitted in a `let` binding RHS (use `not x` for boolean negation; for linear threading write e.g. `let f !x arg` or `let res = f !x arg`)" }
      | .kwTry =>
        .error { span := tok.span, message := "`try` in an argument position must be parenthesized (e.g. `Ok (try expr)`) or placed in a `let` RHS / `case` arm" }
      | .kwDefer =>
        .error { span := tok.span, message := "`defer` is only permitted as a statement inside a `let` block" }
      | .kwErrdefer =>
        .error { span := tok.span, message := "`errdefer` is only permitted as a statement inside a `let` block" }
      | _ =>
        .error { span := tok.span, message := s!"expected expression, got {tok.kind.describe}" }
end

def parseModuleName (fuel : Nat) (st : PState) (acc : List String) : PResult String :=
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

def parseExportList (fuel : Nat) (st : PState) (acc : List ExportItem) : PResult (List ExportItem) :=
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
        | .dotDot =>
          .error { span := st.peek.span, message := "wildcard `exposing (..)` is forbidden; list exports/imports explicitly" }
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

def parseImports (fuel : Nat) (st : PState) (acc : List ImportDecl) : PResult (List ImportDecl) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    let st0 := skipSemis fuel' st
    if st0.peek.kind != TokKind.kwImport then
      .ok (acc.reverse, st0)
    else
      let impTok := st0.peek
      let st1 := { st0 with pos := st0.pos + 1 }
      match parseModuleName fuel' st1 [] with
      | .error e => .error e
      | .ok (modName, st2) =>
        let defaultAlias := (modName.splitOn ".").getLastD modName
        let aliasRes : PResult String :=
          if st2.peek.kind == TokKind.kwAs then
            let stA := { st2 with pos := st2.pos + 1 }
            match stA.peek.kind with
            | .upperIdent aName => .ok (aName, { stA with pos := stA.pos + 1 })
            | _ => .error { span := stA.peek.span, message := s!"expected module alias after `as`, got {stA.peek.kind.describe}" }
          else
            .ok (defaultAlias, st2)
        match aliasRes with
        | .error e => .error e
        | .ok (aliasName, st3) =>
          let expRes : PResult (List ExportItem) :=
            if st3.peek.kind == TokKind.kwExposing then
              let stE := { st3 with pos := st3.pos + 1 }
              match expectTok .lParen stE with
              | .error e => .error e
              | .ok (_, stE2) => parseExportList fuel' stE2 []
            else
              .ok ([], st3)
          match expRes with
          | .error e => .error e
          | .ok (expItems, st4) =>
            let imp : ImportDecl :=
              { moduleName := modName
              , aliasName := aliasName
              , exposingItems := expItems
              , span := Span.merge impTok.span st4.peek.span
              }
            parseImports fuel' st4 (imp :: acc)

private def parseDeclTypeParams (fuel : Nat) (st : PState)
    (ltsAcc : List String) (tvsAcc : List String) : PResult (List String × List String) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    match st.peek.kind with
    | .lifetime lt => parseDeclTypeParams fuel' { st with pos := st.pos + 1 } (lt :: ltsAcc) tvsAcc
    | .lowerIdent tv => parseDeclTypeParams fuel' { st with pos := st.pos + 1 } ltsAcc (tv :: tvsAcc)
    | _ => .ok ((ltsAcc.reverse, tvsAcc.reverse), st)

def parseDerivingItems (fuel : Nat) (st : PState) (acc : List DerivingItem) :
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
    | .upperIdent "Hash" =>
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == TokKind.comma then
        parseDerivingItems fuel' { st1 with pos := st1.pos + 1 } (.hash :: acc)
      else
        match expectTok .rParen st1 with
        | .error e => .error e
        | .ok (_, st2) => .ok ((.hash :: acc).reverse, st2)
    | .upperIdent "Debug" =>
      let st1 := { st with pos := st.pos + 1 }
      if st1.peek.kind == TokKind.comma then
        parseDerivingItems fuel' { st1 with pos := st1.pos + 1 } (.debug :: acc)
      else
        match expectTok .rParen st1 with
        | .error e => .error e
        | .ok (_, st2) => .ok ((.debug :: acc).reverse, st2)
    | .upperIdent other =>
      .error { span := st.peek.span, message := s!"unknown deriving target `{other}` (supported: `Eq`, `Ord`, `Hash`, `Debug`)" }
    | _ =>
      .error { span := st.peek.span, message := s!"expected `Eq`, `Ord`, `Hash`, or `Debug` in `deriving (...)`, got {st.peek.kind.describe}" }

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

private def parseParamsAndDecreases (fuel : Nat) (st : PState) (acc : List Pat) :
    PResult (List Pat × Option Expr) :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    if st.peek.kind == TokKind.eq then
      .ok ((acc.reverse, none), { st with pos := st.pos + 1 })
    else if st.peek.kind == TokKind.kwDecreases then
      let st1 := { st with pos := st.pos + 1 }
      match parseExpr fuel' st1 with
      | .error e => .error e
      | .ok (decExpr, st2) =>
        match expectTok .eq st2 with
        | .error e => .error e
        | .ok (_, st3) => .ok ((acc.reverse, some decExpr), st3)
    else
      match parsePatAtom fuel' st with
      | .error e => .error e
      | .ok (pat, st1) => parseParamsAndDecreases fuel' st1 (pat :: acc)

private def parseDataAfterKw (fuel : Nat) (isLinear : Bool) (startSpan : Span) (st : PState) :
    PResult Decl :=
  match st.peek.kind with
  | .upperIdent tname =>
    let st1 := { st with pos := st.pos + 1 }
    match parseDeclTypeParams fuel st1 [] [] with
    | .error e => .error e
    | .ok ((lparams, tparams), st2) =>
      match expectTok .eq st2 with
      | .error e => .error e
      | .ok (_, st3) =>
        match parseCtorDecls fuel st3 [] with
        | .error e => .error e
        | .ok (ctors, st4) =>
          match parseOptionalDeriving fuel st4 with
          | .error e => .error e
          | .ok (derivs, st5) =>
            let endSp := match ctors.getLast? with | some c => c.span | none => startSpan
            .ok (.dataDecl {
              name := tname
              isLinear := isLinear
              lifetimeParams := lparams
              typeParams := tparams
              ctors := ctors
              derivings := derivs
              span := Span.merge startSpan endSp
            }, st5)
  | _ =>
    .error { span := st.peek.span, message := s!"expected type name after `data`, got {st.peek.kind.describe}" }

private def parseRecordAfterKw (fuel : Nat) (isLinear : Bool) (startSpan : Span) (st : PState) :
    PResult Decl :=
  match st.peek.kind with
  | .upperIdent tname =>
    let st1 := { st with pos := st.pos + 1 }
    match parseDeclTypeParams fuel st1 [] [] with
    | .error e => .error e
    | .ok ((lparams, tparams), st2) =>
      match expectTok .eq st2 with
      | .error e => .error e
      | .ok (_, st3) =>
        match expectTok .lBrace st3 with
        | .error e => .error e
        | .ok (_, st4) =>
          match parseRecordFieldDecls fuel st4 [] with
          | .error e => .error e
          | .ok (fields, st5) =>
            match parseOptionalDeriving fuel st5 with
            | .error e => .error e
            | .ok (derivs, st6) =>
              let endSp := match fields.getLast? with | some f => f.span | none => startSpan
              .ok (.recordDecl {
                name := tname
                isLinear := isLinear
                lifetimeParams := lparams
                typeParams := tparams
                fields := fields
                derivings := derivs
                span := Span.merge startSpan endSp
              }, st6)
  | _ =>
    .error { span := st.peek.span, message := s!"expected record type name after `record`, got {st.peek.kind.describe}" }

def findMatchingRParen (fuel : Nat) (st : PState) (delta depth : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let tok := st.peekAt delta
    match tok.kind with
    | .eof | .vClose => none
    | .lParen => findMatchingRParen fuel' st (delta + 1) (depth + 1)
    | .rParen =>
      if depth == 1 then some delta
      else findMatchingRParen fuel' st (delta + 1) (depth - 1)
    | _ => findMatchingRParen fuel' st (delta + 1) depth

structure ParsedConstraints where
  eqs : List String := []
  ords : List String := []
  hashes : List String := []

def isBuiltinConstraintName (cname : String) : Bool :=
  cname == "Eq" || cname == "Ord" || cname == "Hash"

def addParsedConstraint (sp : Span) (cname tv : String) (acc : ParsedConstraints) :
    Except ParseError ParsedConstraints :=
  match cname with
  | "Eq" =>
    if acc.eqs.contains tv then .error { span := sp, message := s!"duplicate `Eq {tv}` constraint in signature" }
    else .ok { acc with eqs := tv :: acc.eqs }
  | "Ord" =>
    if acc.ords.contains tv then .error { span := sp, message := s!"duplicate `Ord {tv}` constraint in signature" }
    else .ok { acc with ords := tv :: acc.ords }
  | "Hash" =>
    if acc.hashes.contains tv then .error { span := sp, message := s!"duplicate `Hash {tv}` constraint in signature" }
    else .ok { acc with hashes := tv :: acc.hashes }
  | other =>
    .error { span := sp, message := s!"unknown type constraint `{other}` (Xylem has no user-defined type classes; only built-in `Eq`, `Ord`, and `Hash` are supported)" }

def parseParenConstraints (fuel : Nat) (st : PState) (acc : ParsedConstraints) :
    PResult ParsedConstraints :=
  match fuel with
  | 0 => .error { span := st.peek.span, message := "internal parser fuel exhausted" }
  | fuel' + 1 =>
    let tok := st.peek
    match tok.kind with
    | .upperIdent cname =>
      if !isBuiltinConstraintName cname then
        .error { span := tok.span, message := s!"unknown type constraint `{cname}` (Xylem has no user-defined type classes; only built-in `Eq`, `Ord`, and `Hash` are supported)" }
      else
        let st1 := { st with pos := st.pos + 1 }
        match st1.peek.kind with
        | .lowerIdent tv =>
          match addParsedConstraint st1.peek.span cname tv acc with
          | .error e => .error e
          | .ok acc' =>
            let st2 := { st1 with pos := st1.pos + 1 }
            if st2.peek.kind == TokKind.comma then
              parseParenConstraints fuel' { st2 with pos := st2.pos + 1 } acc'
            else if st2.peek.kind == TokKind.rParen then
              let st3 := { st2 with pos := st2.pos + 1 }
              match expectTok .fatArrow st3 with
              | .error e => .error e
              | .ok (_, st4) =>
                .ok ({ eqs := acc'.eqs.reverse, ords := acc'.ords.reverse, hashes := acc'.hashes.reverse }, st4)
            else
              .error { span := st2.peek.span, message := s!"expected `,` or `)` in constraint list, got {st2.peek.kind.describe}" }
        | _ =>
          .error { span := st1.peek.span, message := s!"expected type variable after `{cname}` constraint, got {st1.peek.kind.describe}" }
    | .rParen =>
      if acc.eqs.isEmpty && acc.ords.isEmpty && acc.hashes.isEmpty then
        .error { span := tok.span, message := "empty constraint list before `=>`" }
      else
        .error { span := tok.span, message := "trailing comma in constraint list" }
    | _ =>
      .error { span := tok.span, message := s!"expected `Eq`, `Ord`, or `Hash` constraint, got {tok.kind.describe}" }

def parseSigConstraints (fuel : Nat) (st : PState) : PResult ParsedConstraints :=
  let tok := st.peek
  match tok.kind with
  | .upperIdent cname =>
    let t1 := st.peekAt 1
    let t2 := st.peekAt 2
    if t2.kind == TokKind.fatArrow then
      if !isBuiltinConstraintName cname then
        .error { span := tok.span, message := s!"unknown type constraint `{cname}` (Xylem has no user-defined type classes; only built-in `Eq`, `Ord`, and `Hash` are supported)" }
      else
        match t1.kind with
        | .lowerIdent tv =>
          match addParsedConstraint t1.span cname tv {} with
          | .error e => .error e
          | .ok cs => .ok (cs, { st with pos := st.pos + 3 })
        | _ =>
          .error { span := t1.span, message := s!"expected type variable after `{cname}` constraint, got {t1.kind.describe}" }
    else if isBuiltinConstraintName cname && t1.kind == TokKind.fatArrow then
      .error { span := t1.span, message := s!"expected type variable after `{cname}` constraint" }
    else
      .ok ({}, st)
  | .lParen =>
    match findMatchingRParen fuel st 1 1 with
    | some endDelta =>
      if (st.peekAt (endDelta + 1)).kind == TokKind.fatArrow then
        parseParenConstraints fuel { st with pos := st.pos + 1 } {}
      else
        .ok ({}, st)
    | none => .ok ({}, st)
  | _ => .ok ({}, st)

def parseDecl (fuel : Nat) (st : PState) : PResult Decl :=
  let tok := st.peek
  match tok.kind with
  | .kwLinear =>
    let st1 := { st with pos := st.pos + 1 }
    match st1.peek.kind with
    | .kwData => parseDataAfterKw fuel true tok.span { st1 with pos := st1.pos + 1 }
    | .kwRecord => parseRecordAfterKw fuel true tok.span { st1 with pos := st1.pos + 1 }
    | _ =>
      .error { span := st1.peek.span, message := s!"expected `data` or `record` after `linear`, got {st1.peek.kind.describe}" }
  | .kwData =>
    parseDataAfterKw fuel false tok.span { st with pos := st.pos + 1 }
  | .kwRecord =>
    parseRecordAfterKw fuel false tok.span { st with pos := st.pos + 1 }
  | .kwForeign =>
    let st1 := { st with pos := st.pos + 1 }
    match st1.peek.kind with
    | .lowerIdent name =>
      let st2 := { st1 with pos := st1.pos + 1 }
      match st2.peek.kind with
      | .stringLit cSym =>
        let st3 := { st2 with pos := st2.pos + 1 }
        match expectTok .colon st3 with
        | .error e => .error e
        | .ok (_, st4) =>
          match parseTyExpr fuel st4 with
          | .error e => .error e
          | .ok (ty, st5) =>
            .ok (.foreignDecl { name := name, cSymbol := cSym, ty := ty, span := Span.merge tok.span ty.span }, st5)
      | _ =>
        .error { span := st2.peek.span, message := s!"expected C symbol string literal in `foreign` declaration, got {st2.peek.kind.describe}" }
    | _ =>
      .error { span := st1.peek.span, message := s!"expected function name after `foreign`, got {st1.peek.kind.describe}" }
  | .kwPartial =>
    let st1 := { st with pos := st.pos + 1 }
    match st1.peek.kind with
    | .lowerIdent name =>
      let st2 := { st1 with pos := st1.pos + 1 }
      match parseParamsAndDecreases fuel st2 [] with
      | .error e => .error e
      | .ok ((params, dec?), st3) =>
        match parseExpr fuel st3 with
        | .error e => .error e
        | .ok (body, st4) =>
          .ok (.fn { name := name, isPartial := true, params := params, decreases := dec?, body := body, span := Span.merge tok.span body.span }, st4)
    | _ =>
      .error { span := st1.peek.span, message := s!"expected function name after `partial`, got {st1.peek.kind.describe}" }
  | .lowerIdent name =>
    let st1 := { st with pos := st.pos + 1 }
    if st1.peek.kind == TokKind.colon then
      let st2 := { st1 with pos := st1.pos + 1 }
      match parseSigConstraints fuel st2 with
      | .error e => .error e
      | .ok (cs, st2b) =>
        match parseTyExpr fuel st2b with
        | .error e => .error e
        | .ok (ty, st3) =>
          if st3.peek.kind == TokKind.fatArrow then
            .error { span := st3.peek.span, message := "unexpected `=>` in type signature (only top-level `Eq`/`Ord`/`Hash` constraints are supported)" }
          else
            .ok (.sig { name := name, eqConstraints := cs.eqs, ordConstraints := cs.ords, hashConstraints := cs.hashes, ty := ty, span := Span.merge tok.span ty.span }, st3)
    else
      match parseParamsAndDecreases fuel st1 [] with
      | .error e => .error e
      | .ok ((params, dec?), st2) =>
        match parseExpr fuel st2 with
        | .error e => .error e
        | .ok (body, st3) =>
          .ok (.fn { name := name, isPartial := false, params := params, decreases := dec?, body := body, span := Span.merge tok.span body.span }, st3)
  | _ =>
    .error { span := tok.span, message := s!"expected top-level declaration, got {tok.kind.describe}" }

def parseDecls (fuel : Nat) (st : PState) (acc : List Decl) : PResult (List Decl) :=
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
    | .kwFormat => .ok (Layer.format, { st0 with pos := st0.pos + 1 })
    | .kwShell => .ok (Layer.shell, { st0 with pos := st0.pos + 1 })
    | .kwFfi => .ok (Layer.ffi, { st0 with pos := st0.pos + 1 })
    | _ => .error { span := layerTok.span, message := s!"module must begin with a layer keyword (`core`, `format`, `shell`, or `ffi`), got {layerTok.kind.describe}" }
  let (_, st2) <- expectTok .kwModule st1
  let (modName, st3) <- parseModuleName fuel st2 []
  let st3 := skipSemis fuel st3
  let (_, st4) <- expectTok .kwExposing st3
  let (_, st5) <- expectTok .lParen st4
  let (exports, st6) <- parseExportList fuel st5 []
  let (imports, st7) <- parseImports fuel st6 []
  let (decls, st8) <- parseDecls fuel st7 []
  let endSpan := st8.peek.span
  return {
    layer := layer
    name := modName
    exports := exports
    imports := imports
    decls := decls
    span := Span.merge layerTok.span endSpan
  }

def parse (source : String) : Except ParseError Module :=
  match lex source with
  | .error e => .error { span := e.span, message := e.message }
  | .ok toks => parseTokens toks

end Xylem.Core
