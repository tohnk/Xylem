import Xylem.Core.Lexer

namespace Xylem.Core

/-!
Elm-style off-side indentation pass (Milestone 3).
Tracks `( ... )`, `{ ... }`, and `[ ... ]` delimiter frames alongside `let`, structural
`case subject | ...`, and scrutinee-less `case | ...` indentation blocks.
-/

inductive BlockKind where
  | letBlock
  | caseBlock
  | guardBlock
  deriving Repr, BEq, DecidableEq

inductive LayoutFrame where
  | indented (col : Nat) (kind : BlockKind)
  | paren
  | brace
  | bracket
  deriving Repr, BEq

structure LayoutState where
  frames : List LayoutFrame
  pending : Option BlockKind
  prevLine : Nat
  out : List Token

def emit (st : LayoutState) (tok : Token) : LayoutState :=
  { st with out := tok :: st.out }

def closeDedent (col : Nat) (sp : Span) (frames : List LayoutFrame)
    (out : List Token) : List LayoutFrame × List Token :=
  match frames with
  | .indented bcol k :: rest =>
    if col < bcol then
      closeDedent col sp rest (Token.mk .vClose sp :: out)
    else
      (.indented bcol k :: rest, out)
  | other => (other, out)

def closeForIn (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .indented _ .letBlock :: rest =>
    (rest, Token.mk .vClose sp :: out)
  | .indented _ _ :: rest =>
    closeForIn sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

def closeForRParen (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .paren :: rest => (rest, out)
  | .indented _ _ :: rest =>
    closeForRParen sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

def closeForRBrace (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .brace :: rest => (rest, out)
  | .indented _ _ :: rest =>
    closeForRBrace sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

def closeForRBracket (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .bracket :: rest => (rest, out)
  | .indented _ _ :: rest =>
    closeForRBracket sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

def enclosingIndentCol : List LayoutFrame -> Option Nat
  | .indented bcol _ :: _ => some bcol
  | .paren :: _ | .brace :: _ | .bracket :: _ | [] => none

def hasEnclosingDelim : List LayoutFrame -> Bool
  | [] => false
  | .paren :: _ | .brace :: _ | .bracket :: _ => true
  | .indented _ _ :: rest => hasEnclosingDelim rest

def closeForComma (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  if !hasEnclosingDelim frames then
    (frames, out)
  else
    let rec go : List LayoutFrame -> List Token -> List LayoutFrame × List Token
      | .indented _ _ :: rest, acc => go rest (Token.mk .vClose sp :: acc)
      | other, acc => (other, acc)
    go frames out

def closeAllAtEof (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List Token :=
  match frames with
  | [] => out
  | .indented _ _ :: rest => closeAllAtEof sp rest (Token.mk .vClose sp :: out)
  | .paren :: rest | .brace :: rest | .bracket :: rest => closeAllAtEof sp rest out

/-- Does this bar introduce the arms of a structural case? `out` is in reverse order.
    Skip complete groups (including let blocks) in the subject. A previous bar at the
    same depth belongs to this block already; bars in data declarations and record
    updates have no preceding `case` in their group. -/
private def afterCaseSubject : List Token -> Nat -> Bool
  | [], _ => false
  | t :: ts, depth =>
    match t.kind with
    | .rParen | .rBrace | .rBracket | .vClose => afterCaseSubject ts (depth + 1)
    | .lParen | .lBrace | .lBracket | .vOpen => depth > 0 && afterCaseSubject ts (depth - 1)
    | .kwCase => depth == 0 || afterCaseSubject ts depth
    | .pipe | .vSemi | .kwOf => depth > 0 && afterCaseSubject ts depth
    | _ => afterCaseSubject ts depth

/-- `loop [label] x = ...` borrows let layout. Look for the first binding only in
    expression position: `loop x = ...` is also a perfectly good function declaration. -/
private def startsLoopBindings (st : LayoutState) (tok : Token) (rest : List Token) : Bool :=
  let atExprStart (prev : Token) := match prev.kind with
    | .eq | .kwIn | .arrow | .lParen | .lBracket | .comma | .kwTry | .kwCase | .pipe => true
    | _ => false
  match tok.kind, rest, st.out with
  | .lowerIdent _, {kind := .eq, ..} :: _, prev :: before :: more =>
    let inside := tok.span.startPos.line == st.prevLine ||
      tok.span.startPos.col > (enclosingIndentCol st.frames).getD 1
    inside && ((prev.kind == .lowerIdent "loop" && atExprStart before) ||
      (before.kind == .lowerIdent "loop" && (more.head?.any atExprStart) &&
        match prev.kind with | .lowerIdent _ => true | _ => false))
  | _, _, _ => false

def pendingBlock (st : LayoutState) (tok : Token) (rest : List Token) : Option BlockKind :=
  if st.pending.isSome then st.pending
  else if startsLoopBindings st tok rest then some .letBlock
  else if tok.kind != .pipe then none
  else if afterCaseSubject st.out 0 then some .caseBlock
  else
    -- A guard list below a pattern is a child block. Dedenting to the outer
    -- bar must end the guards *before* the next pattern is parsed.
    match st.frames with
    | .indented col .caseBlock :: _ =>
      if tok.span.startPos.line > st.prevLine && tok.span.startPos.col > col then some .guardBlock
      else none
    | _ => none

def applyLayoutLoop : List Token -> LayoutState -> List Token
  | [], st => st.out.reverse
  | tok :: rest, st =>
    let sp := tok.span
    let line := sp.startPos.line
    let col := sp.startPos.col
    let isNewLine := line > st.prevLine

    match tok.kind with
    | .eof =>
      let st1 :=
        match st.pending with
        | some _ => emit (emit st (Token.mk .vOpen sp)) (Token.mk .vClose sp)
        | none => st
      let out' := closeAllAtEof sp st1.frames st1.out
      (Token.mk .eof sp :: out').reverse
    | _ =>
      let isExplicitCloser :=
        tok.kind == TokKind.kwIn || tok.kind == TokKind.rParen
          || tok.kind == TokKind.rBrace || tok.kind == TokKind.rBracket
          || (tok.kind == TokKind.comma && hasEnclosingDelim st.frames)
      let (st1, openedNow, closedEmptyLet) :=
        match pendingBlock st tok rest with
        | some k =>
          if k == BlockKind.letBlock && tok.kind == TokKind.kwIn then
            let st' := emit (emit { st with pending := none } (Token.mk .vOpen sp)) (Token.mk .vClose sp)
            (st', true, true)
          else if isExplicitCloser ||
              (isNewLine && match enclosingIndentCol st.frames with
                            | some outerCol => col <= outerCol
                            | none => false) then
            -- Under-indented or immediately closed block: emit empty block (`vOpen, vClose`)
            -- and let the enclosing layout process `tok` normally.
            let st' := emit (emit { st with pending := none } (Token.mk .vOpen sp)) (Token.mk .vClose sp)
            (st', false, false)
          else
            let st' := emit { st with pending := none, frames := .indented col k :: st.frames }
              (Token.mk .vOpen sp)
            (st', true, false)
        | none => (st, false, false)

      let st2 :=
        if !openedNow && isNewLine && !isExplicitCloser then
          let (frames1, out1) := closeDedent col sp st1.frames st1.out
          let out2 :=
            match frames1 with
            | .indented bcol _ :: _ =>
              if col == bcol then
                Token.mk .vSemi sp :: out1
              else
                out1
            | .paren :: _ | .brace :: _ | .bracket :: _ => out1
            | [] =>
              if col == 1 then
                Token.mk .vSemi sp :: out1
              else
                out1
          { st1 with frames := frames1, out := out2 }
        else
          st1

      let st3 :=
        match tok.kind with
        | .kwIn =>
          if closedEmptyLet then
            emit { st2 with prevLine := line } tok
          else
            let (frames', out') := closeForIn sp st2.frames st2.out
            emit { st2 with frames := frames', out := out', prevLine := line } tok
        | .comma =>
          let (frames', out') := closeForComma sp st2.frames st2.out
          emit { st2 with frames := frames', out := out', prevLine := line } tok
        | .lParen =>
          emit { st2 with frames := .paren :: st2.frames, prevLine := line } tok
        | .rParen =>
          let (frames', out') := closeForRParen sp st2.frames st2.out
          emit { st2 with frames := frames', out := out', prevLine := line } tok
        | .lBrace =>
          emit { st2 with frames := .brace :: st2.frames, prevLine := line } tok
        | .rBrace =>
          let (frames', out') := closeForRBrace sp st2.frames st2.out
          emit { st2 with frames := frames', out := out', prevLine := line } tok
        | .lBracket =>
          emit { st2 with frames := .bracket :: st2.frames, prevLine := line } tok
        | .rBracket =>
          let (frames', out') := closeForRBracket sp st2.frames st2.out
          emit { st2 with frames := frames', out := out', prevLine := line } tok
        | .kwLet =>
          emit { st2 with pending := some BlockKind.letBlock, prevLine := line } tok
        -- Reserved for the formatter's migration pass. The parser rejects `of`.
        | .kwOf =>
          emit { st2 with pending := some BlockKind.caseBlock, prevLine := line } tok
        | .kwCase =>
          let nextIsPipe :=
            match rest with
            | nextTok :: _ => nextTok.kind == TokKind.pipe
            | [] => false
          let pend : Option BlockKind := if nextIsPipe then some BlockKind.guardBlock else none
          emit { st2 with pending := pend, prevLine := line } tok
        | _ =>
          emit { st2 with prevLine := line } tok

      applyLayoutLoop rest st3

def insertLayout (tokens : List Token) : List Token :=
  let initLine :=
    match tokens with
    | t :: _ => t.span.startPos.line
    | [] => 1
  applyLayoutLoop tokens { frames := [], pending := none, prevLine := initLine, out := [] }

end Xylem.Core
