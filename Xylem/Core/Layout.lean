import Xylem.Core.Lexer

namespace Xylem.Core

/-!
Elm-style off-side indentation pass (Milestone 3).
Tracks `( ... )`, `{ ... }`, and `[ ... ]` delimiter frames alongside `let`, `of`,
and scrutinee-less `case | ...` indentation blocks.
-/

private inductive BlockKind where
  | letBlock
  | caseBlock
  | guardBlock
  deriving Repr, BEq, DecidableEq

private inductive LayoutFrame where
  | indented (col : Nat) (kind : BlockKind)
  | paren
  | brace
  | bracket
  deriving Repr, BEq

private structure LayoutState where
  frames : List LayoutFrame
  pending : Option BlockKind
  prevLine : Nat
  out : List Token

private def emit (st : LayoutState) (tok : Token) : LayoutState :=
  { st with out := tok :: st.out }

private def closeDedent (col : Nat) (sp : Span) (frames : List LayoutFrame)
    (out : List Token) : List LayoutFrame × List Token :=
  match frames with
  | .indented bcol k :: rest =>
    if col < bcol then
      closeDedent col sp rest (Token.mk .vClose sp :: out)
    else
      (.indented bcol k :: rest, out)
  | other => (other, out)

private def closeForIn (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .indented _ .letBlock :: rest =>
    (rest, Token.mk .vClose sp :: out)
  | .indented _ _ :: rest =>
    closeForIn sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

private def closeForRParen (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .paren :: rest => (rest, out)
  | .indented _ _ :: rest =>
    closeForRParen sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

private def closeForRBrace (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .brace :: rest => (rest, out)
  | .indented _ _ :: rest =>
    closeForRBrace sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

private def closeForRBracket (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  match frames with
  | .bracket :: rest => (rest, out)
  | .indented _ _ :: rest =>
    closeForRBracket sp rest (Token.mk .vClose sp :: out)
  | other => (other, out)

private def enclosingIndentCol : List LayoutFrame -> Option Nat
  | .indented bcol _ :: _ => some bcol
  | .paren :: _ | .brace :: _ | .bracket :: _ | [] => none

private def hasEnclosingDelim : List LayoutFrame -> Bool
  | [] => false
  | .paren :: _ | .brace :: _ | .bracket :: _ => true
  | .indented _ _ :: rest => hasEnclosingDelim rest

private def closeForComma (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List LayoutFrame × List Token :=
  if !hasEnclosingDelim frames then
    (frames, out)
  else
    let rec go : List LayoutFrame -> List Token -> List LayoutFrame × List Token
      | .indented _ _ :: rest, acc => go rest (Token.mk .vClose sp :: acc)
      | other, acc => (other, acc)
    go frames out

private def closeAllAtEof (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List Token :=
  match frames with
  | [] => out
  | .indented _ _ :: rest => closeAllAtEof sp rest (Token.mk .vClose sp :: out)
  | .paren :: rest | .brace :: rest | .bracket :: rest => closeAllAtEof sp rest out

private def applyLayoutLoop : List Token -> LayoutState -> List Token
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
        match st.pending with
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
