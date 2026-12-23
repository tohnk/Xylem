import Xylem.Core.Lexer

namespace Xylem.Core

/-!
Elm-style off-side indentation pass.
Inserts virtual `vOpen`, `vSemi`, and `vClose` tokens for:
  - `let` binding blocks (closed by `in` or dedent)
  - `case <expr> of` arm blocks (closed by dedent / enclosing delimiter)
  - scrutinee-less `case | ...` guard blocks (closed by dedent / enclosing delimiter)
  - top-level declarations aligned at column 1
-/

private inductive BlockKind where
  | letBlock
  | caseBlock
  | guardBlock
  deriving Repr, BEq, DecidableEq

private inductive LayoutFrame where
  | indented (col : Nat) (kind : BlockKind)
  | paren
  deriving Repr, BEq

private structure LayoutState where
  frames : List LayoutFrame
  pending : Option BlockKind
  prevLine : Nat
  out : List Token -- reversed accumulator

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
  | [] => ([], out)

private def closeAllAtEof (sp : Span) (frames : List LayoutFrame) (out : List Token) :
    List Token :=
  match frames with
  | [] => out
  | .indented _ _ :: rest => closeAllAtEof sp rest (Token.mk .vClose sp :: out)
  | .paren :: rest => closeAllAtEof sp rest out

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
      -- 1. If a block is pending (`let`, `of`, or scrutinee-less `case`), open it on this token.
      let (st1, openedNow) :=
        match st.pending with
        | some k =>
          if k == BlockKind.letBlock && tok.kind == TokKind.kwIn then
            -- Empty `let in` (will be cleanly rejected by parser)
            let st' := emit (emit { st with pending := none } (Token.mk .vOpen sp)) (Token.mk .vClose sp)
            (st', true)
          else
            let st' := emit { st with pending := none, frames := .indented col k :: st.frames }
              (Token.mk .vOpen sp)
            (st', true)
        | none => (st, false)

      -- 2. Handle newline dedent / separator (skipped on block-opening tokens and explicit
      --    closers `in` / `)` which perform their own scoped closing in step 3).
      let st2 :=
        if !openedNow && isNewLine && tok.kind != TokKind.kwIn && tok.kind != TokKind.rParen then
          let (frames1, out1) := closeDedent col sp st1.frames st1.out
          let out2 :=
            match frames1 with
            | .indented bcol _ :: _ =>
              if col == bcol then
                Token.mk .vSemi sp :: out1
              else
                out1
            | .paren :: _ => out1
            | [] =>
              -- Column 1 separates top-level declarations outside parens.
              if col == 1 then
                Token.mk .vSemi sp :: out1
              else
                out1
          { st1 with frames := frames1, out := out2 }
        else
          st1

      -- 3. Handle explicit delimiter / block-closing tokens and block openers.
      let st3 :=
        match tok.kind with
        | .kwIn =>
          let (frames', out') := closeForIn sp st2.frames st2.out
          emit { st2 with frames := frames', out := out', prevLine := line } tok
        | .lParen =>
          emit { st2 with frames := .paren :: st2.frames, prevLine := line } tok
        | .rParen =>
          let (frames', out') := closeForRParen sp st2.frames st2.out
          emit { st2 with frames := frames', out := out', prevLine := line } tok
        | .kwLet =>
          emit { st2 with pending := some .letBlock, prevLine := line } tok
        | .kwOf =>
          emit { st2 with pending := some .caseBlock, prevLine := line } tok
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
