import Xylem.Core.Layout

namespace Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for the Elm-Style Off-Side Layout Pass (`Xylem/Core/Layout.lean`):
- **Dyck Virtual-Brace Balance (`insertLayout_dyck_valid`, `insertLayout_dyck_balanced_of_eof`,
  `insertLayout_vBrace_counts_eq`, `insertLayout_prefix_close_le_open`):**
  for any lexer token stream free of pre-existing virtual tokens, `insertLayout` NEVER emits an
  unmatched `vClose` (prefix nesting depth is non-negative at every position), and whenever the
  stream contains `.eof`, `vOpen` and `vClose` counts are strictly equal (`dyckBalance = some 0`).
- **Exact Source-Token Preservation (`insertLayout_preserves_source_tokens`):**
  filtering out virtual layout tokens (`vOpen`, `vClose`, `vSemi`) from `insertLayout tokens`
  recovers the EXACT input token sequence up to and including the first `.eof` — layout insertion
  never drops, duplicates, reorders, or alters any source token.
- **EOF Termination (`insertLayout_ends_with_eof`):**
  any input stream containing `.eof` produces output ending with `.eof`.
-/

/-- True iff `k` is a synthetic virtual layout token emitted exclusively by `Layout.lean`. -/
def isVirtualTok : TokKind -> Bool
  | .vOpen | .vClose | .vSemi => true
  | _ => false

/-- Predicate stating an input token stream contains no pre-existing virtual layout tokens. -/
def NoVirtualToks (ts : List Token) : Prop :=
  ∀ t ∈ ts, isVirtualTok t.kind = false

/-- Count of open indentation frames currently on the layout stack. -/
def countIndented : List LayoutFrame -> Nat
  | [] => 0
  | .indented _ _ :: rest => countIndented rest + 1
  | .paren :: rest | .brace :: rest | .bracket :: rest => countIndented rest

/-- Left-to-right Dyck nesting checker for virtual braces (`vOpen` = `+1`, `vClose` = `-1`).
    Returns `none` iff nesting depth ever goes negative (an unmatched `vClose`). -/
def dyckBalance (depth : Nat) : List Token -> Option Nat
  | [] => some depth
  | t :: rest =>
    match t.kind with
    | .vOpen => dyckBalance (depth + 1) rest
    | .vClose =>
      match depth with
      | 0 => none
      | d' + 1 => dyckBalance d' rest
    | _ => dyckBalance depth rest

/-- Exact count of `.vOpen` tokens in `ts`. -/
def countVOpen : List Token -> Nat
  | [] => 0
  | t :: rest => (match t.kind with | .vOpen => 1 | _ => 0) + countVOpen rest

/-- Exact count of `.vClose` tokens in `ts`. -/
def countVClose : List Token -> Nat
  | [] => 0
  | t :: rest => (match t.kind with | .vClose => 1 | _ => 0) + countVClose rest

/-- Strip all synthetic virtual layout tokens (`vOpen`, `vClose`, `vSemi`). -/
def stripVirtual (ts : List Token) : List Token :=
  ts.filter (fun t => !isVirtualTok t.kind)

/-- Prefix of `ts` up to and including the first `.eof` token (or all of `ts` if no `.eof`). -/
def takeUpToEof : List Token -> List Token
  | [] => []
  | t :: rest =>
    match t.kind with
    | .eof => [t]
    | _ => t :: takeUpToEof rest

/-- Whether a token list contains an `.eof` token. -/
def hasEof (ts : List Token) : Prop :=
  ∃ t ∈ ts, t.kind = .eof

/-! ### 1. Dyck Balance & Virtual-Strip Helpers -/

theorem dyckBalance_append (d : Nat) (xs ys : List Token) :
    dyckBalance d (xs ++ ys) = (dyckBalance d xs).bind (fun d' => dyckBalance d' ys) := by
  induction xs generalizing d with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.cons_append, dyckBalance]
    cases t.kind <;> try exact ih d
    · exact ih (d + 1)
    · cases d with
      | zero => rfl
      | succ d' => exact ih d'

private theorem dyckBalance_push_vOpen {out : List Token} {d : Nat} (sp : Span)
    (h : dyckBalance 0 out.reverse = some d) :
    dyckBalance 0 (Token.mk .vOpen sp :: out).reverse = some (d + 1) := by
  simp only [List.reverse_cons, dyckBalance_append, h, Option.bind_some, dyckBalance]

private theorem dyckBalance_push_vClose {out : List Token} {d : Nat} (sp : Span)
    (h : dyckBalance 0 out.reverse = some (d + 1)) :
    dyckBalance 0 (Token.mk .vClose sp :: out).reverse = some d := by
  simp only [List.reverse_cons, dyckBalance_append, h, Option.bind_some, dyckBalance]

private theorem dyckBalance_push_nonBrace {out : List Token} {d : Nat} (tok : Token)
    (hNotOpen : tok.kind ≠ .vOpen) (hNotClose : tok.kind ≠ .vClose)
    (h : dyckBalance 0 out.reverse = some d) :
    dyckBalance 0 (tok :: out).reverse = some d := by
  rw [List.reverse_cons, dyckBalance_append, h]
  simp only [Option.bind_some]
  unfold dyckBalance
  cases hk : tok.kind
  all_goals first | rfl | exact absurd hk hNotOpen | exact absurd hk hNotClose

private theorem dyckBalance_push_nonVirtual {out : List Token} {d : Nat} (tok : Token)
    (hNV : isVirtualTok tok.kind = false)
    (h : dyckBalance 0 out.reverse = some d) :
    dyckBalance 0 (tok :: out).reverse = some d := by
  apply dyckBalance_push_nonBrace tok
  · intro hk; rw [hk] at hNV; cases hNV
  · intro hk; rw [hk] at hNV; cases hNV
  · exact h

private theorem dyckBalance_push_vSemi {out : List Token} {d : Nat} (sp : Span)
    (h : dyckBalance 0 out.reverse = some d) :
    dyckBalance 0 (Token.mk .vSemi sp :: out).reverse = some d :=
  dyckBalance_push_nonBrace (Token.mk .vSemi sp) (fun h => by cases h) (fun h => by cases h) h

private theorem dyckBalance_push_emptyBlock {out : List Token} {d : Nat} (sp : Span)
    (h : dyckBalance 0 out.reverse = some d) :
    dyckBalance 0 (Token.mk .vClose sp :: Token.mk .vOpen sp :: out).reverse = some d :=
  dyckBalance_push_vClose sp (dyckBalance_push_vOpen sp h)

private theorem stripVirtual_cons_vClose (sp : Span) (out : List Token) :
    stripVirtual (Token.mk .vClose sp :: out).reverse = stripVirtual out.reverse := by
  simp [stripVirtual, List.filter_append, isVirtualTok]

private theorem stripVirtual_cons_vOpen (sp : Span) (out : List Token) :
    stripVirtual (Token.mk .vOpen sp :: out).reverse = stripVirtual out.reverse := by
  simp [stripVirtual, List.filter_append, isVirtualTok]

private theorem stripVirtual_cons_vSemi (sp : Span) (out : List Token) :
    stripVirtual (Token.mk .vSemi sp :: out).reverse = stripVirtual out.reverse := by
  simp [stripVirtual, List.filter_append, isVirtualTok]

private theorem stripVirtual_cons_nonVirtual (tok : Token) (out : List Token)
    (hNV : isVirtualTok tok.kind = false) :
    stripVirtual (tok :: out).reverse = stripVirtual out.reverse ++ [tok] := by
  simp [stripVirtual, List.filter_append, hNV]

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => simpa [List.cons_append] using ih

/-! ### 2. Closing-Helper Invariants (Dyck Balance & Source-Token Preservation) -/

private theorem closeDedent_inv (col : Nat) (sp : Span) (frames : List LayoutFrame) (out : List Token)
    (hBal : dyckBalance 0 out.reverse = some (countIndented frames)) :
    let r := closeDedent col sp frames out
    dyckBalance 0 r.2.reverse = some (countIndented r.1) ∧
    stripVirtual r.2.reverse = stripVirtual out.reverse := by
  induction frames generalizing out with
  | nil => exact ⟨hBal, rfl⟩
  | cons fr rest ih =>
    cases fr with
    | indented bcol k =>
      unfold closeDedent
      dsimp only
      split
      · have h1 : dyckBalance 0 (Token.mk .vClose sp :: out).reverse = some (countIndented rest) :=
          dyckBalance_push_vClose sp (by simpa [countIndented] using hBal)
        have ⟨hb, hs⟩ := ih (Token.mk .vClose sp :: out) h1
        exact ⟨hb, by rw [hs, stripVirtual_cons_vClose]⟩
      · exact ⟨hBal, rfl⟩
    | paren | brace | bracket => exact ⟨hBal, rfl⟩

private theorem closeForIn_inv (sp : Span) (frames : List LayoutFrame) (out : List Token)
    (hBal : dyckBalance 0 out.reverse = some (countIndented frames)) :
    let r := closeForIn sp frames out
    dyckBalance 0 r.2.reverse = some (countIndented r.1) ∧
    stripVirtual r.2.reverse = stripVirtual out.reverse := by
  induction frames generalizing out with
  | nil => exact ⟨hBal, rfl⟩
  | cons fr rest ih =>
    cases fr with
    | indented _ k =>
      cases k with
      | letBlock =>
        unfold closeForIn
        exact ⟨dyckBalance_push_vClose sp (by simpa [countIndented] using hBal),
               stripVirtual_cons_vClose sp out⟩
      | caseBlock | guardBlock =>
        unfold closeForIn
        have h1 : dyckBalance 0 (Token.mk .vClose sp :: out).reverse = some (countIndented rest) :=
          dyckBalance_push_vClose sp (by simpa [countIndented] using hBal)
        have ⟨hb, hs⟩ := ih (Token.mk .vClose sp :: out) h1
        exact ⟨hb, by rw [hs, stripVirtual_cons_vClose]⟩
    | paren | brace | bracket => exact ⟨hBal, rfl⟩

private theorem closeForRParen_inv (sp : Span) (frames : List LayoutFrame) (out : List Token)
    (hBal : dyckBalance 0 out.reverse = some (countIndented frames)) :
    let r := closeForRParen sp frames out
    dyckBalance 0 r.2.reverse = some (countIndented r.1) ∧
    stripVirtual r.2.reverse = stripVirtual out.reverse := by
  induction frames generalizing out with
  | nil => exact ⟨hBal, rfl⟩
  | cons fr rest ih =>
    cases fr with
    | paren => exact ⟨by simpa [closeForRParen, countIndented] using hBal, rfl⟩
    | indented _ _ =>
      unfold closeForRParen
      have h1 : dyckBalance 0 (Token.mk .vClose sp :: out).reverse = some (countIndented rest) :=
        dyckBalance_push_vClose sp (by simpa [countIndented] using hBal)
      have ⟨hb, hs⟩ := ih (Token.mk .vClose sp :: out) h1
      exact ⟨hb, by rw [hs, stripVirtual_cons_vClose]⟩
    | brace | bracket => exact ⟨hBal, rfl⟩

private theorem closeForRBrace_inv (sp : Span) (frames : List LayoutFrame) (out : List Token)
    (hBal : dyckBalance 0 out.reverse = some (countIndented frames)) :
    let r := closeForRBrace sp frames out
    dyckBalance 0 r.2.reverse = some (countIndented r.1) ∧
    stripVirtual r.2.reverse = stripVirtual out.reverse := by
  induction frames generalizing out with
  | nil => exact ⟨hBal, rfl⟩
  | cons fr rest ih =>
    cases fr with
    | brace => exact ⟨by simpa [closeForRBrace, countIndented] using hBal, rfl⟩
    | indented _ _ =>
      unfold closeForRBrace
      have h1 : dyckBalance 0 (Token.mk .vClose sp :: out).reverse = some (countIndented rest) :=
        dyckBalance_push_vClose sp (by simpa [countIndented] using hBal)
      have ⟨hb, hs⟩ := ih (Token.mk .vClose sp :: out) h1
      exact ⟨hb, by rw [hs, stripVirtual_cons_vClose]⟩
    | paren | bracket => exact ⟨hBal, rfl⟩

private theorem closeForRBracket_inv (sp : Span) (frames : List LayoutFrame) (out : List Token)
    (hBal : dyckBalance 0 out.reverse = some (countIndented frames)) :
    let r := closeForRBracket sp frames out
    dyckBalance 0 r.2.reverse = some (countIndented r.1) ∧
    stripVirtual r.2.reverse = stripVirtual out.reverse := by
  induction frames generalizing out with
  | nil => exact ⟨hBal, rfl⟩
  | cons fr rest ih =>
    cases fr with
    | bracket => exact ⟨by simpa [closeForRBracket, countIndented] using hBal, rfl⟩
    | indented _ _ =>
      unfold closeForRBracket
      have h1 : dyckBalance 0 (Token.mk .vClose sp :: out).reverse = some (countIndented rest) :=
        dyckBalance_push_vClose sp (by simpa [countIndented] using hBal)
      have ⟨hb, hs⟩ := ih (Token.mk .vClose sp :: out) h1
      exact ⟨hb, by rw [hs, stripVirtual_cons_vClose]⟩
    | paren | brace => exact ⟨hBal, rfl⟩

private theorem closeForComma_inv (sp : Span) (frames : List LayoutFrame) (out : List Token)
    (hBal : dyckBalance 0 out.reverse = some (countIndented frames)) :
    let r := closeForComma sp frames out
    dyckBalance 0 r.2.reverse = some (countIndented r.1) ∧
    stripVirtual r.2.reverse = stripVirtual out.reverse := by
  unfold closeForComma
  split
  · exact ⟨hBal, rfl⟩
  · have hGo : ∀ (fs : List LayoutFrame) (acc : List Token),
        dyckBalance 0 acc.reverse = some (countIndented fs) ->
        let r := closeForComma.go sp fs acc
        dyckBalance 0 r.2.reverse = some (countIndented r.1) ∧
        stripVirtual r.2.reverse = stripVirtual acc.reverse := by
      intro fs
      induction fs with
      | nil => intro acc h; exact ⟨h, rfl⟩
      | cons fr rest ih =>
        intro acc h
        cases fr with
        | indented _ _ =>
          unfold closeForComma.go
          have h1 : dyckBalance 0 (Token.mk .vClose sp :: acc).reverse = some (countIndented rest) :=
            dyckBalance_push_vClose sp (by simpa [countIndented] using h)
          have ⟨hb, hs⟩ := ih (Token.mk .vClose sp :: acc) h1
          exact ⟨hb, by rw [hs, stripVirtual_cons_vClose]⟩
        | paren | brace | bracket => exact ⟨h, rfl⟩
    exact hGo frames out hBal

private theorem closeAllAtEof_inv (sp : Span) (frames : List LayoutFrame) (out : List Token)
    (hBal : dyckBalance 0 out.reverse = some (countIndented frames)) :
    dyckBalance 0 (closeAllAtEof sp frames out).reverse = some 0 ∧
    stripVirtual (closeAllAtEof sp frames out).reverse = stripVirtual out.reverse := by
  induction frames generalizing out with
  | nil => exact ⟨by simpa [closeAllAtEof, countIndented] using hBal, rfl⟩
  | cons fr rest ih =>
    cases fr with
    | indented _ _ =>
      unfold closeAllAtEof
      have h1 : dyckBalance 0 (Token.mk .vClose sp :: out).reverse = some (countIndented rest) :=
        dyckBalance_push_vClose sp (by simpa [countIndented] using hBal)
      have ⟨hb, hs⟩ := ih (Token.mk .vClose sp :: out) h1
      exact ⟨hb, by rw [hs, stripVirtual_cons_vClose]⟩
    | paren | brace | bracket =>
      exact ih out (by simpa [countIndented] using hBal)

/-! ### 3. Single-Step Non-EOF State Transition Invariant -/

/-- Exact one-step state transition of `applyLayoutLoop` for any non-`.eof` token. -/
private def layoutNonEofStep (tok : Token) (rest : List Token) (st : LayoutState) : LayoutState :=
  let sp := tok.span
  let line := sp.startPos.line
  let col := sp.startPos.col
  let isNewLine := line > st.prevLine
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
          if col == bcol then Token.mk .vSemi sp :: out1 else out1
        | .paren :: _ | .brace :: _ | .bracket :: _ => out1
        | [] =>
          if col == 1 then Token.mk .vSemi sp :: out1 else out1
      { st1 with frames := frames1, out := out2 }
    else
      st1
  match tok.kind with
  | .kwIn =>
    if closedEmptyLet then emit { st2 with prevLine := line } tok
    else
      let (frames', out') := closeForIn sp st2.frames st2.out
      emit { st2 with frames := frames', out := out', prevLine := line } tok
  | .comma =>
    let (frames', out') := closeForComma sp st2.frames st2.out
    emit { st2 with frames := frames', out := out', prevLine := line } tok
  | .lParen => emit { st2 with frames := .paren :: st2.frames, prevLine := line } tok
  | .rParen =>
    let (frames', out') := closeForRParen sp st2.frames st2.out
    emit { st2 with frames := frames', out := out', prevLine := line } tok
  | .lBrace => emit { st2 with frames := .brace :: st2.frames, prevLine := line } tok
  | .rBrace =>
    let (frames', out') := closeForRBrace sp st2.frames st2.out
    emit { st2 with frames := frames', out := out', prevLine := line } tok
  | .lBracket => emit { st2 with frames := .bracket :: st2.frames, prevLine := line } tok
  | .rBracket =>
    let (frames', out') := closeForRBracket sp st2.frames st2.out
    emit { st2 with frames := frames', out := out', prevLine := line } tok
  | .kwLet => emit { st2 with pending := some BlockKind.letBlock, prevLine := line } tok
  | .kwOf => emit { st2 with pending := some BlockKind.caseBlock, prevLine := line } tok
  | .kwCase =>
    let nextIsPipe := match (generalizing := false) rest with | nextTok :: _ => nextTok.kind == TokKind.pipe | [] => false
    let pend : Option BlockKind := if nextIsPipe then some BlockKind.guardBlock else none
    emit { st2 with pending := pend, prevLine := line } tok
  | _ => emit { st2 with prevLine := line } tok

private theorem applyLayoutLoop_nonEof_eq (tok : Token) (rest : List Token) (st : LayoutState)
    (hNe : tok.kind ≠ .eof) :
    applyLayoutLoop (tok :: rest) st = applyLayoutLoop rest (layoutNonEofStep tok rest st) := by
  conv => lhs; unfold applyLayoutLoop
  unfold layoutNonEofStep
  cases hK : tok.kind <;> first | exact absurd hK hNe | rfl

private theorem layoutNonEofStep_inv (tok : Token) (rest : List Token) (st : LayoutState)
    (hTokNV : isVirtualTok tok.kind = false)
    (hBal : dyckBalance 0 st.out.reverse = some (countIndented st.frames)) :
    let st3 := layoutNonEofStep tok rest st
    dyckBalance 0 st3.out.reverse = some (countIndented st3.frames) ∧
    stripVirtual st3.out.reverse = stripVirtual st.out.reverse ++ [tok] := by
  unfold layoutNonEofStep
  dsimp only
  -- Phase 1: pending open/empty-block
  have hP1 :
      ∀ (isExp : Bool),
      let p :=
        match pendingBlock st tok rest with
        | some k =>
          if k == BlockKind.letBlock && tok.kind == TokKind.kwIn then
            (emit (emit { st with pending := none } (Token.mk .vOpen tok.span)) (Token.mk .vClose tok.span), true, true)
          else if isExp ||
              (decide (tok.span.startPos.line > st.prevLine) && match enclosingIndentCol st.frames with
                            | some outerCol => decide (tok.span.startPos.col <= outerCol)
                            | none => false) then
            (emit (emit { st with pending := none } (Token.mk .vOpen tok.span)) (Token.mk .vClose tok.span), false, false)
          else
            (emit { st with pending := none, frames := .indented tok.span.startPos.col k :: st.frames }
              (Token.mk .vOpen tok.span), true, false)
        | none => (st, false, false)
      dyckBalance 0 p.1.out.reverse = some (countIndented p.1.frames) ∧
      stripVirtual p.1.out.reverse = stripVirtual st.out.reverse := by
    intro isExp
    cases pendingBlock st tok rest with
    | none => exact ⟨hBal, rfl⟩
    | some k =>
      dsimp only
      split
      · refine ⟨dyckBalance_push_emptyBlock tok.span hBal, ?_⟩
        simp only [emit]
        rw [stripVirtual_cons_vClose, stripVirtual_cons_vOpen]
      · cases hCond : (isExp ||
              (decide (tok.span.startPos.line > st.prevLine) && match enclosingIndentCol st.frames with
                            | some outerCol => decide (tok.span.startPos.col <= outerCol)
                            | none => false))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · simpa [emit, countIndented] using dyckBalance_push_vOpen tok.span hBal
          · simp only [emit]; rw [stripVirtual_cons_vOpen]
        · simp only [↓reduceIte]
          refine ⟨dyckBalance_push_emptyBlock tok.span hBal, ?_⟩
          simp only [emit]
          rw [stripVirtual_cons_vClose, stripVirtual_cons_vOpen]
  -- Phase 2: dedent & vSemi
  have hP2 :
      ∀ (st1 : LayoutState) (openedNow isExp : Bool),
      dyckBalance 0 st1.out.reverse = some (countIndented st1.frames) ->
      stripVirtual st1.out.reverse = stripVirtual st.out.reverse ->
      let st2 :=
        if !openedNow && decide (tok.span.startPos.line > st.prevLine) && !isExp then
          let r := closeDedent tok.span.startPos.col tok.span st1.frames st1.out
          let out2 :=
            match r.1 with
            | .indented bcol _ :: _ =>
              if tok.span.startPos.col == bcol then Token.mk .vSemi tok.span :: r.2 else r.2
            | .paren :: _ | .brace :: _ | .bracket :: _ => r.2
            | [] =>
              if tok.span.startPos.col == 1 then Token.mk .vSemi tok.span :: r.2 else r.2
          { st1 with frames := r.1, out := out2 }
        else st1
      dyckBalance 0 st2.out.reverse = some (countIndented st2.frames) ∧
      stripVirtual st2.out.reverse = stripVirtual st.out.reverse := by
    intro st1 openedNow isExp hB1 hS1
    dsimp only
    split
    · have ⟨hBD, hSD⟩ := closeDedent_inv tok.span.startPos.col tok.span st1.frames st1.out hB1
      cases hF : (closeDedent tok.span.startPos.col tok.span st1.frames st1.out).1 with
      | nil =>
        dsimp only
        split
        · exact ⟨dyckBalance_push_vSemi tok.span (by simpa [hF] using hBD),
                 by rw [stripVirtual_cons_vSemi, hSD, hS1]⟩
        · exact ⟨by simpa [hF] using hBD, by rw [hSD, hS1]⟩
      | cons fr frs =>
        cases fr with
        | indented bcol k =>
          dsimp only
          split
          · exact ⟨dyckBalance_push_vSemi tok.span (by simpa [hF] using hBD),
                   by rw [stripVirtual_cons_vSemi, hSD, hS1]⟩
          · exact ⟨by simpa [hF] using hBD, by rw [hSD, hS1]⟩
        | paren | brace | bracket =>
          exact ⟨by simpa [hF] using hBD, by rw [hSD, hS1]⟩
    · exact ⟨hB1, hS1⟩
  -- Phase 3: token dispatch
  have hP3 :
      ∀ (st2 : LayoutState) (closedEmptyLet : Bool),
      dyckBalance 0 st2.out.reverse = some (countIndented st2.frames) ->
      stripVirtual st2.out.reverse = stripVirtual st.out.reverse ->
      let st3 :=
        match tok.kind with
        | .kwIn =>
          if closedEmptyLet then emit { st2 with prevLine := tok.span.startPos.line } tok
          else
            let r := closeForIn tok.span st2.frames st2.out
            emit { st2 with frames := r.1, out := r.2, prevLine := tok.span.startPos.line } tok
        | .comma =>
          let r := closeForComma tok.span st2.frames st2.out
          emit { st2 with frames := r.1, out := r.2, prevLine := tok.span.startPos.line } tok
        | .lParen => emit { st2 with frames := .paren :: st2.frames, prevLine := tok.span.startPos.line } tok
        | .rParen =>
          let r := closeForRParen tok.span st2.frames st2.out
          emit { st2 with frames := r.1, out := r.2, prevLine := tok.span.startPos.line } tok
        | .lBrace => emit { st2 with frames := .brace :: st2.frames, prevLine := tok.span.startPos.line } tok
        | .rBrace =>
          let r := closeForRBrace tok.span st2.frames st2.out
          emit { st2 with frames := r.1, out := r.2, prevLine := tok.span.startPos.line } tok
        | .lBracket => emit { st2 with frames := .bracket :: st2.frames, prevLine := tok.span.startPos.line } tok
        | .rBracket =>
          let r := closeForRBracket tok.span st2.frames st2.out
          emit { st2 with frames := r.1, out := r.2, prevLine := tok.span.startPos.line } tok
        | .kwLet => emit { st2 with pending := some BlockKind.letBlock, prevLine := tok.span.startPos.line } tok
        | .kwOf => emit { st2 with pending := some BlockKind.caseBlock, prevLine := tok.span.startPos.line } tok
        | .kwCase =>
          let nextIsPipe := match (generalizing := false) rest with | nextTok :: _ => nextTok.kind == TokKind.pipe | [] => false
          let pend : Option BlockKind := if nextIsPipe then some BlockKind.guardBlock else none
          emit { st2 with pending := pend, prevLine := tok.span.startPos.line } tok
        | _ => emit { st2 with prevLine := tok.span.startPos.line } tok
      dyckBalance 0 st3.out.reverse = some (countIndented st3.frames) ∧
      stripVirtual st3.out.reverse = stripVirtual st.out.reverse ++ [tok] := by
    intro st2 closedEmptyLet hB2 hS2
    cases tok.kind <;> dsimp only [emit]
    all_goals
      first
      | (split
         · exact ⟨dyckBalance_push_nonVirtual tok hTokNV hB2,
                  by rw [stripVirtual_cons_nonVirtual tok _ hTokNV, hS2]⟩
         · have ⟨hBC, hSC⟩ := closeForIn_inv tok.span st2.frames st2.out hB2
           exact ⟨dyckBalance_push_nonVirtual tok hTokNV hBC,
                  by rw [stripVirtual_cons_nonVirtual tok _ hTokNV, hSC, hS2]⟩)
      | (have ⟨hBC, hSC⟩ := closeForComma_inv tok.span st2.frames st2.out hB2
         exact ⟨dyckBalance_push_nonVirtual tok hTokNV hBC,
                by rw [stripVirtual_cons_nonVirtual tok _ hTokNV, hSC, hS2]⟩)
      | (have ⟨hBC, hSC⟩ := closeForRParen_inv tok.span st2.frames st2.out hB2
         exact ⟨dyckBalance_push_nonVirtual tok hTokNV hBC,
                by rw [stripVirtual_cons_nonVirtual tok _ hTokNV, hSC, hS2]⟩)
      | (have ⟨hBC, hSC⟩ := closeForRBrace_inv tok.span st2.frames st2.out hB2
         exact ⟨dyckBalance_push_nonVirtual tok hTokNV hBC,
                by rw [stripVirtual_cons_nonVirtual tok _ hTokNV, hSC, hS2]⟩)
      | (have ⟨hBC, hSC⟩ := closeForRBracket_inv tok.span st2.frames st2.out hB2
         exact ⟨dyckBalance_push_nonVirtual tok hTokNV hBC,
                by rw [stripVirtual_cons_nonVirtual tok _ hTokNV, hSC, hS2]⟩)
      | exact ⟨by simpa [countIndented] using dyckBalance_push_nonVirtual tok hTokNV hB2,
               by rw [stripVirtual_cons_nonVirtual tok _ hTokNV, hS2]⟩
  let isExp : Bool :=
    tok.kind == TokKind.kwIn || tok.kind == TokKind.rParen
      || tok.kind == TokKind.rBrace || tok.kind == TokKind.rBracket
      || (tok.kind == TokKind.comma && hasEnclosingDelim st.frames)
  have h1 := hP1 isExp
  let p :=
    match pendingBlock st tok rest with
    | some k =>
      if k == BlockKind.letBlock && tok.kind == TokKind.kwIn then
        (emit (emit { st with pending := none } (Token.mk .vOpen tok.span)) (Token.mk .vClose tok.span), true, true)
      else if isExp ||
          (decide (tok.span.startPos.line > st.prevLine) && match enclosingIndentCol st.frames with
                        | some outerCol => decide (tok.span.startPos.col <= outerCol)
                        | none => false) then
        (emit (emit { st with pending := none } (Token.mk .vOpen tok.span)) (Token.mk .vClose tok.span), false, false)
      else
        (emit { st with pending := none, frames := .indented tok.span.startPos.col k :: st.frames }
          (Token.mk .vOpen tok.span), true, false)
    | none => (st, false, false)
  have h2 := hP2 p.1 p.2.1 isExp h1.1 h1.2
  exact hP3 _ p.2.2 h2.1 h2.2

/-! ### 4. Main `applyLayoutLoop` & `insertLayout` Soundness Theorems -/

private theorem applyLayoutLoop_inv (tokens : List Token) (st : LayoutState)
    (hNV : NoVirtualToks tokens)
    (hBal : dyckBalance 0 st.out.reverse = some (countIndented st.frames)) :
    (∃ d, dyckBalance 0 (applyLayoutLoop tokens st) = some d) ∧
    (hasEof tokens -> dyckBalance 0 (applyLayoutLoop tokens st) = some 0) ∧
    (hasEof tokens -> (applyLayoutLoop tokens st).getLast?.map (·.kind) = some .eof) ∧
    stripVirtual (applyLayoutLoop tokens st) = stripVirtual st.out.reverse ++ takeUpToEof tokens := by
  induction tokens generalizing st with
  | nil =>
    refine ⟨⟨countIndented st.frames, hBal⟩, ?_, ?_, ?_⟩
    · intro ⟨_, hMem, _⟩; cases hMem
    · intro ⟨_, hMem, _⟩; cases hMem
    · simp [applyLayoutLoop, takeUpToEof]
  | cons tok rest ih =>
    have hTokNV : isVirtualTok tok.kind = false := hNV tok (List.Mem.head _)
    have hRestNV : NoVirtualToks rest := fun t ht => hNV t (List.Mem.tail _ ht)
    by_cases hEofTok : tok.kind = .eof
    · have hTokEq : tok = Token.mk .eof tok.span := by
        cases tok; simp at hEofTok; subst hEofTok; rfl
      unfold applyLayoutLoop
      rw [hEofTok]
      dsimp only
      cases st.pending with
      | none =>
        dsimp only
        have ⟨hEndBal, hEndStrip⟩ := closeAllAtEof_inv tok.span st.frames st.out hBal
        have hBalFinal :
            dyckBalance 0 (Token.mk .eof tok.span :: closeAllAtEof tok.span st.frames st.out).reverse = some 0 :=
          dyckBalance_push_nonBrace (Token.mk .eof tok.span) (fun h => by cases h) (fun h => by cases h) hEndBal
        refine ⟨⟨0, hBalFinal⟩, fun _ => hBalFinal, ?_, ?_⟩
        · intro _
          rw [List.reverse_cons, getLast?_append_singleton]; rfl
        · rw [stripVirtual_cons_nonVirtual (Token.mk .eof tok.span) _ rfl, hEndStrip]
          simp [takeUpToEof, hEofTok, ← hTokEq]
      | some _ =>
        dsimp only [emit]
        have hBal1 : dyckBalance 0 (Token.mk .vClose tok.span :: Token.mk .vOpen tok.span :: st.out).reverse =
            some (countIndented st.frames) := dyckBalance_push_emptyBlock tok.span hBal
        have ⟨hEndBal, hEndStrip⟩ := closeAllAtEof_inv tok.span st.frames _ hBal1
        have hBalFinal :
            dyckBalance 0 (Token.mk .eof tok.span :: closeAllAtEof tok.span st.frames _).reverse = some 0 :=
          dyckBalance_push_nonBrace (Token.mk .eof tok.span) (fun h => by cases h) (fun h => by cases h) hEndBal
        refine ⟨⟨0, hBalFinal⟩, fun _ => hBalFinal, ?_, ?_⟩
        · intro _
          rw [List.reverse_cons, getLast?_append_singleton]; rfl
        · rw [stripVirtual_cons_nonVirtual (Token.mk .eof tok.span) _ rfl, hEndStrip,
              stripVirtual_cons_vClose, stripVirtual_cons_vOpen]
          simp [takeUpToEof, hEofTok, ← hTokEq]
    · rw [applyLayoutLoop_nonEof_eq tok rest st hEofTok]
      have ⟨hB3, hS3⟩ := layoutNonEofStep_inv tok rest st hTokNV hBal
      have ⟨hDyck, hEof0, hEofLast, hStrip⟩ := ih _ hRestNV hB3
      have hEofRest : hasEof (tok :: rest) -> hasEof rest := by
        intro ⟨t, ht, htk⟩
        cases ht with
        | head => exact absurd htk hEofTok
        | tail _ hm => exact ⟨t, hm, htk⟩
      have hTake : takeUpToEof (tok :: rest) = tok :: takeUpToEof rest := by
        conv => lhs; unfold takeUpToEof
        cases hK : tok.kind <;> first | exact absurd hK hEofTok | rfl
      refine ⟨hDyck, fun h => hEof0 (hEofRest h), fun h => hEofLast (hEofRest h), ?_⟩
      rw [hStrip, hS3, hTake, List.append_assoc]; rfl

theorem insertLayout_nil : insertLayout [] = [] := rfl

/-- **Prefix Non-Negativity (Valid Dyck Nesting):**
    For any input token stream free of pre-existing virtual tokens, `insertLayout` NEVER emits
    an unmatched `.vClose` at any prefix position. -/
theorem insertLayout_dyck_valid (tokens : List Token) (hNV : NoVirtualToks tokens) :
    ∃ d, dyckBalance 0 (insertLayout tokens) = some d :=
  (applyLayoutLoop_inv tokens _ hNV rfl).1

/-- **Full Virtual-Brace Balance at EOF:**
    Whenever `tokens` contains `.eof` (as every `Lexer.lex` output does) and has no pre-existing
    virtual tokens, `insertLayout tokens` is completely Dyck-balanced (`dyckBalance = some 0`). -/
theorem insertLayout_dyck_balanced_of_eof (tokens : List Token)
    (hNV : NoVirtualToks tokens) (hEof : hasEof tokens) :
    dyckBalance 0 (insertLayout tokens) = some 0 :=
  (applyLayoutLoop_inv tokens _ hNV rfl).2.1 hEof

/-- Exact count conservation along any valid Dyck run. -/
theorem dyckBalance_implies_counts_eq (d d' : Nat) (ts : List Token)
    (h : dyckBalance d ts = some d') :
    d + countVOpen ts = d' + countVClose ts := by
  induction ts generalizing d with
  | nil =>
    simp only [dyckBalance, Option.some.injEq] at h
    simp [countVOpen, countVClose, h]
  | cons t rest ih =>
    rcases t with ⟨kind, sp⟩
    cases kind <;> simp only [dyckBalance, countVOpen, countVClose] at h ⊢
    all_goals
      first
      | (have hSub := ih (d + 1) h; omega)
      | (cases d with
         | zero => cases h
         | succ d0 => have hSub := ih d0 h; omega)
      | (have hSub := ih d h; omega)

/-- **Strict `vOpen`/`vClose` Count Equality:**
    For any EOF-terminated lexer token stream, `insertLayout` emits the exact same number of
    `vOpen` and `vClose` tokens. -/
theorem insertLayout_vBrace_counts_eq (tokens : List Token)
    (hNV : NoVirtualToks tokens) (hEof : hasEof tokens) :
    countVOpen (insertLayout tokens) = countVClose (insertLayout tokens) := by
  have h0 := insertLayout_dyck_balanced_of_eof tokens hNV hEof
  have hEq := dyckBalance_implies_counts_eq 0 0 (insertLayout tokens) h0
  omega

/-- **Exact Prefix Non-Negativity Bound:**
    At every prefix `p` of `insertLayout tokens`, `countVClose p ≤ countVOpen p`. -/
theorem insertLayout_prefix_close_le_open (tokens p s : List Token)
    (hNV : NoVirtualToks tokens) (hSplit : insertLayout tokens = p ++ s) :
    countVClose p ≤ countVOpen p := by
  rcases insertLayout_dyck_valid tokens hNV with ⟨d, hd⟩
  rw [hSplit, dyckBalance_append] at hd
  cases hp : dyckBalance 0 p with
  | none => simp [hp] at hd
  | some dp =>
    have hEq := dyckBalance_implies_counts_eq 0 dp p hp
    omega

/-- **Exact Source-Token Preservation (`insertLayout_preserves_source_tokens`):**
    Filtering out virtual layout tokens (`vOpen`, `vClose`, `vSemi`) from `insertLayout tokens`
    recovers the exact input token sequence up to and including the first `.eof`. -/
theorem insertLayout_preserves_source_tokens (tokens : List Token) (hNV : NoVirtualToks tokens) :
    stripVirtual (insertLayout tokens) = takeUpToEof tokens := by
  cases tokens with
  | nil => rfl
  | cons t rest =>
    have h := (applyLayoutLoop_inv (t :: rest)
      { frames := [], pending := none, prevLine := t.span.startPos.line, out := [] } hNV rfl).2.2.2
    simpa [insertLayout, stripVirtual] using h

/-- **EOF Termination:**
    Any input token stream containing `.eof` produces layout output ending in `.eof`. -/
theorem insertLayout_ends_with_eof (tokens : List Token)
    (hNV : NoVirtualToks tokens) (hEof : hasEof tokens) :
    (insertLayout tokens).getLast?.map (·.kind) = some .eof :=
  (applyLayoutLoop_inv tokens _ hNV rfl).2.2.1 hEof

end Xylem.Core
