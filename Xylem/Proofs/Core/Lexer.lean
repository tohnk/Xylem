import Xylem.Core.Lexer
import Xylem.Proofs.Core.Layout

namespace Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for the Xylem Lexer (`Xylem/Core/Lexer.lean`):
- **Character & Position Invariants:** disjoint identifier starts, `$` exclusion from user
  identifiers (guaranteeing compiler-internal `$` names never collide with lexed source names),
  `hexVal? < 16`, and strict UTF-8 byte-offset advancement (`advancePos_offset_gt`).
- **Fuel Sufficiency / Totality (`lex_never_exhausts_fuel`):**
  every non-empty step of `lexLoop` consumes at least one character across all sub-scanners
  (comments, identifiers, decimal/hex/float numbers, chars, lifetimes, strings), so `lex input`
  NEVER fails with `"internal lexer fuel exhausted"` for any input string.
- **Output Structure & Span Monotonicity (`lex_output_structure`, `lex_spans_ordered`):**
  every `.ok toks` output of `lex` consists of non-EOF, non-virtual tokens with strictly positive
  span widths followed by a single trailing `.eof`, with monotonically non-decreasing byte offsets
  between every adjacent token pair.
- **Cross-Module `Lexer` -> `Layout` Pipeline Composition:**
  composing `lex` with `Xylem.Proofs.Core.Layout` proves that for ANY lexed source string,
  `insertLayout` is fully Dyck-balanced (`dyckBalance = some 0`), preserves every single lexed
  token (`stripVirtual (insertLayout toks) = toks`), and ends with `.eof`.
- **Keyword, `TokKind.describe`, and Rejection Soundness:**
  leading tab rejection, unterminated block-comment/string rejection, hex `f32` rejection,
  leading-underscore hex rejection, and non-empty diagnostics for every `TokKind`.
-/

/-! ### 1. Character Predicates & UTF-8 Position Advancement -/

theorem isLowerStart_disjoint_isUpperStart (c : Char) (h : isLowerStart c = true) :
    isUpperStart c = false := by
  unfold isLowerStart at h
  unfold isUpperStart
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases h with ⟨h1, _⟩ | rfl
  · right
    intro hLe
    have hc1 : 'a'.toNat ≤ c.toNat := h1
    have hc2 : c.toNat ≤ 'Z'.toNat := hLe
    have hGap : 'Z'.toNat < 'a'.toNat := by decide
    omega
  · right; decide

theorem isIdentCont_no_dollar : isIdentCont '$' = false := by decide

theorem isIdentCont_no_whitespace :
    isIdentCont ' ' = false ∧ isIdentCont '\n' = false ∧
    isIdentCont '\r' = false ∧ isIdentCont '\t' = false := by
  decide

theorem isIdentCont_of_isLowerStart (c : Char) (h : isLowerStart c = true) :
    isIdentCont c = true := by
  unfold isLowerStart at h
  unfold isIdentCont
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  rcases h with ⟨h1, h2⟩ | rfl
  · left; left; left; exact ⟨h1, h2⟩
  · right; rfl

theorem isIdentCont_of_isUpperStart (c : Char) (h : isUpperStart c = true) :
    isIdentCont c = true := by
  unfold isUpperStart at h
  unfold isIdentCont
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  left; left; right; exact h

theorem isIdentCont_of_isDigit (c : Char) (h : isDigit c = true) :
    isIdentCont c = true := by
  unfold isDigit at h
  unfold isIdentCont
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  left; right; exact h

theorem hexVal?_lt_16 (c : Char) (d : Nat) (h : hexVal? c = some d) : d < 16 := by
  unfold hexVal? at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [Option.some.injEq] at h
    have h0 : '0'.toNat = 48 := rfl
    have h9 : '9'.toNat = 57 := rfl
    have hc1 : '0'.toNat ≤ c.toNat := h1.1
    have hc2 : c.toNat ≤ '9'.toNat := h1.2
    omega
  · split at h
    · rename_i h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp only [Option.some.injEq] at h
      have ha : 'a'.toNat = 97 := rfl
      have hf : 'f'.toNat = 102 := rfl
      have hc1 : 'a'.toNat ≤ c.toNat := h2.1
      have hc2 : c.toNat ≤ 'f'.toNat := h2.2
      omega
    · split at h
      · rename_i h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        simp only [Option.some.injEq] at h
        have hA : 'A'.toNat = 65 := rfl
        have hF : 'F'.toNat = 70 := rfl
        have hc1 : 'A'.toNat ≤ c.toNat := h3.1
        have hc2 : c.toNat ≤ 'F'.toNat := h3.2
        omega
      · cases h

theorem char_utf8Size_pos (c : Char) : 1 ≤ c.utf8Size := by
  unfold Char.utf8Size
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem advancePos_offset_eq (p : Pos) (c : Char) :
    (advancePos p c).offset = p.offset + c.utf8Size := by
  unfold advancePos
  split <;> rfl

theorem advancePos_offset_gt (p : Pos) (c : Char) :
    p.offset < (advancePos p c).offset := by
  rw [advancePos_offset_eq]
  have := char_utf8Size_pos c
  omega

theorem advancePos_line_ge (p : Pos) (c : Char) :
    p.line ≤ (advancePos p c).line := by
  unfold advancePos
  split <;> dsimp only <;> omega

theorem advancePos_pos_ge_one (p : Pos) (c : Char) (hL : 1 ≤ p.line) (hC : 1 ≤ p.col) :
    1 ≤ (advancePos p c).line ∧ 1 ≤ (advancePos p c).col := by
  unfold advancePos
  split <;> dsimp only <;> omega

/-! ### 2. Sub-Scanner Length Decay, Offset Monotonicity, & Error-Message Disjointness -/

/-- No `'$'` appears in any lexed user identifier or lifetime name. -/
def TokIdentNoDollar : TokKind -> Prop
  | .lowerIdent s => '$' ∉ s.toList
  | .upperIdent s => '$' ∉ s.toList
  | .lifetime s => '$' ∉ s.toList
  | _ => True

/-- Every non-EOF token emitted by `Lexer.lex` is non-EOF, non-virtual, has strictly positive
    byte width (`startPos.offset < endPos.offset`), and contains no `'$'` in identifier names. -/
def ValidNonEofTok (t : Token) : Prop :=
  t.kind ≠ .eof ∧
  isVirtualTok t.kind = false ∧
  t.span.startPos.offset < t.span.endPos.offset ∧
  TokIdentNoDollar t.kind

/-- Adjacent token spans are monotonically non-decreasing (`t1.endPos.offset ≤ t2.startPos.offset`). -/
def SpansOrdered : List Token -> Prop
  | [] => True
  | [_] => True
  | t1 :: t2 :: rest =>
    t1.span.endPos.offset ≤ t2.span.startPos.offset ∧ SpansOrdered (t2 :: rest)

/-- Accumulator-form span ordering: `acc` (stored in reverse) has every token ordered when
    reversed, and its head (the most recently emitted token) ends at or before `bound`. -/
def RevSpansOrdered (bound : Nat) : List Token -> Prop
  | [] => True
  | t :: rest =>
    t.span.endPos.offset ≤ bound ∧ RevSpansOrdered t.span.startPos.offset rest

private theorem revSpansOrdered_mono {b1 b2 : Nat} {acc : List Token}
    (hLe : b1 ≤ b2) (h : RevSpansOrdered b1 acc) : RevSpansOrdered b2 acc := by
  cases acc with
  | nil => trivial
  | cons t rest => exact ⟨Nat.le_trans h.1 hLe, h.2⟩

private theorem getLast?_append_single (xs : List Token) (x : Token) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    cases t with
    | nil => rfl
    | cons h2 t2 => simpa [List.getLast?_cons_cons] using ih

private theorem spansOrdered_append_singleton {ts : List Token} {t : Token}
    (hOrd : SpansOrdered ts)
    (hLast : ∀ last, ts.getLast? = some last -> last.span.endPos.offset ≤ t.span.startPos.offset) :
    SpansOrdered (ts ++ [t]) := by
  induction ts with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨hLast x rfl, trivial⟩
    | cons y ys =>
      refine ⟨hOrd.1, ih hOrd.2 ?_⟩
      intro last hL
      exact hLast last (by simpa [List.getLast?_cons_cons] using hL)

private theorem revSpansOrdered_to_spansOrdered (bound : Nat) (acc : List Token)
    (hValid : ∀ t ∈ acc, t.span.startPos.offset ≤ t.span.endPos.offset)
    (hRev : RevSpansOrdered bound acc) :
    SpansOrdered acc.reverse ∧
    (∀ last, acc.reverse.getLast? = some last -> last.span.endPos.offset ≤ bound) := by
  induction acc generalizing bound with
  | nil =>
    exact ⟨trivial, fun _ h => by cases h⟩
  | cons t rest ih =>
    have hHeadValid : t.span.startPos.offset ≤ t.span.endPos.offset :=
      hValid t (List.Mem.head _)
    have hRestValid : ∀ x ∈ rest, x.span.startPos.offset ≤ x.span.endPos.offset :=
      fun x hx => hValid x (List.Mem.tail _ hx)
    have ⟨hRestOrd, hRestLast⟩ := ih t.span.startPos.offset hRestValid hRev.2
    rw [List.reverse_cons]
    refine ⟨spansOrdered_append_singleton hRestOrd hRestLast, ?_⟩
    intro last hL
    rw [getLast?_append_single] at hL
    cases hL
    exact hRev.1

private theorem ne_fuel_msg_of_prefix (pre rest : String)
    (hHead : pre.toList.head? ≠ some 'i') (hNe : pre.toList ≠ []) :
    pre ++ rest ≠ "internal lexer fuel exhausted" := by
  intro h
  have hL := congrArg (fun s => s.toList.head?) h
  rw [String.toList_append] at hL
  cases hp : pre.toList with
  | nil => exact hNe hp
  | cons c cs =>
    simp only [hp, List.cons_append, List.head?_cons] at hL hHead
    have hR : "internal lexer fuel exhausted".toList.head? = some 'i' := by decide
    rw [hR] at hL
    exact hHead hL

private theorem skipLineComment_spec (cs : List Char) (p : Pos) :
    (skipLineComment cs p).1.length ≤ cs.length ∧ p.offset ≤ (skipLineComment cs p).2.offset := by
  induction cs generalizing p with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons c rest ih =>
    by_cases hC : c = '\n'
    · subst hC; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have hStep : skipLineComment (c :: rest) p = skipLineComment rest (advancePos p c) := by
        conv => lhs; unfold skipLineComment
        split
        · contradiction
        · rename_i cs' hEq; injection hEq with hc _; exact absurd hc hC
        · rename_i c' cs' _ hEq; injection hEq with hc hr; subst hc; subst hr; rfl
      rw [hStep]
      have ⟨hLen, hOff⟩ := ih (advancePos p c)
      have hAdv := advancePos_offset_gt p c
      exact ⟨by simp; omega, by omega⟩

theorem skipBlockComment_nil_fails (depth : Nat) (startSpan : Span) (p : Pos) :
    ∃ err, skipBlockComment depth startSpan [] p = .error err :=
  ⟨_, rfl⟩

private theorem skipBlockComment_spec (cs : List Char) :
    ∀ (depth : Nat) (startSpan : Span) (p : Pos) (rest : List Char) (p' : Pos),
    skipBlockComment depth startSpan cs p = .ok (rest, p') ->
    rest.length ≤ cs.length ∧ p.offset ≤ p'.offset := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro depth startSpan p rest p' hOk
    unfold skipBlockComment at hOk
    split at hOk
    · cases hOk
    · rename_i cs'
      have hSub : cs'.length < n := by simp at hN; omega
      have ⟨hL, hO⟩ := ih cs'.length hSub cs' rfl (depth + 1) startSpan _ rest p' hOk
      have h1 := advancePos_offset_gt p '{'
      have h2 := advancePos_offset_gt (advancePos p '{') '-'
      exact ⟨by simp at hN ⊢; omega, by omega⟩
    · rename_i cs'
      have h1 := advancePos_offset_gt p '-'
      have h2 := advancePos_offset_gt (advancePos p '-') '}'
      split at hOk
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl⟩
        exact ⟨by simp at hN ⊢; omega, by omega⟩
      · have hSub : cs'.length < n := by simp at hN; omega
        have ⟨hL, hO⟩ := ih cs'.length hSub cs' rfl (depth - 1) startSpan _ rest p' hOk
        exact ⟨by simp at hN ⊢; omega, by omega⟩
    · rename_i c cs' _ _
      have hSub : cs'.length < n := by simp at hN; omega
      have ⟨hL, hO⟩ := ih cs'.length hSub cs' rfl depth startSpan (advancePos p c) rest p' hOk
      have h1 := advancePos_offset_gt p c
      exact ⟨by simp at hN ⊢; omega, by omega⟩

private theorem skipBlockComment_err_ne_fuel (cs : List Char) :
    ∀ (d : Nat) (sp : Span) (p : Pos) (e : LexError),
    skipBlockComment d sp cs p = .error e ->
    e.message ≠ "internal lexer fuel exhausted" := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro d sp p e hE
    unfold skipBlockComment at hE
    split at hE
    · cases hE; dsimp only; decide
    · rename_i r0; exact ih r0.length (by simp at hN; omega) r0 rfl _ _ _ _ hE
    · rename_i r0
      split at hE
      · cases hE
      · exact ih r0.length (by simp at hN; omega) r0 rfl _ _ _ _ hE
    · rename_i _ r0 _ _; exact ih r0.length (by simp at hN; omega) r0 rfl _ _ _ _ hE

private theorem takeIdent_spec (cs : List Char) (p : Pos) (acc : List Char)
    (hAcc : ∀ c ∈ acc, isIdentCont c = true) :
    (takeIdent cs p acc).2.1.length ≤ cs.length ∧
    p.offset ≤ (takeIdent cs p acc).2.2.offset ∧
    (∀ c ∈ (takeIdent cs p acc).1.toList, isIdentCont c = true) := by
  induction cs generalizing p acc with
  | nil =>
    simp only [takeIdent]
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
    intro c hc
    rw [String.toList_ofList, List.mem_reverse] at hc
    exact hAcc c hc
  | cons c rest ih =>
    unfold takeIdent
    split
    · rename_i hCont
      have hAcc' : ∀ x ∈ c :: acc, isIdentCont x = true := by
        intro x hx
        cases hx with
        | head => exact hCont
        | tail _ hm => exact hAcc x hm
      have ⟨hL, hO, hC⟩ := ih (advancePos p c) (c :: acc) hAcc'
      have hAdv := advancePos_offset_gt p c
      exact ⟨by simp; omega, by omega, hC⟩
    · refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
      intro x hx
      rw [String.toList_ofList, List.mem_reverse] at hx
      exact hAcc x hx

theorem takeIdent_no_dollar (cs : List Char) (p : Pos) (acc : List Char)
    (hAcc : ∀ c ∈ acc, isIdentCont c = true) :
    '$' ∉ (takeIdent cs p acc).1.toList := by
  have ⟨_, _, hChars⟩ := takeIdent_spec cs p acc hAcc
  intro hMem
  have hT := hChars '$' hMem
  rw [isIdentCont_no_dollar] at hT
  cases hT

private theorem takeDecDigitsChars_spec (cs : List Char) :
    ∀ (p0 : Pos) (sat : Option Nat) (p : Pos) (val : Nat) (chars : List Char)
      (vOut : Nat) (cOut rest : List Char) (p' : Pos),
    takeDecDigitsChars p0 sat cs p val chars = .ok (vOut, cOut, rest, p') ->
    rest.length ≤ cs.length ∧ p.offset ≤ p'.offset := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 sat p val chars vOut cOut rest p' hOk
    unfold takeDecDigitsChars at hOk
    cases cs with
    | nil =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨_, _, rfl, rfl⟩
      exact ⟨by omega, Nat.le_refl _⟩
    | cons c cs' =>
      dsimp only at hOk
      split at hOk
      · have hSub : cs'.length < n := by simp at hN; omega
        have ⟨hL, hO⟩ := ih cs'.length hSub cs' rfl p0 sat (advancePos p c) _ _ vOut cOut rest p' hOk
        have hAdv := advancePos_offset_gt p c
        exact ⟨by simp at hN ⊢; omega, by omega⟩
      · split at hOk
        · cases cs' with
          | nil => cases hOk
          | cons d cs'' =>
            dsimp only at hOk
            split at hOk
            · have hSub : cs''.length < n := by simp at hN; omega
              have ⟨hL, hO⟩ := ih cs''.length hSub cs'' rfl p0 sat _ _ _ vOut cOut rest p' hOk
              have h1 := advancePos_offset_gt p '_'
              have h2 := advancePos_offset_gt (advancePos p '_') d
              exact ⟨by simp at hN ⊢; omega, by omega⟩
            · cases hOk
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨_, _, rfl, rfl⟩
          exact ⟨by omega, Nat.le_refl _⟩

private theorem takeDecDigitsChars_err_ne_fuel (cs : List Char) :
    ∀ (p0 : Pos) (sat : Option Nat) (p : Pos) (val : Nat) (chars : List Char) (e : LexError),
    takeDecDigitsChars p0 sat cs p val chars = .error e ->
    e.message ≠ "internal lexer fuel exhausted" := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 sat p val chars e hE
    unfold takeDecDigitsChars at hE
    cases cs with
    | nil => cases hE
    | cons c cs' =>
      dsimp only at hE
      split at hE
      · exact ih cs'.length (by simp at hN; omega) cs' rfl _ _ _ _ _ _ hE
      · split at hE
        · cases cs' with
          | nil => cases hE; dsimp only; decide
          | cons d cs'' =>
            dsimp only at hE
            split at hE
            · exact ih cs''.length (by simp at hN; omega) cs'' rfl _ _ _ _ _ _ hE
            · cases hE; dsimp only; decide
        · cases hE

private theorem takeHexDigits_spec (cs : List Char) :
    ∀ (p0 : Pos) (p : Pos) (val count vOut cOut : Nat) (rest : List Char) (p' : Pos),
    takeHexDigits p0 cs p val count = .ok (vOut, cOut, rest, p') ->
    rest.length ≤ cs.length ∧ p.offset ≤ p'.offset := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 p val count vOut cOut rest p' hOk
    unfold takeHexDigits at hOk
    cases cs with
    | nil =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨_, _, rfl, rfl⟩
      exact ⟨by omega, Nat.le_refl _⟩
    | cons c cs' =>
      dsimp only at hOk
      cases hHex : hexVal? c with
      | some d =>
        simp only [hHex] at hOk
        have hSub : cs'.length < n := by simp at hN; omega
        have ⟨hL, hO⟩ := ih cs'.length hSub cs' rfl p0 (advancePos p c) _ _ vOut cOut rest p' hOk
        have hAdv := advancePos_offset_gt p c
        exact ⟨by simp at hN ⊢; omega, by omega⟩
      | none =>
        simp only [hHex] at hOk
        split at hOk
        · split at hOk
          · cases hOk
          · cases cs' with
            | nil => cases hOk
            | cons d cs'' =>
              dsimp only at hOk
              cases hHex2 : hexVal? d with
              | none => simp only [hHex2] at hOk; cases hOk
              | some dv =>
                simp only [hHex2] at hOk
                have hSub : cs''.length < n := by simp at hN; omega
                have ⟨hL, hO⟩ := ih cs''.length hSub cs'' rfl p0 _ _ _ vOut cOut rest p' hOk
                have h1 := advancePos_offset_gt p '_'
                have h2 := advancePos_offset_gt (advancePos p '_') d
                exact ⟨by simp at hN ⊢; omega, by omega⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨_, _, rfl, rfl⟩
          exact ⟨by omega, Nat.le_refl _⟩

private theorem takeHexDigits_err_ne_fuel (cs : List Char) :
    ∀ (p0 p : Pos) (val count : Nat) (e : LexError),
    takeHexDigits p0 cs p val count = .error e ->
    e.message ≠ "internal lexer fuel exhausted" := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 p val count e hE
    unfold takeHexDigits at hE
    cases cs with
    | nil => cases hE
    | cons c cs' =>
      dsimp only at hE
      cases hV : hexVal? c with
      | some d =>
        simp only [hV] at hE
        exact ih cs'.length (by simp at hN; omega) cs' rfl _ _ _ _ _ hE
      | none =>
        simp only [hV] at hE
        split at hE
        · split at hE
          · cases hE; dsimp only; decide
          · cases cs' with
            | nil => cases hE; dsimp only; decide
            | cons d cs'' =>
              dsimp only at hE
              cases hV2 : hexVal? d with
              | none => simp only [hV2] at hE; cases hE; dsimp only; decide
              | some dv =>
                simp only [hV2] at hE
                exact ih cs''.length (by simp at hN; omega) cs'' rfl _ _ _ _ _ hE
        · cases hE

private theorem takeFracDigits_spec (cs : List Char) :
    ∀ (p0 : Pos) (p : Pos) (acc : List Nat) (chars : List Char)
      (dOut : List Nat) (cOut rest : List Char) (p' : Pos),
    takeFracDigits p0 cs p acc chars = .ok (dOut, cOut, rest, p') ->
    rest.length ≤ cs.length ∧ p.offset ≤ p'.offset := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 p acc chars dOut cOut rest p' hOk
    unfold takeFracDigits at hOk
    cases cs with
    | nil =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨_, _, rfl, rfl⟩
      exact ⟨by omega, Nat.le_refl _⟩
    | cons c cs' =>
      dsimp only at hOk
      split at hOk
      · have hSub : cs'.length < n := by simp at hN; omega
        have ⟨hL, hO⟩ := ih cs'.length hSub cs' rfl p0 (advancePos p c) _ _ dOut cOut rest p' hOk
        have hAdv := advancePos_offset_gt p c
        exact ⟨by simp at hN ⊢; omega, by omega⟩
      · split at hOk
        · cases cs' with
          | nil => cases hOk
          | cons d cs'' =>
            dsimp only at hOk
            split at hOk
            · have hSub : cs''.length < n := by simp at hN; omega
              have ⟨hL, hO⟩ := ih cs''.length hSub cs'' rfl p0 _ _ _ dOut cOut rest p' hOk
              have h1 := advancePos_offset_gt p '_'
              have h2 := advancePos_offset_gt (advancePos p '_') d
              exact ⟨by simp at hN ⊢; omega, by omega⟩
            · cases hOk
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨_, _, rfl, rfl⟩
          exact ⟨by omega, Nat.le_refl _⟩

private theorem takeFracDigits_err_ne_fuel (cs : List Char) :
    ∀ (p0 p : Pos) (acc : List Nat) (chars : List Char) (e : LexError),
    takeFracDigits p0 cs p acc chars = .error e ->
    e.message ≠ "internal lexer fuel exhausted" := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 p acc chars e hE
    unfold takeFracDigits at hE
    cases cs with
    | nil => cases hE
    | cons c cs' =>
      dsimp only at hE
      split at hE
      · exact ih cs'.length (by simp at hN; omega) cs' rfl _ _ _ _ _ hE
      · split at hE
        · cases cs' with
          | nil => cases hE; dsimp only; decide
          | cons d cs'' =>
            dsimp only at hE
            split at hE
            · exact ih cs''.length (by simp at hN; omega) cs'' rfl _ _ _ _ _ hE
            · cases hE; dsimp only; decide
        · cases hE

private theorem parseFloatSuffix_spec (p0 pEnd : Pos) (raw : String) (f : Float)
    (rest : List Char) (k : TokKind) (rest' : List Char) (p' : Pos)
    (hOk : parseFloatSuffix p0 pEnd raw f rest = .ok (k, rest', p')) :
    rest'.length ≤ rest.length ∧ pEnd.offset ≤ p'.offset ∧
    k ≠ .eof ∧ isVirtualTok k = false ∧ TokIdentNoDollar k := by
  unfold parseFloatSuffix at hOk
  cases rest with
  | nil =>
    dsimp only at hOk
    split at hOk
    · cases hOk
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _, (fun h => by cases h), rfl, trivial⟩
  | cons c r =>
    dsimp only at hOk
    split at hOk
    · rename_i hCont
      have hAcc : ∀ x ∈ [c], isIdentCont x = true := by
        intro x hx; cases hx with | head => exact hCont | tail _ hm => cases hm
      have ⟨hL, hO, _⟩ := takeIdent_spec r (advancePos pEnd c) [c] hAcc
      have hAdv := advancePos_offset_gt pEnd c
      rcases hTI : takeIdent r (advancePos pEnd c) [c] with ⟨suf, rFinal, pFinal⟩
      simp only [hTI] at hL hO hOk
      split at hOk
      · split at hOk
        · cases hOk
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩
      · cases hOk
    · split at hOk
      · cases hOk
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, Nat.le_refl _, (fun h => by cases h), rfl, trivial⟩

private theorem parseFloatSuffix_err_ne_fuel (p0 pEnd : Pos) (raw : String) (f : Float)
    (rest : List Char) (e : LexError)
    (hE : parseFloatSuffix p0 pEnd raw f rest = .error e) :
    e.message ≠ "internal lexer fuel exhausted" := by
  unfold parseFloatSuffix at hE
  cases rest with
  | nil =>
    dsimp only at hE
    split at hE
    · cases hE
      simpa only [toString, String.append_assoc] using
        ne_fuel_msg_of_prefix "float literal `" _ (by decide) (by decide)
    · cases hE
  | cons c r =>
    dsimp only at hE
    split at hE
    · split at hE
      · split at hE
        · cases hE
          simpa only [toString, String.append_assoc] using
            ne_fuel_msg_of_prefix "float32 literal `" _ (by decide) (by decide)
        · cases hE
      · cases hE
        simpa only [toString, String.append_assoc] using
          ne_fuel_msg_of_prefix "unknown numeric literal suffix `" _ (by decide) (by decide)
    · split at hE
      · cases hE
        simpa only [toString, String.append_assoc] using
          ne_fuel_msg_of_prefix "float literal `" _ (by decide) (by decide)
      · cases hE

private theorem parseIntSuffix_spec (p0 pEnd : Pos) (val : Nat) (allowFloat32 : Bool)
    (rest : List Char) (k : TokKind) (rest' : List Char) (p' : Pos)
    (hOk : parseIntSuffix p0 pEnd val allowFloat32 rest = .ok (k, rest', p')) :
    rest'.length ≤ rest.length ∧ pEnd.offset ≤ p'.offset ∧
    k ≠ .eof ∧ isVirtualTok k = false ∧ TokIdentNoDollar k := by
  unfold parseIntSuffix at hOk
  cases rest with
  | nil =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, Nat.le_refl _, (fun h => by cases h), rfl, trivial⟩
  | cons c r =>
    dsimp only at hOk
    split at hOk
    · rename_i hCont
      split at hOk
      · cases hOk
      · have hAcc : ∀ x ∈ [c], isIdentCont x = true := by
          intro x hx; cases hx with | head => exact hCont | tail _ hm => cases hm
        have ⟨hL, hO, _⟩ := takeIdent_spec r (advancePos pEnd c) [c] hAcc
        have hAdv := advancePos_offset_gt pEnd c
        rcases hTI : takeIdent r (advancePos pEnd c) [c] with ⟨suf, rFinal, pFinal⟩
        simp only [hTI] at hL hO hOk
        split at hOk
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩
        · split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
              rcases hOk with ⟨rfl, rfl, rfl⟩
              exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩
        · cases hOk
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _, (fun h => by cases h), rfl, trivial⟩

private theorem parseIntSuffix_err_ne_fuel (p0 pEnd : Pos) (val : Nat) (allowFloat32 : Bool)
    (rest : List Char) (e : LexError)
    (hE : parseIntSuffix p0 pEnd val allowFloat32 rest = .error e) :
    e.message ≠ "internal lexer fuel exhausted" := by
  unfold parseIntSuffix at hE
  cases rest with
  | nil => cases hE
  | cons c r =>
    dsimp only at hE
    split at hE
    · split at hE
      · cases hE; dsimp only; decide
      · split at hE
        · cases hE
        · cases hE
        · cases hE
        · cases hE
        · split at hE
          · cases hE; dsimp only; decide
          · split at hE
            · cases hE
              simpa only [toString, String.append_assoc] using
                ne_fuel_msg_of_prefix "float32 literal `" _ (by decide) (by decide)
            · cases hE
        · cases hE
          simpa only [toString, String.append_assoc] using
            ne_fuel_msg_of_prefix "unknown numeric literal suffix `" _ (by decide) (by decide)
    · cases hE

private theorem parseNumber_spec (firstChar : Char) (rest0 : List Char) (p0 p1 : Pos)
    (k : TokKind) (rest' : List Char) (p' : Pos)
    (hOk : parseNumber firstChar rest0 p0 p1 = .ok (k, rest', p')) :
    rest'.length ≤ rest0.length ∧ p1.offset ≤ p'.offset ∧
    k ≠ .eof ∧ isVirtualTok k = false ∧ TokIdentNoDollar k := by
  unfold parseNumber at hOk
  simp only [bind, Except.bind] at hOk
  cases hDec : takeDecDigitsChars p0 none rest0 p1 (firstChar.toNat - '0'.toNat) [firstChar] with
  | error e => rw [hDec] at hOk; cases hOk
  | ok decRes =>
    rw [hDec] at hOk
    rcases decRes with ⟨intVal, intChars, rest1, p2⟩
    have ⟨hL1, hO1⟩ := takeDecDigitsChars_spec rest0 p0 none p1 _ _ _ _ _ _ hDec
    dsimp only at hOk
    split at hOk
    · rename_i d r
      split at hOk
      · cases hFr : takeFracDigits p0 r (advancePos (advancePos p2 '.') d) _ _ with
        | error e => rw [hFr] at hOk; cases hOk
        | ok fRes =>
          rw [hFr] at hOk
          rcases fRes with ⟨fdigs, fchars, r', p3⟩
          have ⟨hLF, hOF⟩ := takeFracDigits_spec r p0 _ _ _ _ _ _ _ hFr
          have hA1 := advancePos_offset_gt p2 '.'
          have hA2 := advancePos_offset_gt (advancePos p2 '.') d
          simp only [↓reduceIte] at hOk
          cases r' with
          | nil =>
            have ⟨hL3, hO3, hNE, hNV, hND⟩ := parseFloatSuffix_spec _ _ _ _ _ _ _ _ hOk
            exact ⟨by simp at hL1 ⊢; omega, by omega, hNE, hNV, hND⟩
          | cons eChar r2 =>
            dsimp only at hOk
            split at hOk
            · have hAe := advancePos_offset_gt p3 eChar
              -- Handle optional sign on r2
              cases r2 with
              | nil => cases hOk
              | cons c1 r3 =>
                split at hOk
                · rename_i dExp r4 hEqAfter
                  split at hOk
                  · cases hED : takeDecDigitsChars p0 _ r4 _ _ _ with
                    | error e => rw [hED] at hOk; cases hOk
                    | ok eRes =>
                      rw [hED] at hOk
                      rcases eRes with ⟨expVal, expChars, rFinal, pFinal⟩
                      have ⟨hLE, hOE⟩ := takeDecDigitsChars_spec r4 p0 _ _ _ _ _ _ _ _ hED
                      have ⟨hLS, hOS, hNE, hNV, hND⟩ := parseFloatSuffix_spec _ _ _ _ _ _ _ _ hOk
                      -- Bound r4.length and pSign.offset from the 3-way sign match
                      have hSignBound :
                          r4.length < (c1 :: r3).length ∧
                          p3.offset < (match c1 :: r3 with
                            | '+' :: r' => (1, '+' :: eChar :: fchars, r', advancePos (advancePos p3 eChar) '+')
                            | '-' :: r' => (-1, '-' :: eChar :: fchars, r', advancePos (advancePos p3 eChar) '-')
                            | _ => (1, eChar :: fchars, c1 :: r3, advancePos p3 eChar)).2.2.2.offset := by
                        by_cases hP : c1 = '+'
                        · subst hP
                          have h1 := advancePos_offset_gt (advancePos p3 eChar) '+'
                          have hEqR : dExp :: r4 = r3 := by simpa using hEqAfter.symm
                          have hL : (dExp :: r4).length = r3.length := congrArg List.length hEqR
                          simp at hL ⊢; omega
                        · by_cases hM : c1 = '-'
                          · subst hM
                            have h1 := advancePos_offset_gt (advancePos p3 eChar) '-'
                            have hEqR : dExp :: r4 = r3 := by simpa using hEqAfter.symm
                            have hL : (dExp :: r4).length = r3.length := congrArg List.length hEqR
                            simp at hL ⊢; omega
                          · split at hEqAfter
                            · rename_i r' hEq; injection hEq with hc _; exact absurd hc hP
                            · rename_i r' hEq; injection hEq with hc _; exact absurd hc hM
                            · rename_i _ _
                              have hEqR : dExp :: r4 = c1 :: r3 := by simpa using hEqAfter.symm
                              have hL : (dExp :: r4).length = (c1 :: r3).length := congrArg List.length hEqR
                              simp at hL ⊢
                              exact ⟨by omega, hAe⟩
                      have hAd := advancePos_offset_gt
                        (match c1 :: r3 with
                          | '+' :: r' => (1, '+' :: eChar :: fchars, r', advancePos (advancePos p3 eChar) '+')
                          | '-' :: r' => (-1, '-' :: eChar :: fchars, r', advancePos (advancePos p3 eChar) '-')
                          | _ => (1, eChar :: fchars, c1 :: r3, advancePos p3 eChar)).2.2.2 dExp
                      exact ⟨by simp at hL1 hLF hSignBound hLS ⊢; omega,
                             Nat.le_trans hO1 (Nat.le_trans (Nat.le_of_lt hA1)
                               (Nat.le_trans (Nat.le_of_lt hA2)
                                 (Nat.le_trans hOF
                                   (Nat.le_trans (Nat.le_of_lt hSignBound.2)
                                     (Nat.le_trans (Nat.le_of_lt hAd) (Nat.le_trans hOE hOS)))))),
                             hNE, hNV, hND⟩
                  · cases hOk
                · cases hOk
            · have ⟨hL3, hO3, hNE, hNV, hND⟩ := parseFloatSuffix_spec _ _ _ _ _ _ _ _ hOk
              exact ⟨by simp at hL1 hLF hL3 ⊢; omega, by omega, hNE, hNV, hND⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        have ⟨hL3, hO3, hNE, hNV, hND⟩ := parseIntSuffix_spec _ _ _ _ _ _ _ _ hOk
        exact ⟨by omega, by omega, hNE, hNV, hND⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      have ⟨hL3, hO3, hNE, hNV, hND⟩ := parseIntSuffix_spec _ _ _ _ _ _ _ _ hOk
      exact ⟨by omega, by omega, hNE, hNV, hND⟩

private theorem parseNumber_err_ne_fuel (firstChar : Char) (rest0 : List Char) (p0 p1 : Pos)
    (e : LexError) (hE : parseNumber firstChar rest0 p0 p1 = .error e) :
    e.message ≠ "internal lexer fuel exhausted" := by
  unfold parseNumber at hE
  simp only [bind, Except.bind] at hE
  cases hDec : takeDecDigitsChars p0 none rest0 p1 (firstChar.toNat - '0'.toNat) [firstChar] with
  | error e0 =>
    rw [hDec] at hE; cases hE
    exact takeDecDigitsChars_err_ne_fuel _ _ _ _ _ _ _ hDec
  | ok decRes =>
    rw [hDec] at hE
    rcases decRes with ⟨intVal, intChars, rest1, p2⟩
    dsimp only at hE
    split at hE
    · rename_i d r
      split at hE
      · cases hFr : takeFracDigits p0 r (advancePos (advancePos p2 '.') d) _ _ with
        | error e0 =>
          rw [hFr] at hE; cases hE
          exact takeFracDigits_err_ne_fuel _ _ _ _ _ _ hFr
        | ok fRes =>
          rw [hFr] at hE
          rcases fRes with ⟨fdigs, fchars, r', p3⟩
          simp only [↓reduceIte] at hE
          cases r' with
          | nil => exact parseFloatSuffix_err_ne_fuel _ _ _ _ _ _ hE
          | cons eChar r2 =>
            dsimp only at hE
            split at hE
            · split at hE
              · rename_i dExp r4 _
                split at hE
                · cases hED : takeDecDigitsChars p0 _ r4 _ _ _ with
                  | error e0 =>
                    rw [hED] at hE; cases hE
                    exact takeDecDigitsChars_err_ne_fuel _ _ _ _ _ _ _ hED
                  | ok eRes =>
                    rw [hED] at hE
                    exact parseFloatSuffix_err_ne_fuel _ _ _ _ _ _ hE
                · cases hE; dsimp only; decide
              · cases hE; dsimp only; decide
            · exact parseFloatSuffix_err_ne_fuel _ _ _ _ _ _ hE
      · simp only [Bool.false_eq_true, ↓reduceIte] at hE
        exact parseIntSuffix_err_ne_fuel _ _ _ _ _ _ hE
    · simp only [Bool.false_eq_true, ↓reduceIte] at hE
      exact parseIntSuffix_err_ne_fuel _ _ _ _ _ _ hE

private theorem parseCharOrLifetime_spec (cs : List Char) (p0 p1 : Pos)
    (k : TokKind) (rest' : List Char) (p' : Pos)
    (hOk : parseCharOrLifetime cs p0 p1 = .ok (k, rest', p')) :
    rest'.length ≤ cs.length ∧ p1.offset ≤ p'.offset ∧
    k ≠ .eof ∧ isVirtualTok k = false ∧ TokIdentNoDollar k := by
  unfold parseCharOrLifetime at hOk
  split at hOk
  · rename_i esc rest
    have h1 := advancePos_offset_gt p1 '\\'
    have h2 := advancePos_offset_gt (advancePos p1 '\\') esc
    have h3 := advancePos_offset_gt (advancePos (advancePos p1 '\\') esc) '\''
    split at hOk <;> first
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
         rcases hOk with ⟨rfl, rfl, rfl⟩
         exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩)
      | cases hOk
  · rename_i c rest _
    split at hOk
    · cases hOk
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl⟩
      have h1 := advancePos_offset_gt p1 c
      have h2 := advancePos_offset_gt (advancePos p1 c) '\''
      exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, trivial⟩
  · rename_i c rest _ _
    split at hOk
    · rename_i hLow
      have hCont : isIdentCont c = true := by
        unfold isIdentCont
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hLow ⊢
        left; left; left; exact hLow
      have hAcc : ∀ x ∈ [c], isIdentCont x = true := by
        intro x hx; cases hx with | head => exact hCont | tail _ hm => cases hm
      have ⟨hL, hO, _⟩ := takeIdent_spec rest (advancePos p1 c) [c] hAcc
      have hNoDol := takeIdent_no_dollar rest (advancePos p1 c) [c] hAcc
      have h1 := advancePos_offset_gt p1 c
      rcases hTI : takeIdent rest (advancePos p1 c) [c] with ⟨ident, restTI, pTI⟩
      simp only [hTI] at hL hO hNoDol hOk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp; omega, by omega, (fun h => by cases h), rfl, hNoDol⟩
    · cases hOk
  · cases hOk

private theorem parseCharOrLifetime_err_ne_fuel (cs : List Char) (p0 p1 : Pos) (e : LexError)
    (hE : parseCharOrLifetime cs p0 p1 = .error e) :
    e.message ≠ "internal lexer fuel exhausted" := by
  unfold parseCharOrLifetime at hE
  split at hE
  · split at hE
    · cases hE
    · cases hE
    · cases hE
    · cases hE
    · cases hE
    · cases hE
    · cases hE
    · cases hE
      simpa only [toString, String.append_assoc] using
        ne_fuel_msg_of_prefix "unknown character escape `\\" _ (by decide) (by decide)
  · split at hE
    · cases hE; dsimp only; decide
    · cases hE
  · split at hE
    · cases hE
    · cases hE; dsimp only; decide
  · cases hE; dsimp only; decide

private theorem parseStringLit_spec (cs : List Char) :
    ∀ (p0 p : Pos) (acc : List Char) (s : String) (rest' : List Char) (p' : Pos),
    parseStringLit p0 cs p acc = .ok (s, rest', p') ->
    rest'.length ≤ cs.length ∧ p.offset < p'.offset := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 p acc s rest' p' hOk
    unfold parseStringLit at hOk
    split at hOk
    · cases hOk
    · rename_i rest
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp at hN ⊢; omega, advancePos_offset_gt p '"'⟩
    · cases hOk
    · rename_i esc rest
      have hSub : rest.length < n := by simp at hN; omega
      have h1 := advancePos_offset_gt p '\\'
      have h2 := advancePos_offset_gt (advancePos p '\\') esc
      split at hOk <;> first
        | cases hOk
        | (have ⟨hL, hO⟩ := ih rest.length hSub rest rfl p0 _ _ s rest' p' hOk
           exact ⟨by simp at hN ⊢; omega, by omega⟩)
    · cases hOk
    · rename_i c rest _ _ _ _
      have hSub : rest.length < n := by simp at hN; omega
      have h1 := advancePos_offset_gt p c
      have ⟨hL, hO⟩ := ih rest.length hSub rest rfl p0 (advancePos p c) (c :: acc) s rest' p' hOk
      exact ⟨by simp at hN ⊢; omega, by omega⟩

private theorem parseStringLit_err_ne_fuel (cs : List Char) :
    ∀ (p0 p : Pos) (acc : List Char) (e : LexError),
    parseStringLit p0 cs p acc = .error e ->
    e.message ≠ "internal lexer fuel exhausted" := by
  induction hN : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro p0 p acc e hE
    unfold parseStringLit at hE
    split at hE
    · cases hE; dsimp only; decide
    · cases hE
    · cases hE; dsimp only; decide
    · rename_i esc r0
      split at hE <;> first
        | exact ih r0.length (by simp at hN; omega) r0 rfl _ _ _ _ hE
        | (cases hE
           simpa only [toString, String.append_assoc] using
             ne_fuel_msg_of_prefix "unknown string escape `\\" _ (by decide) (by decide))
    · cases hE; dsimp only; decide
    · rename_i _ r0 _ _ _ _
      exact ih r0.length (by simp at hN; omega) r0 rfl _ _ _ _ hE

/-! ### 3. Keyword Classification & `TokKind.describe` -/

theorem keywordOrLower_wildcard : keywordOrLower "_" = .wildcard := rfl

theorem keywordOrLower_valid (s : String) (hNoDol : '$' ∉ s.toList) :
    keywordOrLower s ≠ .eof ∧
    isVirtualTok (keywordOrLower s) = false ∧
    TokIdentNoDollar (keywordOrLower s) := by
  unfold keywordOrLower
  split <;> exact ⟨(fun h => by cases h), rfl, by first | exact hNoDol | trivial⟩

theorem keywordOrUpper_valid (s : String) (hNoDol : '$' ∉ s.toList) :
    keywordOrUpper s ≠ .eof ∧
    isVirtualTok (keywordOrUpper s) = false ∧
    TokIdentNoDollar (keywordOrUpper s) := by
  unfold keywordOrUpper
  split <;> exact ⟨(fun h => by cases h), rfl, by first | exact hNoDol | trivial⟩

private theorem utf8ByteSize_append_pos_left (a b : String) (ha : 0 < a.utf8ByteSize) :
    (a ++ b).isEmpty = false := by
  simp only [String.isEmpty, beq_eq_false_iff_ne]
  have h : (a ++ b).utf8ByteSize = a.utf8ByteSize + b.utf8ByteSize := String.utf8ByteSize_append
  omega

theorem tokKind_describe_nonempty (k : TokKind) : (k.describe).isEmpty = false := by
  cases k with
  | hole lbl =>
    cases lbl
    · rfl
    · unfold TokKind.describe
      simp only [toString, String.append_assoc]
      refine utf8ByteSize_append_pos_left _ _ ?_
      decide
  | _ =>
    unfold TokKind.describe
    first
    | rfl
    | (simp only [toString, String.append_assoc]
       refine utf8ByteSize_append_pos_left _ _ ?_
       decide)

/-! ### 4. Master `lexLoop` Invariant: Fuel Sufficiency, Output Structure, & Span Ordering -/

private theorem lexLoop_master (fuel : Nat) :
    ∀ (cs : List Char) (p : Pos) (acc : List Token),
    (cs.length + 1 ≤ fuel ->
      ∀ err, lexLoop fuel cs p acc = .error err ->
        err.message ≠ "internal lexer fuel exhausted") ∧
    ((∀ t ∈ acc, ValidNonEofTok t) ->
      RevSpansOrdered p.offset acc ->
      ∀ toks, lexLoop fuel cs p acc = .ok toks ->
        (∃ pre eofPos,
          toks = pre ++ [Token.mk .eof (Span.point eofPos)] ∧
          (∀ t ∈ pre, ValidNonEofTok t) ∧
          p.offset ≤ eofPos.offset) ∧
        SpansOrdered toks) := by
  induction fuel with
  | zero =>
    intro cs p acc
    refine ⟨(fun h => by omega), (fun _ _ toks hOk => by cases hOk)⟩
  | succ fuel' ih =>
    intro cs p acc
    have stepSkip : ∀ (rest : List Char) (p' : Pos),
        rest.length < cs.length -> p.offset ≤ p'.offset ->
        (cs.length + 1 ≤ fuel' + 1 ->
          ∀ err, lexLoop fuel' rest p' acc = .error err ->
            err.message ≠ "internal lexer fuel exhausted") ∧
        ((∀ t ∈ acc, ValidNonEofTok t) ->
          RevSpansOrdered p.offset acc ->
          ∀ toks, lexLoop fuel' rest p' acc = .ok toks ->
            (∃ pre eofPos,
              toks = pre ++ [Token.mk .eof (Span.point eofPos)] ∧
              (∀ t ∈ pre, ValidNonEofTok t) ∧
              p.offset ≤ eofPos.offset) ∧
            SpansOrdered toks) := by
      intro rest p' hLen hOff
      have ⟨hNF, hOk⟩ := ih rest p' acc
      refine ⟨fun hFuel err hErr => hNF (by omega) err hErr, ?_⟩
      intro hAccV hAccO toks hRes
      have ⟨⟨pre, eofPos, hEq, hPreV, hEofOff⟩, hOrd⟩ :=
        hOk hAccV (revSpansOrdered_mono hOff hAccO) toks hRes
      exact ⟨⟨pre, eofPos, hEq, hPreV, by omega⟩, hOrd⟩
    have stepEmit : ∀ (rest : List Char) (pEnd : Pos) (k : TokKind),
        rest.length < cs.length -> p.offset < pEnd.offset ->
        k ≠ .eof -> isVirtualTok k = false -> TokIdentNoDollar k ->
        (cs.length + 1 ≤ fuel' + 1 ->
          ∀ err, lexLoop fuel' rest pEnd (Token.mk k { startPos := p, endPos := pEnd } :: acc) = .error err ->
            err.message ≠ "internal lexer fuel exhausted") ∧
        ((∀ t ∈ acc, ValidNonEofTok t) ->
          RevSpansOrdered p.offset acc ->
          ∀ toks, lexLoop fuel' rest pEnd (Token.mk k { startPos := p, endPos := pEnd } :: acc) = .ok toks ->
            (∃ pre eofPos,
              toks = pre ++ [Token.mk .eof (Span.point eofPos)] ∧
              (∀ t ∈ pre, ValidNonEofTok t) ∧
              p.offset ≤ eofPos.offset) ∧
            SpansOrdered toks) := by
      intro rest pEnd k hLen hOff hNE hNV hND
      let tok := Token.mk k { startPos := p, endPos := pEnd }
      have ⟨hNF, hOk⟩ := ih rest pEnd (tok :: acc)
      refine ⟨fun hFuel err hErr => hNF (by omega) err hErr, ?_⟩
      intro hAccV hAccO toks hRes
      have hAccV' : ∀ t ∈ tok :: acc, ValidNonEofTok t := by
        intro t ht
        cases ht with
        | head => exact ⟨hNE, hNV, hOff, hND⟩
        | tail _ hm => exact hAccV t hm
      have hAccO' : RevSpansOrdered pEnd.offset (tok :: acc) := ⟨Nat.le_refl _, hAccO⟩
      have ⟨⟨pre, eofPos, hEq, hPreV, hEofOff⟩, hOrd⟩ := hOk hAccV' hAccO' toks hRes
      exact ⟨⟨pre, eofPos, hEq, hPreV, by omega⟩, hOrd⟩
    have stepErr : ∀ (e : LexError),
        e.message ≠ "internal lexer fuel exhausted" ->
        (cs.length + 1 ≤ fuel' + 1 ->
          ∀ err, (Except.error e : Except LexError (List Token)) = .error err ->
            err.message ≠ "internal lexer fuel exhausted") ∧
        ((∀ t ∈ acc, ValidNonEofTok t) ->
          RevSpansOrdered p.offset acc ->
          ∀ toks, (Except.error e : Except LexError (List Token)) = .ok toks ->
            (∃ pre eofPos,
              toks = pre ++ [Token.mk .eof (Span.point eofPos)] ∧
              (∀ t ∈ pre, ValidNonEofTok t) ∧
              p.offset ≤ eofPos.offset) ∧
            SpansOrdered toks) := by
      intro e hNe
      refine ⟨(fun _ err h => by cases h; exact hNe), (fun _ _ _ h => by cases h)⟩
    unfold lexLoop
    dsimp only
    split
    -- [] (EOF)
    · refine ⟨(fun _ _ h => by cases h), ?_⟩
      intro hAccV hAccO toks hOk
      simp only [Except.ok.injEq] at hOk
      subst hOk
      have hAccLe : ∀ t ∈ acc, t.span.startPos.offset ≤ t.span.endPos.offset :=
        fun t ht => Nat.le_of_lt (hAccV t ht).2.2.1
      have ⟨hRevOrd, hRevLast⟩ := revSpansOrdered_to_spansOrdered p.offset acc hAccLe hAccO
      rw [List.reverse_cons]
      refine ⟨⟨acc.reverse, p, rfl, ?_, Nat.le_refl _⟩, ?_⟩
      · intro t ht; exact hAccV t (List.mem_reverse.mp ht)
      · exact spansOrdered_append_singleton hRevOrd hRevLast
    -- ' '
    · exact stepSkip _ _ (by simp) (Nat.le_of_lt (advancePos_offset_gt p ' '))
    -- '\n'
    · exact stepSkip _ _ (by simp) (Nat.le_of_lt (advancePos_offset_gt p '\n'))
    -- '\r'
    · exact stepSkip _ _ (by simp) (Nat.le_of_lt (advancePos_offset_gt p '\r'))
    -- '\t'
    · exact stepErr _ (by dsimp only; decide)
    -- "--" line comment
    · rename_i rest
      have ⟨hL, hO⟩ := skipLineComment_spec rest (advancePos (advancePos p '-') '-')
      have h1 := advancePos_offset_gt p '-'
      have h2 := advancePos_offset_gt (advancePos p '-') '-'
      rcases hSL : skipLineComment rest (advancePos (advancePos p '-') '-') with ⟨rest', p'⟩
      simp only [hSL] at hL hO ⊢
      exact stepSkip rest' p' (by simp; omega) (by omega)
    -- "{-" block comment
    · rename_i rest
      have h1 := advancePos_offset_gt p '{'
      have h2 := advancePos_offset_gt (advancePos p '{') '-'
      cases hBC : skipBlockComment 1 { startPos := p, endPos := advancePos (advancePos p '{') '-' } rest (advancePos (advancePos p '{') '-') with
      | error e => exact stepErr e (skipBlockComment_err_ne_fuel _ _ _ _ _ hBC)
      | ok res =>
        rcases res with ⟨rest', p''⟩
        have ⟨hL, hO⟩ := skipBlockComment_spec rest 1 _ _ rest' p'' hBC
        exact stepSkip rest' p'' (by simp; omega) (by omega)
    -- "_?" hole
    · rename_i rest
      have ⟨hL, hO, _⟩ := takeIdent_spec rest (advancePos (advancePos p '_') '?') [] (fun _ h => by cases h)
      have h1 := advancePos_offset_gt p '_'
      have h2 := advancePos_offset_gt (advancePos p '_') '?'
      rcases hTI : takeIdent rest (advancePos (advancePos p '_') '?') [] with ⟨lbl, rest', p2⟩
      simp only [hTI] at hL hO ⊢
      cases hEmp : lbl.isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact stepEmit rest' p2 _ (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
      · exact stepEmit rest' p2 _ (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- ".."
    · have h1 := advancePos_offset_gt p '.'; have h2 := advancePos_offset_gt (advancePos p '.') '.'
      exact stepEmit _ _ .dotDot (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "->"
    · have h1 := advancePos_offset_gt p '-'; have h2 := advancePos_offset_gt (advancePos p '-') '>'
      exact stepEmit _ _ .arrow (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "|>"
    · have h1 := advancePos_offset_gt p '|'; have h2 := advancePos_offset_gt (advancePos p '|') '>'
      exact stepEmit _ _ .pipeGt (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "||"
    · have h1 := advancePos_offset_gt p '|'; have h2 := advancePos_offset_gt (advancePos p '|') '|'
      exact stepEmit _ _ .pipePipe (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "&&"
    · have h1 := advancePos_offset_gt p '&'; have h2 := advancePos_offset_gt (advancePos p '&') '&'
      exact stepEmit _ _ .ampAmp (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "=>"
    · have h1 := advancePos_offset_gt p '='; have h2 := advancePos_offset_gt (advancePos p '=') '>'
      exact stepEmit _ _ .fatArrow (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "=="
    · have h1 := advancePos_offset_gt p '='; have h2 := advancePos_offset_gt (advancePos p '=') '='
      exact stepEmit _ _ .eqEq (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "!="
    · have h1 := advancePos_offset_gt p '!'; have h2 := advancePos_offset_gt (advancePos p '!') '='
      exact stepEmit _ _ .bangEq (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "!"
    · have h1 := advancePos_offset_gt p '!'
      exact stepEmit _ _ .bang (by simp) h1 (fun h => by cases h) rfl trivial
    -- "<="
    · have h1 := advancePos_offset_gt p '<'; have h2 := advancePos_offset_gt (advancePos p '<') '='
      exact stepEmit _ _ .ltEq (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- ">="
    · have h1 := advancePos_offset_gt p '>'; have h2 := advancePos_offset_gt (advancePos p '>') '='
      exact stepEmit _ _ .gtEq (by simp; omega) (by omega) (fun h => by cases h) rfl trivial
    -- "0x"
    · rename_i rest
      have h1 := advancePos_offset_gt p '0'
      have h2 := advancePos_offset_gt (advancePos p '0') 'x'
      cases hHex : takeHexDigits p rest (advancePos (advancePos p '0') 'x') 0 0 with
      | error e => exact stepErr e (takeHexDigits_err_ne_fuel _ _ _ _ _ _ hHex)
      | ok hRes =>
        rcases hRes with ⟨val, count, rest', p2⟩
        dsimp only
        have ⟨hL1, hO1⟩ := takeHexDigits_spec rest p _ 0 0 val count rest' p2 hHex
        cases hZero : (count == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hSuf : parseIntSuffix p p2 val false rest' with
          | error e => exact stepErr e (parseIntSuffix_err_ne_fuel _ _ _ _ _ _ hSuf)
          | ok sRes =>
            rcases sRes with ⟨tokK, rFinal, pFinal⟩
            dsimp only
            have ⟨hL2, hO2, hNE, hNV, hND⟩ := parseIntSuffix_spec _ _ _ _ _ _ _ _ hSuf
            exact stepEmit rFinal pFinal tokK (by simp; omega) (by omega) hNE hNV hND
        · simp only [↓reduceIte]
          exact stepErr _ (by dsimp only; decide)
    -- "0X"
    · rename_i rest
      have h1 := advancePos_offset_gt p '0'
      have h2 := advancePos_offset_gt (advancePos p '0') 'x'
      cases hHex : takeHexDigits p rest (advancePos (advancePos p '0') 'x') 0 0 with
      | error e => exact stepErr e (takeHexDigits_err_ne_fuel _ _ _ _ _ _ hHex)
      | ok hRes =>
        rcases hRes with ⟨val, count, rest', p2⟩
        dsimp only
        have ⟨hL1, hO1⟩ := takeHexDigits_spec rest p _ 0 0 val count rest' p2 hHex
        cases hZero : (count == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hSuf : parseIntSuffix p p2 val false rest' with
          | error e => exact stepErr e (parseIntSuffix_err_ne_fuel _ _ _ _ _ _ hSuf)
          | ok sRes =>
            rcases sRes with ⟨tokK, rFinal, pFinal⟩
            dsimp only
            have ⟨hL2, hO2, hNE, hNV, hND⟩ := parseIntSuffix_spec _ _ _ _ _ _ _ _ hSuf
            exact stepEmit rFinal pFinal tokK (by simp; omega) (by omega) hNE hNV hND
        · simp only [↓reduceIte]
          exact stepErr _ (by dsimp only; decide)
    -- '\'' char or lifetime
    · rename_i rest
      have h1 := advancePos_offset_gt p '\''
      cases hCh : parseCharOrLifetime rest p (advancePos p '\'') with
      | error e => exact stepErr e (parseCharOrLifetime_err_ne_fuel _ _ _ _ hCh)
      | ok cRes =>
        rcases cRes with ⟨tokK, rest', p2⟩
        dsimp only
        have ⟨hL, hO, hNE, hNV, hND⟩ := parseCharOrLifetime_spec _ _ _ _ _ _ hCh
        exact stepEmit rest' p2 tokK (by simp; omega) (by omega) hNE hNV hND
    -- '"' string literal
    · rename_i rest
      have h1 := advancePos_offset_gt p '"'
      cases hStr : parseStringLit p rest (advancePos p '"') [] with
      | error e => exact stepErr e (parseStringLit_err_ne_fuel _ _ _ _ _ hStr)
      | ok sRes =>
        rcases sRes with ⟨strVal, rest', p2⟩
        dsimp only
        have ⟨hL, hO⟩ := parseStringLit_spec rest p (advancePos p '"') [] strVal rest' p2 hStr
        exact stepEmit rest' p2 (.stringLit strVal) (by simp; omega) (by omega)
          (fun h => by cases h) rfl trivial
    -- c :: rest (single-char delimiters/ops + numbers + idents + unexpected char)
    · rename_i c rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      split
      all_goals
        first
        | exact stepEmit rest _ _ (by simp) (advancePos_offset_gt p _) (fun h => by cases h) rfl trivial
        | skip
      -- Catch-all `_` on `c`: digit / lowerStart / upperStart / unexpected
      have h1 := advancePos_offset_gt p c
      cases hDig : isDigit c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hLow : isLowerStart c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hUp : isUpperStart c
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact stepErr _ (by
              simpa only [toString, String.append_assoc] using
                ne_fuel_msg_of_prefix "unexpected character `" _ (by decide) (by decide))
          · simp only [↓reduceIte]
            have hCont := isIdentCont_of_isUpperStart c hUp
            have hAcc : ∀ x ∈ [c], isIdentCont x = true := by
              intro x hx; cases hx with | head => exact hCont | tail _ hm => cases hm
            have ⟨hL, hO, _⟩ := takeIdent_spec rest (advancePos p c) [c] hAcc
            have hNoDol := takeIdent_no_dollar rest (advancePos p c) [c] hAcc
            rcases hTI : takeIdent rest (advancePos p c) [c] with ⟨ident, rest', p2⟩
            simp only [hTI] at hL hO hNoDol ⊢
            have ⟨hNE, hNV, hND⟩ := keywordOrUpper_valid _ hNoDol
            exact stepEmit rest' p2 _ (by simp; omega) (by omega) hNE hNV hND
        · simp only [↓reduceIte]
          have hCont := isIdentCont_of_isLowerStart c hLow
          have hAcc : ∀ x ∈ [c], isIdentCont x = true := by
            intro x hx; cases hx with | head => exact hCont | tail _ hm => cases hm
          have ⟨hL, hO, _⟩ := takeIdent_spec rest (advancePos p c) [c] hAcc
          have hNoDol := takeIdent_no_dollar rest (advancePos p c) [c] hAcc
          rcases hTI : takeIdent rest (advancePos p c) [c] with ⟨ident, rest', p2⟩
          simp only [hTI] at hL hO hNoDol ⊢
          have ⟨hNE, hNV, hND⟩ := keywordOrLower_valid _ hNoDol
          exact stepEmit rest' p2 _ (by simp; omega) (by omega) hNE hNV hND
      · simp only [↓reduceIte]
        cases hNum : parseNumber c rest p (advancePos p c) with
        | error e => exact stepErr e (parseNumber_err_ne_fuel _ _ _ _ _ hNum)
        | ok nRes =>
          rcases nRes with ⟨tokK, rest', p2⟩
          dsimp only
          have ⟨hL, hO, hNE, hNV, hND⟩ := parseNumber_spec _ _ _ _ _ _ _ hNum
          exact stepEmit rest' p2 tokK (by simp; omega) (by omega) hNE hNV hND

/-- **Fuel Sufficiency (Totality) of `lexLoop`:**
    Whenever `fuel ≥ cs.length + 1`, `lexLoop` NEVER returns `"internal lexer fuel exhausted"`. -/
theorem lexLoop_never_exhausts_fuel (fuel : Nat) (cs : List Char) (p : Pos) (acc : List Token)
    (hFuel : cs.length + 1 ≤ fuel) (err : LexError) (hErr : lexLoop fuel cs p acc = .error err) :
    err.message ≠ "internal lexer fuel exhausted" :=
  (lexLoop_master fuel cs p acc).1 hFuel err hErr

/-- **Fuel Sufficiency (Totality) of `lex`:**
    For ANY input string of ANY length, `lex input` NEVER runs out of internal fuel. -/
theorem lex_never_exhausts_fuel (input : String) (err : LexError) (hErr : lex input = .error err) :
    err.message ≠ "internal lexer fuel exhausted" :=
  lexLoop_never_exhausts_fuel (input.toList.length + 2) input.toList
    { offset := 0, line := 1, col := 1 } [] (by omega) err hErr

/-- **Output Structure of `lex`:**
    Every successful `lex input = .ok toks` produces `pre ++ [eof]` where every token in `pre` is
    non-EOF, non-virtual, has strictly positive span width, and has no `'$'` in any identifier. -/
theorem lex_output_structure (input : String) (toks : List Token) (hOk : lex input = .ok toks) :
    ∃ pre eofPos,
      toks = pre ++ [Token.mk .eof (Span.point eofPos)] ∧
      (∀ t ∈ pre, ValidNonEofTok t) := by
  have ⟨⟨pre, eofPos, hEq, hPreV, _⟩, _⟩ :=
    (lexLoop_master (input.toList.length + 2) input.toList
      { offset := 0, line := 1, col := 1 } []).2 (fun _ h => by cases h) trivial toks hOk
  exact ⟨pre, eofPos, hEq, hPreV⟩

/-- **Span Monotonicity of `lex`:**
    For every adjacent pair of tokens in `lex input`, the first token's `endPos.offset` is
    less than or equal to the second token's `startPos.offset`. -/
theorem lex_spans_ordered (input : String) (toks : List Token) (hOk : lex input = .ok toks) :
    SpansOrdered toks :=
  ((lexLoop_master (input.toList.length + 2) input.toList
    { offset := 0, line := 1, col := 1 } []).2 (fun _ h => by cases h) trivial toks hOk).2

/-- `lex` NEVER emits synthetic virtual layout tokens (`vOpen`, `vClose`, `vSemi`). -/
theorem lex_no_virtual_toks (input : String) (toks : List Token) (hOk : lex input = .ok toks) :
    NoVirtualToks toks := by
  rcases lex_output_structure input toks hOk with ⟨pre, eofPos, rfl, hPreV⟩
  intro t ht
  rw [List.mem_append] at ht
  rcases ht with hPre | hEof
  · exact (hPreV t hPre).2.1
  · simp only [List.mem_singleton] at hEof
    subst hEof; rfl

/-- Every successful `lex` output contains an `.eof` token. -/
theorem lex_has_eof (input : String) (toks : List Token) (hOk : lex input = .ok toks) :
    hasEof toks := by
  rcases lex_output_structure input toks hOk with ⟨pre, eofPos, rfl, _⟩
  exact ⟨Token.mk .eof (Span.point eofPos), List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩

/-- Because `.eof` appears ONLY as the unique final token of `lex`, `takeUpToEof` is the identity. -/
theorem lex_takeUpToEof_eq (input : String) (toks : List Token) (hOk : lex input = .ok toks) :
    takeUpToEof toks = toks := by
  rcases lex_output_structure input toks hOk with ⟨pre, eofPos, rfl, hPreV⟩
  clear hOk
  induction pre with
  | nil => rfl
  | cons t rest ih =>
    have hNe : t.kind ≠ .eof := (hPreV t (List.Mem.head _)).1
    have hRest := ih (fun x hx => hPreV x (List.Mem.tail _ hx))
    simp only [List.cons_append]
    conv => lhs; unfold takeUpToEof
    cases hK : t.kind <;> first | exact absurd hK hNe | simpa using hRest

/-- No user identifier or lifetime emitted by `lex` ever contains `'$'`, ensuring compiler-internal
    `$` names (`Mod$fn`, `tryVal$...`) are provably disjoint from all lexed source identifiers. -/
theorem lex_ident_no_dollar (input : String) (toks : List Token) (hOk : lex input = .ok toks) :
    ∀ t ∈ toks, TokIdentNoDollar t.kind := by
  rcases lex_output_structure input toks hOk with ⟨pre, eofPos, rfl, hPreV⟩
  intro t ht
  rw [List.mem_append] at ht
  rcases ht with hPre | hEof
  · exact (hPreV t hPre).2.2.2
  · simp only [List.mem_singleton] at hEof
    subst hEof; trivial

/-! ### 5. Cross-Module `Lexer` -> `Layout` End-to-End Composition -/

/-- **End-to-End Lexer + Layout Dyck Balance:**
    For ANY source string accepted by `lex`, `insertLayout` produces a completely Dyck-balanced
    virtual-brace stream (`dyckBalance = some 0`). -/
theorem lex_then_insertLayout_dyck_balanced (input : String) (toks : List Token)
    (hOk : lex input = .ok toks) :
    dyckBalance 0 (insertLayout toks) = some 0 :=
  insertLayout_dyck_balanced_of_eof toks (lex_no_virtual_toks input toks hOk) (lex_has_eof input toks hOk)

/-- **End-to-End Lexer + Layout Virtual-Brace Count Equality:**
    For ANY lexed source string, `insertLayout` emits strictly equal counts of `vOpen` and `vClose`. -/
theorem lex_then_insertLayout_vBrace_counts_eq (input : String) (toks : List Token)
    (hOk : lex input = .ok toks) :
    countVOpen (insertLayout toks) = countVClose (insertLayout toks) :=
  insertLayout_vBrace_counts_eq toks (lex_no_virtual_toks input toks hOk) (lex_has_eof input toks hOk)

/-- **End-to-End Lexer + Layout Exact Token Preservation:**
    Stripping virtual layout tokens from `insertLayout toks` recovers EVERY token produced by `lex`
    with zero drops, duplicates, or reorderings. -/
theorem lex_then_insertLayout_preserves_all_tokens (input : String) (toks : List Token)
    (hOk : lex input = .ok toks) :
    stripVirtual (insertLayout toks) = toks := by
  rw [insertLayout_preserves_source_tokens toks (lex_no_virtual_toks input toks hOk)]
  exact lex_takeUpToEof_eq input toks hOk

/-- **End-to-End Lexer + Layout EOF Termination:**
    For ANY lexed source string, `insertLayout` ends with `.eof`. -/
theorem lex_then_insertLayout_ends_with_eof (input : String) (toks : List Token)
    (hOk : lex input = .ok toks) :
    (insertLayout toks).getLast?.map (·.kind) = some .eof :=
  insertLayout_ends_with_eof toks (lex_no_virtual_toks input toks hOk) (lex_has_eof input toks hOk)

/-! ### 6. Rejection Soundness -/

theorem lexLoop_rejects_tab (fuel : Nat) (rest : List Char) (p : Pos) (acc : List Token) :
    ∃ err, lexLoop (fuel + 1) ('\t' :: rest) p acc = .error err :=
  ⟨_, rfl⟩

theorem parseStringLit_rejects_unterminated (p0 p : Pos) (acc : List Char) :
    ∃ err, parseStringLit p0 [] p acc = .error err :=
  ⟨_, rfl⟩

theorem parseStringLit_rejects_newline (p0 p : Pos) (rest acc : List Char) :
    ∃ err, parseStringLit p0 ('\n' :: rest) p acc = .error err :=
  ⟨_, rfl⟩

theorem takeHexDigits_rejects_leading_underscore (p0 p : Pos) (rest : List Char) (val : Nat) :
    ∃ err, takeHexDigits p0 ('_' :: rest) p val 0 = .error err :=
  ⟨_, by unfold takeHexDigits; dsimp only; rfl⟩

theorem parseIntSuffix_rejects_hex_f32 (p0 pEnd : Pos) (val : Nat) :
    ∃ err, parseIntSuffix p0 pEnd val false ['f', '3', '2'] = .error err :=
  ⟨_, by unfold parseIntSuffix; rfl⟩

theorem parseIntSuffix_rejects_int_exponent (p0 pEnd : Pos) (val : Nat) (rest : List Char) :
    ∃ err, parseIntSuffix p0 pEnd val true ('e' :: rest) = .error err :=
  ⟨_, by unfold parseIntSuffix; rfl⟩

end Xylem.Core
