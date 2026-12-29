import Xylem.Core.Manifest

namespace Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for the `xylem.toml` Project Manifest Parser
(`Xylem/Core/Manifest.lean`):
- `moduleNameToRelPath_suffix_xy`: module-to-path mapping always appends the exact `.xy` suffix.
- `stripTomlComment_hash_prefix` & `stripTomlComment_preserves_plain`: comment stripping stops at
  unquoted `#` while leaving plain unquoted text without `#`/`"` intact.
- `splitKeyVal_none_of_no_eq`: lines without `=` deterministically fail to split.
- `parseTomlBool_ok_iff`: exact bidirectional characterization of boolean manifest flags.
- `parseTomlString_rejects_unquoted`, `parseTomlString_go_nil_fails`,
  `parseTomlString_go_plain_roundtrip`, `parseTomlString_go_rejects_trailing_nonws`:
  strict fail-closed TOML string parsing with no silent coercion.
- `splitTomlArrayItems_rejects_unterminated`, `splitTomlArrayItems_rejects_empty_item`,
  `parseTomlStringArray_rejects_unbracketed`: strict array-literal validation.
-/

/-! ### 1. Module Path Resolution -/

/-- `moduleNameToRelPath` always appends the literal `".xy"` extension suffix. -/
theorem moduleNameToRelPath_suffix_xy (modName : String) :
    ∃ stem : String, moduleNameToRelPath modName = stem ++ ".xy" :=
  ⟨String.intercalate "/" (modName.splitOn "."), rfl⟩

/-! ### 2. Comment Stripping & Key-Value Splitting -/

theorem stripTomlComment_hash_prefix (rest : String) :
    stripTomlComment ("#" ++ rest) = "" := by
  unfold stripTomlComment
  have hCs : ("#" ++ rest).toList = '#' :: rest.toList := by simp [String.toList_append]
  rw [hCs]
  rfl

private theorem stripTomlComment_go_plain (acc cs : List Char)
    (hPlain : ∀ c ∈ cs, c ≠ '#' ∧ c ≠ '"') :
    stripTomlComment.go false false acc cs = String.ofList (acc.reverse ++ cs) := by
  induction cs generalizing acc with
  | nil => simp [stripTomlComment.go]
  | cons c rest ih =>
    have ⟨hH, hQ⟩ := hPlain c (List.Mem.head _)
    have hRest : ∀ x ∈ rest, x ≠ '#' ∧ x ≠ '"' := fun x hx => hPlain x (List.Mem.tail _ hx)
    unfold stripTomlComment.go
    have hb1 : (c == '#') = false := beq_false_of_ne hH
    have hb2 : (c == '"') = false := beq_false_of_ne hQ
    simp only [Bool.false_eq_true, ↓reduceIte, hb1, hb2]
    rw [ih (c :: acc) hRest]
    simp [List.reverse_cons, List.append_assoc]

/-- Plain lines containing neither `#` nor `"` are preserved verbatim by `stripTomlComment`. -/
theorem stripTomlComment_preserves_plain (line : String)
    (hPlain : ∀ c ∈ line.toList, c ≠ '#' ∧ c ≠ '"') :
    stripTomlComment line = line := by
  unfold stripTomlComment
  rw [stripTomlComment_go_plain [] line.toList hPlain]
  simp

private theorem splitKeyVal_go_none_of_no_eq (acc cs : List Char) (hNoEq : '=' ∉ cs) :
    splitKeyVal.go acc cs = none := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    have hNe : c ≠ '=' := fun h => hNoEq (h ▸ List.Mem.head _)
    have hRest : '=' ∉ rest := fun h => hNoEq (List.Mem.tail _ h)
    unfold splitKeyVal.go
    split
    · rename_i heq; cases heq
    · rename_i _ heq; injection heq with h1 _; exact absurd h1 hNe
    · rename_i _ _ _ heq; injection heq with h1 h2; subst h1; subst h2; exact ih (c :: acc) hRest

/-- Any line without `'='` returns `none` from `splitKeyVal`. -/
theorem splitKeyVal_none_of_no_eq (line : String) (hNoEq : '=' ∉ line.toList) :
    splitKeyVal line = none :=
  splitKeyVal_go_none_of_no_eq [] line.toList hNoEq

/-! ### 3. TOML Boolean, String & Array Value Parsers -/

/-- Exact bidirectional characterization of `parseTomlBool`: only `"true"` and `"false"`
    (after ASCII whitespace trimming) are accepted; all other values fail closed. -/
theorem parseTomlBool_ok_iff (lineNo : Nat) (raw : String) (b : Bool) :
    parseTomlBool lineNo raw = .ok b ↔
      (b = true ∧ raw.trimAscii.toString = "true") ∨
      (b = false ∧ raw.trimAscii.toString = "false") := by
  unfold parseTomlBool
  generalize hS : raw.trimAscii.toString = s
  constructor
  · intro hOk
    split at hOk
    · cases hOk; exact Or.inl ⟨rfl, rfl⟩
    · cases hOk; exact Or.inr ⟨rfl, rfl⟩
    · cases hOk
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rfl

theorem parseTomlBool_rejects_non_bool (lineNo : Nat) (raw : String)
    (hNeT : raw.trimAscii.toString ≠ "true") (hNeF : raw.trimAscii.toString ≠ "false") :
    ∃ err, parseTomlBool lineNo raw = .error err := by
  unfold parseTomlBool
  generalize hS : raw.trimAscii.toString = s at hNeT hNeF ⊢
  split
  · exact absurd rfl hNeT
  · exact absurd rfl hNeF
  · exact ⟨_, rfl⟩

/-- Unquoted TOML values are rejected by `parseTomlString`. -/
theorem parseTomlString_rejects_unquoted (lineNo : Nat) (raw : String)
    (hNotQuote : raw.trimAscii.toString.toList.head? ≠ some '"') :
    ∃ err, parseTomlString lineNo raw = .error err := by
  unfold parseTomlString
  dsimp only
  cases hCs : raw.trimAscii.toString.toList with
  | nil => exact ⟨_, rfl⟩
  | cons c rest =>
    have hNe : c ≠ '"' := by
      intro heq
      rw [hCs, heq] at hNotQuote
      exact hNotQuote rfl
    split
    · rename_i _ heq; injection heq with h1 _; exact absurd h1 hNe
    · exact ⟨_, rfl⟩

/-- Unterminated TOML string literals fail closed. -/
theorem parseTomlString_go_nil_fails (lineNo : Nat) (esc : Bool) (acc : List Char) :
    ∃ err, parseTomlString.go lineNo esc acc [] = .error err :=
  ⟨_, rfl⟩

/-- Plain characters containing no `"` or `\` roundtrip verbatim through `parseTomlString.go`. -/
theorem parseTomlString_go_plain_roundtrip (lineNo : Nat) (cs acc : List Char)
    (hPlain : ∀ c ∈ cs, c ≠ '"' ∧ c ≠ '\\') :
    parseTomlString.go lineNo false acc (cs ++ ['"']) = .ok (String.ofList (acc.reverse ++ cs)) := by
  induction cs generalizing acc with
  | nil =>
    simp [parseTomlString.go]
  | cons c rest ih =>
    have ⟨hNeQ, hNeB⟩ := hPlain c (List.Mem.head _)
    have hRest : ∀ x ∈ rest, x ≠ '"' ∧ x ≠ '\\' := fun x hx => hPlain x (List.Mem.tail _ hx)
    simp only [List.cons_append]
    unfold parseTomlString.go
    have hb1 : (c == '\\') = false := beq_false_of_ne hNeB
    have hb2 : (c == '"') = false := beq_false_of_ne hNeQ
    simp only [Bool.false_eq_true, ↓reduceIte, hb1, hb2]
    rw [ih (c :: acc) hRest]
    simp [List.reverse_cons, List.append_assoc]

/-- Trailing non-whitespace characters after a closing `"` are rejected by `parseTomlString.go`. -/
theorem parseTomlString_go_rejects_trailing_nonws (lineNo : Nat) (acc : List Char)
    (c : Char) (rest : List Char) (hNotWs : c.isWhitespace = false) :
    ∃ err, parseTomlString.go lineNo false acc ('"' :: c :: rest) = .error err := by
  unfold parseTomlString.go
  simp [hNotWs]

/-- Unterminated strings inside TOML array literals fail closed. -/
theorem splitTomlArrayItems_rejects_unterminated (lineNo : Nat) (esc : Bool)
    (cur : List Char) (acc : List String) :
    ∃ err, splitTomlArrayItems.go lineNo true esc cur acc [] = .error err :=
  ⟨_, rfl⟩

/-- Empty or whitespace-only items (e.g. leading `,` or `,,`) inside TOML array literals fail closed. -/
theorem splitTomlArrayItems_rejects_empty_item (lineNo : Nat) (cur : List Char)
    (acc : List String) (rest : List Char)
    (hEmpty : (String.ofList cur.reverse).trimAscii.toString.isEmpty = true) :
    ∃ err, splitTomlArrayItems.go lineNo false false cur acc (',' :: rest) = .error err := by
  unfold splitTomlArrayItems.go
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hEmpty]
  exact ⟨_, rfl⟩

/-- Non-bracketed values are rejected by `parseTomlStringArray`. -/
theorem parseTomlStringArray_rejects_unbracketed (lineNo : Nat) (raw : String)
    (hBad : raw.trimAscii.toString.startsWith "[" = false ∨
            raw.trimAscii.toString.endsWith "]" = false) :
    ∃ err, parseTomlStringArray lineNo raw = .error err := by
  unfold parseTomlStringArray
  dsimp only
  rcases hBad with h | h
  · simp only [h, Bool.not_false, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact ⟨_, rfl⟩

end Xylem.Core
