import Xylem.Pure.SmtExport

namespace Xylem.Pure

open Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for the Untrusted SMT-LIB2 Sledgehammer Bridge
(`Xylem/Pure/SmtExport.lean`):
- **Duplicate-Free Set Helpers (`addUniqueStr_nodup`, `mergeUniqueStr_nodup`):**
  preserves `List.Nodup` and exact membership.
- **Total Descending Insertion Sort (`sortByScoreDesc_length`, `sortByScoreDesc_mem_iff`,
  `sortByScoreDesc_sorted`):**
  preserves length and element multiset/membership and outputs a strictly non-increasing list.
- **MePo Premise Selection Bounds & Closed-Theorem Invariant (`selectPremises_bounds`,
  `selectPremises_defs_subset`, `selectPremises_thms_subset_and_closed`):**
  output sizes never exceed `maxDefs`/`maxThms`, every selected definition comes from `thy.defs`,
  and every selected theorem comes from `provedThms` with `th.hyps = []` (closed theorems only).
- **SMT-LIB2 Injection-Freedom (`smtIdent_safe_chars`, `smtEscapeString_safe_ascii`):**
  sanitized identifiers consist exclusively of `[a-zA-Z0-9_]` characters (cannot inject parens,
  whitespace, quotes, or `;` comments) and escaped string literals contain only printable ASCII.
- **Solver Output & Model Parser Provenance (`parseSmtOutput_unsat_sound`,
  `parseSmtModelBindings_sound`):**
  every definition/theorem extracted from an unsat core is genuinely registered in `premiseMap`
  (with no duplicates), and every counterexample binding comes from `skolemVars` with a non-empty value.
-/

/-! ### 1. Unique-String Set Helpers -/

theorem addUniqueStr_mem_iff (xs : List String) (s x : String) :
    x ∈ addUniqueStr xs s ↔ x ∈ xs ∨ x = s := by
  unfold addUniqueStr
  cases hIn : xs.contains s
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
  · simp only [↓reduceIte]
    have hs : s ∈ xs := List.contains_iff_mem.mp hIn
    constructor
    · intro hx; exact Or.inl hx
    · rintro (hx | rfl); exact hx; exact hs

theorem addUniqueStr_nodup (xs : List String) (s : String) (hNd : xs.Nodup) :
    (addUniqueStr xs s).Nodup := by
  unfold addUniqueStr
  cases hIn : xs.contains s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hNotIn : s ∉ xs := fun hm => by rw [List.contains_iff_mem.mpr hm] at hIn; cases hIn
    exact List.nodup_append.mpr ⟨hNd, by simp [List.Nodup], fun a ha b hb => by
      simp only [List.mem_singleton] at hb
      subst hb
      intro heq; subst heq; exact hNotIn ha⟩
  · simp only [↓reduceIte]; exact hNd

theorem mergeUniqueStr_nodup (xs ys : List String) (hNd : xs.Nodup) :
    (mergeUniqueStr xs ys).Nodup := by
  unfold mergeUniqueStr
  induction ys generalizing xs with
  | nil => exact hNd
  | cons y rest ih =>
    simp only [List.foldl_cons]
    exact ih (addUniqueStr xs y) (addUniqueStr_nodup xs y hNd)

/-! ### 2. Total Descending Score Sort Soundness -/

/-- Non-increasing score order predicate for `(Nat × α)` lists. -/
def SortedDesc {α : Type} : List (Nat × α) -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.1 ≥ b.1 ∧ SortedDesc (b :: rest)

private theorem insertItem_length {α : Type} (item : Nat × α) (xs : List (Nat × α)) :
    (sortByScoreDesc.insertItem item xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    unfold sortByScoreDesc.insertItem
    split <;> simp [ih]

private theorem insertItem_mem_iff {α : Type} (item x : Nat × α) (xs : List (Nat × α)) :
    x ∈ sortByScoreDesc.insertItem item xs ↔ x = item ∨ x ∈ xs := by
  induction xs with
  | nil => simp [sortByScoreDesc.insertItem]
  | cons h t ih =>
    unfold sortByScoreDesc.insertItem
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ht)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht)
      · rintro (rfl | rfl | ht)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht)

private theorem insertItem_sorted {α : Type} (item : Nat × α) (xs : List (Nat × α))
    (hSort : SortedDesc xs) :
    SortedDesc (sortByScoreDesc.insertItem item xs) := by
  induction xs with
  | nil => trivial
  | cons h t ih =>
    unfold sortByScoreDesc.insertItem
    by_cases hGe : item.1 ≥ h.1
    · simp only [hGe, ↓reduceIte]
      exact ⟨hGe, hSort⟩
    · simp only [hGe, ↓reduceIte]
      cases t with
      | nil =>
        simp only [sortByScoreDesc.insertItem]
        exact ⟨by omega, trivial⟩
      | cons h2 t2 =>
        have hGeH : h.1 ≥ h2.1 := hSort.1
        have hTail : SortedDesc (h2 :: t2) := hSort.2
        have hSub := ih hTail
        unfold sortByScoreDesc.insertItem at hSub ⊢
        by_cases hGe2 : item.1 ≥ h2.1
        · simp only [hGe2, ↓reduceIte] at hSub ⊢
          exact ⟨by omega, hSub⟩
        · simp only [hGe2, ↓reduceIte] at hSub ⊢
          exact ⟨hGeH, hSub⟩

theorem sortByScoreDesc_length {α : Type} (xs : List (Nat × α)) :
    (sortByScoreDesc xs).length = xs.length := by
  unfold sortByScoreDesc
  have hFold : ∀ (ys acc : List (Nat × α)),
      (ys.foldl (fun a x => sortByScoreDesc.insertItem x a) acc).length = acc.length + ys.length := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, insertItem_length, List.length_cons]
      omega
  simpa using hFold xs []

theorem sortByScoreDesc_mem_iff {α : Type} (xs : List (Nat × α)) (x : Nat × α) :
    x ∈ sortByScoreDesc xs ↔ x ∈ xs := by
  unfold sortByScoreDesc
  have hFold : ∀ (ys acc : List (Nat × α)),
      x ∈ ys.foldl (fun a item => sortByScoreDesc.insertItem item a) acc ↔ x ∈ acc ∨ x ∈ ys := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, insertItem_mem_iff, List.mem_cons]
      constructor
      · rintro ((rfl | hAcc) | hRest)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hAcc
        · exact Or.inr (Or.inr hRest)
      · rintro (hAcc | rfl | hRest)
        · exact Or.inl (Or.inr hAcc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hRest
  simpa using hFold xs []

theorem sortByScoreDesc_sorted {α : Type} (xs : List (Nat × α)) :
    SortedDesc (sortByScoreDesc xs) := by
  unfold sortByScoreDesc
  have hFold : ∀ (ys acc : List (Nat × α)),
      SortedDesc acc -> SortedDesc (ys.foldl (fun a x => sortByScoreDesc.insertItem x a) acc) := by
    intro ys
    induction ys with
    | nil => intro acc h; exact h
    | cons y rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (insertItem_sorted y acc h)
  exact hFold xs [] trivial

/-! ### 3. MePo Premise Selection Bounds & Closed-Theorem Invariant -/

/-- `selectPremises` strictly respects both `maxDefs` and `maxThms` caps. -/
theorem selectPremises_bounds (thy : HolTheory) (provedThms : List (String × Thm))
    (hyps : List HolTerm) (goal : HolTerm) (maxDefs maxThms : Nat) :
    let (defs, thms) := selectPremises thy provedThms hyps goal maxDefs maxThms
    defs.length ≤ maxDefs ∧ thms.length ≤ maxThms := by
  unfold selectPremises
  dsimp only
  simp only [List.length_map, List.length_take]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _⟩

private theorem ite_some_snd {α : Type} {p : Prop} [Decidable p] {a : Nat} {x : α} {pair : Nat × α}
    (h : (if p then some (a, x) else none) = some pair) : pair.2 = x := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
  · simp only [hp, ↓reduceIte] at h; cases h

/-- Every definition selected by `selectPremises` comes from `thy.defs`, and every selected
    theorem comes from `provedThms` AND is strictly closed (`th.hyps = []`). -/
theorem selectPremises_provenance_and_closed (thy : HolTheory) (provedThms : List (String × Thm))
    (hyps : List HolTerm) (goal : HolTerm) (maxDefs maxThms : Nat) :
    let (defs, thms) := selectPremises thy provedThms hyps goal maxDefs maxThms
    (∀ d ∈ defs, d ∈ thy.defs) ∧
    (∀ p ∈ thms, p ∈ provedThms ∧ p.2.hyps = []) := by
  unfold selectPremises
  dsimp only
  constructor
  · intro d hd
    rcases List.mem_map.mp hd with ⟨pair, hPairTake, rfl⟩
    have hPairSort : pair ∈ sortByScoreDesc _ := List.mem_of_mem_take hPairTake
    have hPairFilt := (sortByScoreDesc_mem_iff _ pair).mp hPairSort
    rcases List.mem_filterMap.mp hPairFilt with ⟨d0, hd0, hSome⟩
    rw [ite_some_snd hSome]; exact hd0
  · intro p hp
    rcases List.mem_map.mp hp with ⟨pair, hPairTake, rfl⟩
    have hPairSort : pair ∈ sortByScoreDesc _ := List.mem_of_mem_take hPairTake
    have hPairFilt := (sortByScoreDesc_mem_iff _ pair).mp hPairSort
    rcases List.mem_filterMap.mp hPairFilt with ⟨item, hItem, hSome⟩
    rw [ite_some_snd hSome]
    have ⟨hMemP, hClosed⟩ := List.mem_filter.mp hItem
    refine ⟨hMemP, ?_⟩
    cases hH : item.2.hyps with
    | nil => rfl
    | cons _ _ => simp [hH] at hClosed

/-! ### 4. SMT-LIB2 Identifier & String Escaping Hygiene (Zero Syntax Injection) -/

/-- Character predicate for strictly safe SMT-LIB2 symbol characters `[a-zA-Z0-9_]`. -/
def isSafeSmtIdentChar (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_'

private theorem digitChar_safeSmt (d : Nat) (hd : d < 10) :
    isSafeSmtIdentChar (Nat.digitChar d) = true := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem toDigitsCore_safeSmt (fuel n : Nat) (acc : List Char)
    (hAcc : ∀ c ∈ acc, isSafeSmtIdentChar c = true) :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, isSafeSmtIdentChar c = true := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ f ih =>
    unfold Nat.toDigitsCore; dsimp only
    have hD := digitChar_safeSmt (n % 10) (Nat.mod_lt n (by decide))
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hD
      · exact hAcc c hmem
    · exact ih _ _ (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hD
        · exact hAcc c hmem)

private theorem nat_toString_safeSmt (n : Nat) :
    ∀ c ∈ (toString n).toList, isSafeSmtIdentChar c = true := by
  have h : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    change (Nat.repr n).toList = _; unfold Nat.repr Nat.toDigits; simp [String.toList_ofList]
  rw [h]
  exact toDigitsCore_safeSmt (n + 1) n [] (fun _ hc => nomatch hc)

private theorem toString_str_id (s : String) : toString s = s := rfl

theorem sanitizeSmtChar_safe (c : Char) :
    ∀ ch ∈ (sanitizeSmtChar c).toList, isSafeSmtIdentChar ch = true := by
  unfold sanitizeSmtChar
  cases h1 : (('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_')
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hDot : (c == '.')
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hDlr : (c == '$')
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro ch hch
        have hS : (s!"_x{c.toNat}_").toList = '_' :: 'x' :: ((toString c.toNat).toList ++ ['_']) := by
          simp [toString_str_id, String.toList_append]
        rw [hS] at hch
        rcases List.mem_cons.mp hch with rfl | hRest
        · decide
        · rcases List.mem_cons.mp hRest with rfl | hTail
          · decide
          · rcases List.mem_append.mp hTail with hDig | hEnd
            · exact nat_toString_safeSmt c.toNat ch hDig
            · rw [List.mem_singleton] at hEnd; subst hEnd; decide
      · simp only [↓reduceIte]
        intro ch hch
        have hL : "_dlr_".toList = ['_', 'd', 'l', 'r', '_'] := rfl
        rw [hL] at hch
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [↓reduceIte]
      intro ch hch
      have hL : "_dot_".toList = ['_', 'd', 'o', 't', '_'] := rfl
      rw [hL] at hch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [↓reduceIte]
    intro ch hch
    have hSing : (String.singleton c).toList = [c] := by simp [String.toList_singleton]
    rw [hSing, List.mem_singleton] at hch
    subst hch; exact h1

private theorem string_join_all {P : Char -> Prop} (ss : List String)
    (hAll : ∀ s ∈ ss, ∀ c ∈ s.toList, P c) :
    ∀ c ∈ (String.join ss).toList, P c := by
  induction ss with
  | nil => intro c hc; cases hc
  | cons s rest ih =>
    intro c hc
    have hJoin : String.join (s :: rest) = s ++ String.join rest := by
      simp [String.join, List.foldl_cons]
      have hGen : ∀ (xs : List String) (acc : String),
          xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) "" := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons x xs' ihx =>
          intro acc
          simp only [List.foldl_cons, String.empty_append]
          rw [ihx (acc ++ x), ihx x, String.append_assoc]
      exact hGen rest s
    rw [hJoin, String.toList_append] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hAll s (List.Mem.head _) c h1
    · exact ih (fun t ht => hAll t (List.Mem.tail _ ht)) c h2

/-- **SMT-LIB2 Identifier Injection-Freedom (`smtIdent_safe_chars`):**
    Whenever `pfx` consists of `[a-zA-Z0-9_]` characters, EVERY character of `smtIdent pfx name`
    is strictly in `[a-zA-Z0-9_]` — no arbitrary user identifier can ever inject parentheses,
    whitespace, quotes, or `;` comments into generated SMT-LIB2 scripts. -/
theorem smtIdent_safe_chars (pfx name : String)
    (hPfx : ∀ c ∈ pfx.toList, isSafeSmtIdentChar c = true) :
    ∀ c ∈ (smtIdent pfx name).toList, isSafeSmtIdentChar c = true := by
  unfold smtIdent
  intro c hc
  have hStr : s!"{pfx}{String.join (name.toList.map sanitizeSmtChar)}" =
      pfx ++ String.join (name.toList.map sanitizeSmtChar) := rfl
  rw [hStr, String.toList_append] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact hPfx c h1
  · exact string_join_all _ (fun s hs => by
      rcases List.mem_map.mp hs with ⟨ch, _, rfl⟩
      exact sanitizeSmtChar_safe ch) c h2

/-- **SMT-LIB2 String Literal Safety (`smtEscapeString_safe_ascii`):**
    Every character emitted by `smtEscapeString` is strictly printable ASCII (`32 ≤ c.toNat ≤ 126`). -/
theorem smtEscapeString_safe_ascii (s : String) :
    ∀ c ∈ (smtEscapeString s).toList, 32 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  unfold smtEscapeString
  apply string_join_all
  intro seg hSeg
  rcases List.mem_map.mp hSeg with ⟨ch, _, rfl⟩
  cases hQ : (ch == '"')
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hCtrl : (decide (ch.toNat < 32) || decide (ch.toNat > 126))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro x hx
      have hSing : (String.singleton ch).toList = [ch] := by simp [String.toList_singleton]
      rw [hSing, List.mem_singleton] at hx; subst hx
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hCtrl
      omega
    · simp only [↓reduceIte]
      intro x hx
      have hL : " ".toList = [' '] := rfl
      rw [hL, List.mem_singleton] at hx; subst hx
      constructor <;> decide
  · simp only [↓reduceIte]
    intro x hx
    have hL : "\"\"".toList = ['"', '"'] := rfl
    rw [hL] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (constructor <;> decide)

/-! ### 5. Unsat-Core & Counterexample Model Parser Provenance -/

private theorem foldl_inv {α β : Type} (P : α -> Prop) (f : α -> β -> α)
    (hStep : ∀ a b, P a -> P (f a b)) (xs : List β) (init : α) (h0 : P init) :
    P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x rest ih => exact ih (f init x) (hStep init x h0)

/-- **SMT Unsat-Core Provenance & Uniqueness (`parseSmtOutput_unsat_sound`):**
    Whenever `parseSmtOutput premiseMap stdout = .unsat defs thms`, every definition name in `defs`
    and every theorem name in `thms` corresponds to a real entry in `premiseMap`, and both output
    lists are duplicate-free (`Nodup`). -/
theorem parseSmtOutput_unsat_sound (premiseMap : List (String × PremiseRef)) (stdout : String)
    (defs thms : List String)
    (h : parseSmtOutput premiseMap stdout = .unsat defs thms) :
    defs.Nodup ∧ thms.Nodup ∧
    (∀ d ∈ defs, ∃ tag, (tag, .defPrem d) ∈ premiseMap) ∧
    (∀ t ∈ thms, ∃ tag, (tag, .thmPrem t) ∈ premiseMap) := by
  unfold parseSmtOutput at h
  dsimp only at h
  generalize hNE : (stdout.splitOn "\n").filterMap (fun ln =>
    let tr := ln.trimAscii.toString; if tr.isEmpty then none else some tr) = nonEmpty at h
  cases nonEmpty with
  | nil => cases h
  | cons first rest =>
    dsimp only at h
    split at h
    · injection h with hDefs hThms
      subst hDefs; subst hThms
      let Inv : List String × List String -> Prop := fun a =>
        a.1.Nodup ∧ a.2.Nodup ∧
        (∀ d ∈ a.1, ∃ tag, (tag, .defPrem d) ∈ premiseMap) ∧
        (∀ t ∈ a.2, ∃ tag, (tag, .thmPrem t) ∈ premiseMap)
      change Inv _
      apply foldl_inv Inv _ _ _ ([], [])
        ⟨List.nodup_nil, List.nodup_nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
      intro acc tok ⟨h1, h2, h3, h4⟩
      cases hFind : premiseMap.find? (fun x => x.1 == tok) with
      | none => exact ⟨h1, h2, h3, h4⟩
      | some entry =>
        rcases entry with ⟨tag, ref⟩
        have hMem := List.mem_of_find?_eq_some hFind
        cases ref with
        | defPrem dn =>
          refine ⟨addUniqueStr_nodup acc.1 dn h1, h2, ?_, h4⟩
          intro d hd
          rcases (addUniqueStr_mem_iff acc.1 dn d).mp hd with hOld | rfl
          · exact h3 d hOld
          · exact ⟨tag, hMem⟩
        | thmPrem tn =>
          refine ⟨h1, addUniqueStr_nodup acc.2 tn h2, h3, ?_⟩
          intro t ht
          rcases (addUniqueStr_mem_iff acc.2 tn t).mp ht with hOld | rfl
          · exact h4 t hOld
          · exact ⟨tag, hMem⟩
        | hypPrem _ => exact ⟨h1, h2, h3, h4⟩
        | axiomPrem _ => exact ⟨h1, h2, h3, h4⟩
    · split at h <;> cases h

/-- **Counterexample Model Binding Provenance (`parseSmtModelBindings_sound`):**
    Every `(origName, valStr)` binding returned by `parseSmtModelBindings` originates from an
    entry in `skolemVars` and carries a non-empty value string. -/
theorem parseSmtModelBindings_sound (skolemVars : List (String × String)) (modelStdout : String) :
    ∀ p ∈ parseSmtModelBindings skolemVars modelStdout,
      (∃ smtName, (smtName, p.1) ∈ skolemVars) ∧ p.2.isEmpty = false := by
  intro p hp
  unfold parseSmtModelBindings at hp
  rcases List.mem_filterMap.mp hp with ⟨chunk, _, hChunk⟩
  dsimp only at hChunk
  split at hChunk
  · rename_i smtName _ restToks _
    cases hFind : skolemVars.find? (fun (sn, _) => sn == smtName) with
    | none => simp [hFind] at hChunk
    | some entry =>
      rcases entry with ⟨sn, origName⟩
      have hMem := List.mem_of_find?_eq_some hFind
      simp only [hFind] at hChunk
      split at hChunk
      · cases hChunk
      · rename_i hNotEmpty
        injection hChunk with hEq; subst hEq
        refine ⟨⟨sn, hMem⟩, ?_⟩
        cases he : (parseSmtModelBindings.takeVal 0 (String.intercalate " " restToks).toList []).trimAscii.toString.isEmpty with
        | false => rfl
        | true => exact absurd he hNotEmpty
  · cases hChunk

end Xylem.Pure
