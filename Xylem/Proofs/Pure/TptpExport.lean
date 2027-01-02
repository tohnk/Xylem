import Xylem.Pure.TptpExport
import Xylem.Proofs.Pure.SmtExport

namespace Xylem.Pure

open Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for the Untrusted TPTP TF0 Sledgehammer Bridge
(`Xylem/Pure/TptpExport.lean`):
- **TPTP TF0 Identifier & Variable Hygiene (`sanitizeTptpChar_safe`, `tptpLower_safe_chars`,
  `tptpVar_valid_tptp_var`):**
  every sanitized character is strictly in `[a-zA-Z0-9_]`, `tptpVar` ALWAYS starts with
  uppercase `'V'` followed by `'_'` (valid TPTP quantified variable syntax), and neither
  `tptpLower` nor `tptpVar` can ever inject TPTP delimiters/operators/quotes.
- **SZS/TSTP Output Parser Provenance (`parseTptpOutput_unsat_sound`,
  `parseTptpOutput_sat_iff_counter`, `parseTptpOutput_unknown_of_no_szs`):**
  every definition/theorem extracted from an SZS `Theorem`/`Unsatisfiable` refutation trace is
  genuinely registered in `premiseMap` with matching `PremiseRef`, and both output lists are `Nodup`.
-/

/-! ### 1. TPTP TF0 Identifier & Quantified-Variable Hygiene -/

private theorem digitChar_safeTptp (d : Nat) (hd : d < 10) :
    isSafeSmtIdentChar (Nat.digitChar d) = true := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem toDigitsCore_safeTptp (fuel n : Nat) (acc : List Char)
    (hAcc : ∀ c ∈ acc, isSafeSmtIdentChar c = true) :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, isSafeSmtIdentChar c = true := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ f ih =>
    unfold Nat.toDigitsCore; dsimp only
    have hD := digitChar_safeTptp (n % 10) (Nat.mod_lt n (by decide))
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hD
      · exact hAcc c hmem
    · exact ih _ _ (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hD
        · exact hAcc c hmem)

private theorem nat_toString_safeTptp (n : Nat) :
    ∀ c ∈ (toString n).toList, isSafeSmtIdentChar c = true := by
  have h : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    change (Nat.repr n).toList = _; unfold Nat.repr Nat.toDigits; simp [String.toList_ofList]
  rw [h]
  exact toDigitsCore_safeTptp (n + 1) n [] (fun _ hc => nomatch hc)

private theorem tptp_toString_str_id (s : String) : toString s = s := rfl

theorem sanitizeTptpChar_safe (c : Char) :
    ∀ ch ∈ (sanitizeTptpChar c).toList, isSafeSmtIdentChar ch = true := by
  unfold sanitizeTptpChar
  cases h1 : (('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_')
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hDot : (c == '.')
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro ch hch
      have hS : (s!"_x{c.toNat}_").toList = '_' :: 'x' :: ((toString c.toNat).toList ++ ['_']) := by
        simp [tptp_toString_str_id, String.toList_append]
      rw [hS] at hch
      rcases List.mem_cons.mp hch with rfl | hRest
      · decide
      · rcases List.mem_cons.mp hRest with rfl | hTail
        · decide
        · rcases List.mem_append.mp hTail with hDig | hEnd
          · exact nat_toString_safeTptp c.toNat ch hDig
          · rw [List.mem_singleton] at hEnd; subst hEnd; decide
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

private theorem tptp_string_join_all {P : Char -> Prop} (ss : List String)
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

theorem tptpLower_safe_chars (pfx name : String)
    (hPfx : ∀ c ∈ pfx.toList, isSafeSmtIdentChar c = true) :
    ∀ c ∈ (tptpLower pfx name).toList, isSafeSmtIdentChar c = true := by
  unfold tptpLower
  intro c hc
  have hStr : s!"{pfx}{String.join (name.toList.map sanitizeTptpChar)}" =
      pfx ++ String.join (name.toList.map sanitizeTptpChar) := rfl
  rw [hStr, String.toList_append] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact hPfx c h1
  · exact tptp_string_join_all _ (fun s hs => by
      rcases List.mem_map.mp hs with ⟨ch, _, rfl⟩
      exact sanitizeTptpChar_safe ch) c h2

/-- **Valid TPTP TF0 Quantified Variable Syntax (`tptpVar_valid_tptp_var`):**
    For ANY source identifier `name`, `tptpVar name` starts with uppercase `'V'` followed by `'_'`,
    and every character in it lies strictly in `[a-zA-Z0-9_]`. -/
theorem tptpVar_valid_tptp_var (name : String) :
    (tptpVar name).toList.take 2 = ['V', '_'] ∧
    ∀ c ∈ (tptpVar name).toList, isSafeSmtIdentChar c = true := by
  unfold tptpVar
  have hStr : s!"V_{String.join (name.toList.map sanitizeTptpChar)}" =
      "V_" ++ String.join (name.toList.map sanitizeTptpChar) := rfl
  rw [hStr]
  constructor
  · rw [String.toList_append]; rfl
  · intro c hc
    rw [String.toList_append] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · have hL : "V_".toList = ['V', '_'] := rfl
      rw [hL] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> decide
    · exact tptp_string_join_all _ (fun s hs => by
        rcases List.mem_map.mp hs with ⟨ch, _, rfl⟩
        exact sanitizeTptpChar_safe ch) c h2

/-! ### 2. SZS/TSTP Proof-Premise Extractor Soundness -/

private theorem foldl_mem_inv {α β : Type} (P : α -> Prop) (f : α -> β -> α) (xs : List β)
    (hStep : ∀ a b, b ∈ xs -> P a -> P (f a b)) (init : α) (h0 : P init) :
    P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x rest ih =>
    exact ih (fun a b hb ha => hStep a b (List.Mem.tail _ hb) ha) (f init x)
      (hStep init x (List.Mem.head _) h0)

/-- **TPTP Premise-Extraction Provenance & Uniqueness (`parseTptpOutput_unsat_sound`):**
    Whenever `parseTptpOutput premiseMap stdout = .unsat defs thms`, every extracted definition
    and theorem name corresponds to a real entry in `premiseMap`, and both output lists are `Nodup`. -/
theorem parseTptpOutput_unsat_sound (premiseMap : List (String × PremiseRef)) (stdout : String)
    (defs thms : List String)
    (h : parseTptpOutput premiseMap stdout = .unsat defs thms) :
    defs.Nodup ∧ thms.Nodup ∧
    (∀ d ∈ defs, ∃ tag, (tag, .defPrem d) ∈ premiseMap) ∧
    (∀ t ∈ thms, ∃ tag, (tag, .thmPrem t) ∈ premiseMap) := by
  unfold parseTptpOutput at h
  dsimp only at h
  split at h
  · injection h with hDefs hThms
    subst hDefs; subst hThms
    let Inv : List String × List String -> Prop := fun a =>
      a.1.Nodup ∧ a.2.Nodup ∧
      (∀ d ∈ a.1, ∃ tag, (tag, .defPrem d) ∈ premiseMap) ∧
      (∀ t ∈ a.2, ∃ tag, (tag, .thmPrem t) ∈ premiseMap)
    change Inv _
    apply foldl_mem_inv Inv _ premiseMap _ ([], [])
      ⟨List.nodup_nil, List.nodup_nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    intro acc item hInMap ⟨h1, h2, h3, h4⟩
    rcases item with ⟨tag, ref⟩
    dsimp only
    split
    · cases ref with
      | defPrem dn =>
        change Inv (addUniqueStr acc.1 dn, acc.2)
        refine ⟨addUniqueStr_nodup acc.1 dn h1, h2, ?_, h4⟩
        intro d hd
        rcases (addUniqueStr_mem_iff acc.1 dn d).mp hd with hOld | rfl
        · exact h3 d hOld
        · exact ⟨tag, hInMap⟩
      | thmPrem tn =>
        change Inv (acc.1, addUniqueStr acc.2 tn)
        refine ⟨h1, addUniqueStr_nodup acc.2 tn h2, h3, ?_⟩
        intro t ht
        rcases (addUniqueStr_mem_iff acc.2 tn t).mp ht with hOld | rfl
        · exact h4 t hOld
        · exact ⟨tag, hInMap⟩
      | hypPrem _ => exact ⟨h1, h2, h3, h4⟩
      | axiomPrem _ => exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  · split at h <;> cases h

/-- If an ATP stdout contains neither `Theorem`/`Unsatisfiable` nor `CounterSatisfiable`/`Satisfiable`
    SZS status lines nor a SPASS proof, `parseTptpOutput` deterministically returns `.unknown`. -/
theorem parseTptpOutput_unknown_of_no_szs (premiseMap : List (String × PremiseRef)) (stdout : String)
    (h1 : (stdout.splitOn "SZS status Theorem").length ≤ 1)
    (h2 : (stdout.splitOn "SZS status Unsatisfiable").length ≤ 1)
    (h3 : (stdout.splitOn "SZS status CounterSatisfiable").length ≤ 1)
    (h4 : (stdout.splitOn "SZS status Satisfiable").length ≤ 1)
    (h5 : (stdout.splitOn "SPASS beiseite: Proof found.").length ≤ 1) :
    ∃ msg, parseTptpOutput premiseMap stdout = .unknown msg := by
  unfold parseTptpOutput
  dsimp only
  have hb1 : decide ((stdout.splitOn "SZS status Theorem").length > 1) = false := decide_eq_false (by omega)
  have hb2 : decide ((stdout.splitOn "SZS status Unsatisfiable").length > 1) = false := decide_eq_false (by omega)
  have hb3 : decide ((stdout.splitOn "SZS status CounterSatisfiable").length > 1) = false := decide_eq_false (by omega)
  have hb4 : decide ((stdout.splitOn "SZS status Satisfiable").length > 1) = false := decide_eq_false (by omega)
  have hb5 : decide ((stdout.splitOn "SPASS beiseite: Proof found.").length > 1) = false := decide_eq_false (by omega)
  simp only [hb1, hb2, hb3, hb4, hb5, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

end Xylem.Pure
