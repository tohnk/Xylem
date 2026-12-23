import Xylem.Core.Maranget

namespace Xylem.Core

/-!
Extrinsic Lean 4 soundness proofs for Maranget's pattern-match exhaustiveness & redundancy checker
(`Xylem/Core/Maranget.lean`):
- Ground constructor value semantics (`MVal`), structural matching (`matchesPat`/`matchesRow`/`matchesMatrix`),
  and well-typedness against `MarangetOracle` (`WellTypedVal`).
- Exact soundness of `specializeRow`, `specializeMatrix`, `defaultMatrix`, `headCtors`.
- `isUseful_complete`: if a value reaches a pattern not covered by prior rows, `isUseful` returns `true`
  (contrapositively, any arm flagged redundant is genuinely unreachable by all well-typed values).
- `findMissing_none_implies_exhaustive` and `checkPatterns_ok_exhaustive`: if Maranget succeeds,
  **every** well-typed ground value matches at least one arm (zero well-typed fallthrough).
-/

instance : LawfulBEq MCtor where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, instBEqMCtor.beq] at h
    all_goals first
      | (subst h; rfl)
      | (rcases h with ⟨rfl, rfl⟩; rfl)
      | (rcases h with ⟨rfl, hr⟩; congr 1; exact eq_of_beq hr)
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqMCtor.beq]
    rename_i fs
    exact beq_self_eq_true fs

/-- Ground constructor value trees for pattern-matching semantics. -/
inductive MVal where
  | con (head : MCtor) (args : List MVal)
  deriving Repr

/-! Node count of a ground value (used as the exact termination measure for Maranget fuel). -/
mutual
  def MVal.nodes : MVal -> Nat
    | .con _ args => 1 + listValNodes args

  def listValNodes : List MVal -> Nat
    | [] => 0
    | v :: vs => v.nodes + listValNodes vs
end

theorem listValNodes_append (a b : List MVal) :
    listValNodes (a ++ b) = listValNodes a + listValNodes b := by
  induction a with
  | nil => simp [listValNodes]
  | cons x xs ih =>
    simp [listValNodes, ih, Nat.add_assoc]

/-! Exact structural pattern matching of a pattern (or row) against a ground value (or vector). -/
mutual
  def matchesPat : MPat -> MVal -> Bool
    | .wild, _ => true
    | .con h pargs, .con vh vargs =>
      h == vh && matchesRow pargs vargs

  def matchesRow : List MPat -> List MVal -> Bool
    | [], [] => true
    | p :: ps, v :: vs => matchesPat p v && matchesRow ps vs
    | _, _ => false
end

def matchesMatrix (mat : List (List MPat)) (vs : List MVal) : Bool :=
  mat.any (fun row => matchesRow row vs)

/-! Well-typed ground value and value-vector relations with respect to a `MarangetOracle`. -/
mutual
  inductive WellTypedVal (oracle : MarangetOracle) : MColTy -> MVal -> Prop where
    | mk (ty : MColTy) (c : MCtor) (args : List MVal) :
        (∀ all, oracle.sigOf ty = .finite all → c ∈ all) →
        args.length = c.arity →
        (oracle.argTysOf ty c).length = c.arity →
        WellTypedVals oracle (oracle.argTysOf ty c) args →
        WellTypedVal oracle ty (.con c args)

  inductive WellTypedVals (oracle : MarangetOracle) : List MColTy -> List MVal -> Prop where
    | nil : WellTypedVals oracle [] []
    | cons {ty : MColTy} {v : MVal} {tys : List MColTy} {vs : List MVal} :
        WellTypedVal oracle ty v →
        WellTypedVals oracle tys vs →
        WellTypedVals oracle (ty :: tys) (v :: vs)
end

theorem WellTypedVals.append {oracle : MarangetOracle} {t1 t2 : List MColTy} {v1 v2 : List MVal}
    (h1 : WellTypedVals oracle t1 v1) (h2 : WellTypedVals oracle t2 v2) :
    WellTypedVals oracle (t1 ++ t2) (v1 ++ v2) :=
  match h1 with
  | .nil => h2
  | .cons hv hrest => .cons hv (WellTypedVals.append hrest h2)

/-! Syntactic arity well-formedness for pattern nodes (`args.length = head.arity`). -/
mutual
  def patArityOk : MPat -> Prop
    | .wild => True
    | .con c args => args.length = c.arity ∧ rowArityOk args

  def rowArityOk : List MPat -> Prop
    | [] => True
    | p :: ps => patArityOk p ∧ rowArityOk ps
end

def matArityOk (mat : List (List MPat)) : Prop :=
  ∀ row ∈ mat, rowArityOk row

theorem rowArityOk_append {a b : List MPat} (ha : rowArityOk a) (hb : rowArityOk b) :
    rowArityOk (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    exact ⟨ha.1, ih ha.2⟩

theorem rowArityOk_replicateWild (n : Nat) : rowArityOk (replicateWild n) := by
  induction n with
  | zero => trivial
  | succ n' ih =>
    exact ⟨trivial, ih⟩

theorem matchesRow_append {p1 p2 : List MPat} {v1 v2 : List MVal}
    (hlen : p1.length = v1.length) :
    matchesRow (p1 ++ p2) (v1 ++ v2) = (matchesRow p1 v1 && matchesRow p2 v2) := by
  induction p1 generalizing v1 with
  | nil =>
    cases v1 with
    | nil => simp [matchesRow]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases v1 with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.cons_append, matchesRow]
      have hlen' : ps.length = vs.length := Nat.succ.inj hlen
      rw [ih hlen', Bool.and_assoc]

theorem matchesRow_replicateWild {n : Nat} {vs : List MVal} (hlen : vs.length = n) :
    matchesRow (replicateWild n) vs = true := by
  induction n generalizing vs with
  | zero =>
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n' ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      have hlen' : vs'.length = n' := Nat.succ.inj hlen
      simp only [replicateWild, List.replicate_succ, matchesRow, matchesPat, Bool.true_and]
      exact ih hlen'

theorem specializeRow_arityOk {c : MCtor} {row row' : List MPat}
    (hok : rowArityOk row) (h : specializeRow c row = some row') :
    rowArityOk row' := by
  cases row with
  | nil => simp [specializeRow] at h
  | cons p rest =>
    cases p with
    | wild =>
      simp [specializeRow] at h
      subst h
      exact rowArityOk_append (rowArityOk_replicateWild c.arity) hok.2
    | con h' args =>
      simp [specializeRow] at h
      rcases h with ⟨_, heq⟩
      subst heq
      exact rowArityOk_append hok.1.2 hok.2

theorem specializeMatrix_arityOk {c : MCtor} {mat : List (List MPat)} (hok : matArityOk mat) :
    matArityOk (specializeMatrix c mat) := by
  intro row' hmem
  unfold specializeMatrix at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨row, hrowIn, hspec⟩
  exact specializeRow_arityOk (hok row hrowIn) hspec

theorem defaultMatrix_arityOk {mat : List (List MPat)} (hok : matArityOk mat) :
    matArityOk (defaultMatrix mat) := by
  intro row' hmem
  unfold defaultMatrix at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨row, hrowIn, hdef⟩
  cases row with
  | nil => simp at hdef
  | cons p rest =>
    cases p with
    | wild =>
      simp at hdef
      subst hdef
      exact (hok _ hrowIn).2
    | con _ _ => simp at hdef

theorem specializeRow_sound_iff {c : MCtor} {row : List MPat} {args vs : List MVal}
    (hRowOk : rowArityOk row) (hArgsLen : args.length = c.arity) :
    (∃ row', specializeRow c row = some row' ∧ matchesRow row' (args ++ vs) = true) ↔
    matchesRow row (.con c args :: vs) = true := by
  cases row with
  | nil =>
    simp [specializeRow, matchesRow]
  | cons p rest =>
    cases p with
    | wild =>
      simp only [specializeRow, Option.some.injEq, exists_eq_left', matchesRow, matchesPat,
                 Bool.true_and]
      have hlen : (replicateWild c.arity).length = args.length := by
        simp [replicateWild, hArgsLen]
      rw [matchesRow_append hlen, matchesRow_replicateWild hArgsLen, Bool.true_and]
    | con h pargs =>
      simp only [specializeRow, matchesRow, matchesPat]
      by_cases heq : h = c
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left',
                   Bool.true_and]
        have hlen : pargs.length = args.length := by
          rw [hRowOk.1.1, hArgsLen]
        rw [matchesRow_append hlen]
      · have hne : (h == c) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, exists_false,
                   Bool.false_and]

theorem specializeMatrix_sound_iff {c : MCtor} {mat : List (List MPat)} {args vs : List MVal}
    (hMatOk : matArityOk mat) (hArgsLen : args.length = c.arity) :
    matchesMatrix (specializeMatrix c mat) (args ++ vs) = true ↔
    matchesMatrix mat (.con c args :: vs) = true := by
  unfold matchesMatrix specializeMatrix
  simp only [List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨row', ⟨row, hrowIn, hspec⟩, hmatch⟩
    refine ⟨row, hrowIn, ?_⟩
    exact (specializeRow_sound_iff (hMatOk row hrowIn) hArgsLen).mp ⟨row', hspec, hmatch⟩
  · rintro ⟨row, hrowIn, hmatch⟩
    rcases (specializeRow_sound_iff (hMatOk row hrowIn) hArgsLen).mpr hmatch with ⟨row', hspec, hmatch'⟩
    exact ⟨row', ⟨row, hrowIn, hspec⟩, hmatch'⟩

theorem defaultMatrix_sound {mat : List (List MPat)} {v : MVal} {vs : List MVal}
    (h : matchesMatrix (defaultMatrix mat) vs = true) :
    matchesMatrix mat (v :: vs) = true := by
  unfold matchesMatrix defaultMatrix at h
  unfold matchesMatrix
  simp only [List.any_eq_true, List.mem_filterMap] at h
  simp only [List.any_eq_true]
  rcases h with ⟨rest, ⟨row, hrowIn, hdef⟩, hmatch⟩
  cases row with
  | nil => simp at hdef
  | cons p ps =>
    cases p with
    | wild =>
      simp at hdef
      subst hdef
      exact ⟨.wild :: ps, hrowIn, by simp [matchesRow, matchesPat, hmatch]⟩
    | con _ _ => simp at hdef

private theorem headCtors_go_mem {acc : List MCtor} {mat : List (List MPat)} {h : MCtor}
    (hin : h ∈ acc ∨ ∃ args rest, (.con h args :: rest) ∈ mat) :
    h ∈ headCtors.go acc mat := by
  induction mat generalizing acc with
  | nil =>
    simp only [headCtors.go, List.mem_reverse]
    rcases hin with ha | ⟨_, _, hm⟩
    · exact ha
    · cases hm
  | cons row rest ih =>
    unfold headCtors.go
    cases row with
    | nil =>
      apply ih
      rcases hin with ha | ⟨a, r, hm⟩
      · exact Or.inl ha
      · cases hm with
        | tail _ ht => exact Or.inr ⟨a, r, ht⟩
    | cons p ps =>
      cases p with
      | wild =>
        apply ih
        rcases hin with ha | ⟨a, r, hm⟩
        · exact Or.inl ha
        · cases hm with
          | tail _ ht => exact Or.inr ⟨a, r, ht⟩
      | con h0 a0 =>
        cases hcont : acc.contains h0 with
        | true =>
          simp only [hcont, ↓reduceIte]
          apply ih
          rcases hin with ha | ⟨a, r, hm⟩
          · exact Or.inl ha
          · cases hm with
            | head => exact Or.inl (List.contains_iff_mem.mp hcont)
            | tail _ ht => exact Or.inr ⟨a, r, ht⟩
        | false =>
          simp only [hcont, Bool.false_eq_true, ↓reduceIte]
          apply ih
          rcases hin with ha | ⟨a, r, hm⟩
          · exact Or.inl (List.Mem.tail _ ha)
          · cases hm with
            | head => exact Or.inl (List.Mem.head _)
            | tail _ ht => exact Or.inr ⟨a, r, ht⟩

theorem headCtors_mem {mat : List (List MPat)} {h : MCtor} {args rest : List MPat}
    (hmem : (.con h args :: rest) ∈ mat) :
    h ∈ headCtors mat :=
  headCtors_go_mem (Or.inr ⟨args, rest, hmem⟩)

private theorem findMissingTryAll_none {fuel' : Nat} {oracle : MarangetOracle}
    {ty : MColTy} {tyRest : List MColTy} {mat : List (List MPat)} {all : List MCtor}
    (h : findMissingTryAll fuel' oracle ty tyRest mat all = .ok none) :
    ∀ c ∈ all, findMissing fuel' oracle (oracle.argTysOf ty c ++ tyRest) (specializeMatrix c mat) = .ok none := by
  induction all with
  | nil =>
    intro c hc; cases hc
  | cons c0 crest ih =>
    unfold findMissingTryAll at h
    cases h0 : findMissing fuel' oracle (oracle.argTysOf ty c0 ++ tyRest) (specializeMatrix c0 mat) with
    | error e => simp [h0] at h
    | ok opt =>
      cases opt with
      | some wit => simp [h0] at h
      | none =>
        simp only [h0] at h
        intro c hc
        cases hc with
        | head => exact h0
        | tail _ ht => exact ih h c ht

private theorem isUsefulTryAll_false {fuel' : Nat} {oracle : MarangetOracle}
    {ty : MColTy} {tyRest : List MColTy} {mat : List (List MPat)} {prest : List MPat}
    {all : List MCtor}
    (h : isUsefulTryAll fuel' oracle ty tyRest mat prest all = .ok false) :
    ∀ c ∈ all,
      isUseful fuel' oracle (oracle.argTysOf ty c ++ tyRest) (specializeMatrix c mat)
        (replicateWild c.arity ++ prest) = .ok false := by
  induction all with
  | nil => intro c hc; cases hc
  | cons c0 crest ih =>
    unfold isUsefulTryAll at h
    cases h0 : isUseful fuel' oracle (oracle.argTysOf ty c0 ++ tyRest) (specializeMatrix c0 mat)
        (replicateWild c0.arity ++ prest) with
    | error e => simp [h0] at h
    | ok b0 =>
      cases b0 with
      | true => simp [h0] at h
      | false =>
        simp only [h0] at h
        intro c hc
        cases hc with
        | head => exact h0
        | tail _ ht => exact ih h c ht

private theorem specializeMatrix_width {oracle : MarangetOracle} {ty : MColTy} {tyRest : List MColTy}
    {c : MCtor} {mat : List (List MPat)}
    (hMatOk : matArityOk mat)
    (hWidth : ∀ row ∈ mat, row.length = (ty :: tyRest).length)
    (hArgTysLen : (oracle.argTysOf ty c).length = c.arity) :
    ∀ row' ∈ specializeMatrix c mat, row'.length = (oracle.argTysOf ty c ++ tyRest).length := by
  intro row' hmem
  unfold specializeMatrix at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨row, hrowIn, hspec⟩
  have hw := hWidth row hrowIn
  cases row with
  | nil => simp [specializeRow] at hspec
  | cons p prest =>
    cases p with
    | wild =>
      simp [specializeRow] at hspec
      subst hspec
      simp [replicateWild, hArgTysLen] at hw ⊢
      omega
    | con h' pargs =>
      simp [specializeRow] at hspec
      rcases hspec with ⟨hEq, hR⟩
      subst hEq
      subst hR
      have hpLen : pargs.length = h'.arity := (hMatOk _ hrowIn).1.1
      simp [hpLen, hArgTysLen] at hw ⊢
      omega

private theorem defaultMatrix_width {ty : MColTy} {tyRest : List MColTy} {mat : List (List MPat)}
    (hWidth : ∀ row ∈ mat, row.length = (ty :: tyRest).length) :
    ∀ row' ∈ defaultMatrix mat, row'.length = tyRest.length := by
  intro row' hmem
  unfold defaultMatrix at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨row, hrowIn, hd⟩
  have hw := hWidth row hrowIn
  cases row with
  | nil => simp at hd
  | cons p prest =>
    cases p with
    | wild =>
      simp at hd
      subst hd
      simp at hw
      exact hw
    | con _ _ => simp at hd

/-- **Unconditional Main Maranget Exhaustiveness Soundness Theorem:**
    Because `findMissing` fails closed (`.error _`) on fuel exhaustion, whenever
    `findMissing fuel oracle colTys mat = .ok none` and all rows of `mat` have well-formed
    constructor arities and width `colTys.length`, **EVERY** well-typed ground value vector `vs`
    of **ARBITRARY** size/depth matches at least one row in `mat` (zero well-typed fallthrough!). -/
theorem findMissing_none_implies_exhaustive
    (fuel : Nat) (oracle : MarangetOracle)
    (colTys : List MColTy) (mat : List (List MPat)) (vs : List MVal)
    (hMatOk : matArityOk mat)
    (hWidth : ∀ row ∈ mat, row.length = colTys.length)
    (hWT : WellTypedVals oracle colTys vs)
    (hNone : findMissing fuel oracle colTys mat = .ok none) :
    matchesMatrix mat vs = true := by
  induction fuel generalizing colTys mat vs with
  | zero =>
    simp [findMissing] at hNone
  | succ fuel' ih =>
    cases hWT with
    | nil =>
      unfold findMissing at hNone
      cases hmat : mat with
      | nil => simp [hmat] at hNone
      | cons row0 rest =>
        have hlen0 : row0.length = 0 := hWidth row0 (by rw [hmat]; exact List.Mem.head _)
        cases row0 with
        | nil => simp [matchesMatrix, matchesRow]
        | cons _ _ => simp at hlen0
    | @cons ty v tyRest vs' hV hVs =>
      unfold findMissing at hNone
      cases hcomp : isCompleteSig (oracle.sigOf ty) (headCtors mat) with
      | true =>
        simp only [hcomp, ↓reduceIte] at hNone
        cases hsig : oracle.sigOf ty with
        | infinite => simp [isCompleteSig, hsig] at hcomp
        | finite all =>
          simp only [hsig] at hNone
          have hallNone := findMissingTryAll_none hNone
          cases hV with
          | mk _ c args hcIn hArgsLen hArgTysLen hArgsWT =>
            have hcNone := hallNone c (hcIn all hsig)
            have hSpecWidth := specializeMatrix_width hMatOk hWidth hArgTysLen (c := c)
            have hSpecWT := WellTypedVals.append hArgsWT hVs
            have hSpecMatch := ih (oracle.argTysOf ty c ++ tyRest) (specializeMatrix c mat)
              (args ++ vs') (specializeMatrix_arityOk hMatOk) hSpecWidth hSpecWT hcNone
            exact (specializeMatrix_sound_iff hMatOk hArgsLen).mp hSpecMatch
      | false =>
        simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hNone
        cases hdef : findMissing fuel' oracle tyRest (defaultMatrix mat) with
        | error e => simp [hdef] at hNone
        | ok opt =>
          cases opt with
          | some tailWits =>
            simp only [hdef] at hNone
            cases hsig : oracle.sigOf ty with
            | infinite => simp [hsig] at hNone
            | finite all =>
              simp only [hsig] at hNone
              split at hNone <;> cases hNone
          | none =>
            have hDefWidth := defaultMatrix_width hWidth
            have hDefMatch := ih tyRest (defaultMatrix mat) vs'
              (defaultMatrix_arityOk hMatOk) hDefWidth hVs hdef
            exact defaultMatrix_sound hDefMatch

/-- **Unconditional Soundness of Maranget Redundancy Checking (`isUseful`):**
    If a well-typed ground value vector `vs` (of arbitrary size!) matches `vec` and does NOT
    match any row of `mat`, then `isUseful` NEVER returns `.ok false` (if it succeeds with
    `.ok b`, then `b = true`). Contrapositively, any arm flagged redundant is genuinely
    unreachable by ALL well-typed values! -/
theorem isUseful_complete
    (fuel : Nat) (oracle : MarangetOracle)
    (colTys : List MColTy) (mat : List (List MPat)) (vec : List MPat) (vs : List MVal)
    (hMatOk : matArityOk mat)
    (hWidth : ∀ row ∈ mat, row.length = colTys.length)
    (hVecOk : rowArityOk vec)
    (hWT : WellTypedVals oracle colTys vs)
    (hMatchesVec : matchesRow vec vs = true)
    (hNotMat : matchesMatrix mat vs = false)
    {b : Bool} (hRes : isUseful fuel oracle colTys mat vec = .ok b) :
    b = true := by
  induction fuel generalizing colTys mat vec vs b with
  | zero => simp [isUseful] at hRes
  | succ fuel' ih =>
    cases hWT with
    | nil =>
      cases vec with
      | nil =>
        unfold isUseful at hRes
        cases hmat : mat with
        | nil => simp [hmat] at hRes; exact hRes
        | cons row0 rest =>
          have hlen0 : row0.length = 0 := hWidth row0 (by rw [hmat]; exact List.Mem.head _)
          cases row0 with
          | nil => simp [hmat, matchesMatrix, matchesRow] at hNotMat
          | cons _ _ => simp at hlen0
      | cons _ _ => simp [matchesRow] at hMatchesVec
    | @cons ty v tyRest vs' hV hVs =>
      cases vec with
      | nil => simp [matchesRow] at hMatchesVec
      | cons p prest =>
        simp only [matchesRow, Bool.and_eq_true] at hMatchesVec
        rcases hMatchesVec with ⟨hpMatch, hprestMatch⟩
        unfold isUseful at hRes
        cases p with
        | con c pargs =>
          cases hV with
          | mk _ vh vargs _ hArgsLen hArgTysLen hArgsWT =>
            simp only [matchesPat, Bool.and_eq_true] at hpMatch
            rcases hpMatch with ⟨hEq, hArgsMatch⟩
            have hEq' : c = vh := beq_iff_eq.mp hEq
            subst hEq'
            have hVecOk' : rowArityOk (pargs ++ prest) := rowArityOk_append hVecOk.1.2 hVecOk.2
            have hPargsLen : pargs.length = vargs.length := by rw [hVecOk.1.1, hArgsLen]
            have hMatchesVec' : matchesRow (pargs ++ prest) (vargs ++ vs') = true := by
              rw [matchesRow_append hPargsLen, hArgsMatch, hprestMatch]; rfl
            have hNotMat' : matchesMatrix (specializeMatrix c mat) (vargs ++ vs') = false := by
              cases hm : matchesMatrix (specializeMatrix c mat) (vargs ++ vs') with
              | false => rfl
              | true =>
                have := (specializeMatrix_sound_iff hMatOk hArgsLen).mp hm
                rw [hNotMat] at this; cases this
            exact ih (oracle.argTysOf ty c ++ tyRest) (specializeMatrix c mat)
              (pargs ++ prest) (vargs ++ vs') (specializeMatrix_arityOk hMatOk)
              (specializeMatrix_width hMatOk hWidth hArgTysLen) hVecOk'
              (WellTypedVals.append hArgsWT hVs) hMatchesVec' hNotMat' hRes
        | wild =>
          cases hcomp : isCompleteSig (oracle.sigOf ty) (headCtors mat) with
          | true =>
            simp only [hcomp, ↓reduceIte] at hRes
            cases hsig : oracle.sigOf ty with
            | infinite => simp [isCompleteSig, hsig] at hcomp
            | finite all =>
              simp only [hsig] at hRes
              cases b with
              | true => rfl
              | false =>
                have hallFalse := isUsefulTryAll_false hRes
                cases hV with
                | mk _ c vargs hcIn hArgsLen hArgTysLen hArgsWT =>
                  have hcFalse := hallFalse c (hcIn all hsig)
                  have hVecOk' : rowArityOk (replicateWild c.arity ++ prest) :=
                    rowArityOk_append (rowArityOk_replicateWild c.arity) hVecOk.2
                  have hLenW : (replicateWild c.arity).length = vargs.length := by
                    simp [replicateWild, hArgsLen]
                  have hMatchesVec' : matchesRow (replicateWild c.arity ++ prest) (vargs ++ vs') = true := by
                    rw [matchesRow_append hLenW, matchesRow_replicateWild hArgsLen, hprestMatch]; rfl
                  have hNotMat' : matchesMatrix (specializeMatrix c mat) (vargs ++ vs') = false := by
                    cases hm : matchesMatrix (specializeMatrix c mat) (vargs ++ vs') with
                    | false => rfl
                    | true =>
                      have := (specializeMatrix_sound_iff hMatOk hArgsLen).mp hm
                      rw [hNotMat] at this; cases this
                  have hTrue := ih (oracle.argTysOf ty c ++ tyRest) (specializeMatrix c mat)
                    (replicateWild c.arity ++ prest) (vargs ++ vs')
                    (specializeMatrix_arityOk hMatOk)
                    (specializeMatrix_width hMatOk hWidth hArgTysLen) hVecOk'
                    (WellTypedVals.append hArgsWT hVs) hMatchesVec' hNotMat' hcFalse
                  cases hTrue
          | false =>
            simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hRes
            have hNotMat' : matchesMatrix (defaultMatrix mat) vs' = false := by
              cases hm : matchesMatrix (defaultMatrix mat) vs' with
              | false => rfl
              | true =>
                have := defaultMatrix_sound (v := v) hm
                rw [hNotMat] at this; cases this
            exact ih tyRest (defaultMatrix mat) prest vs'
              (defaultMatrix_arityOk hMatOk) (defaultMatrix_width hWidth)
              hVecOk.2 hVs hprestMatch hNotMat' hRes

private theorem checkRows_ok_implies_findMissing_none
    {oracle : MarangetOracle} {scrutTy : MColTy} {idx : Nat}
    {seen : List (List MPat)} {pats : List MPat}
    (h : checkPatterns.checkRows oracle scrutTy idx seen pats = .ok) :
    findMissing 256 oracle [scrutTy] (seen ++ pats.map (fun p => [p])) = .ok none := by
  induction pats generalizing idx seen with
  | nil =>
    unfold checkPatterns.checkRows at h
    simp only [List.map_nil, List.append_nil]
    cases hf : findMissing 256 oracle [scrutTy] seen with
    | error msg => simp [hf] at h
    | ok opt =>
      cases opt with
      | none => rfl
      | some wit => cases wit <;> simp [hf] at h
  | cons p rest ih =>
    unfold checkPatterns.checkRows at h
    cases hu : isUseful 256 oracle [scrutTy] seen [p] with
    | error msg => simp [hu] at h
    | ok b =>
      cases b with
      | false => simp [hu] at h
      | true =>
        simp only [hu] at h
        have hih := ih h
        simpa [List.append_assoc] using hih

/-- **Unconditional Top-Level `checkPatterns` Exhaustiveness Theorem:**
    Whenever `checkPatterns oracle scrutTy pats = .ok`, **EVERY** well-typed ground value `v`
    (of arbitrary size/depth — NO `v.nodes < 256` ceiling!) matches at least one pattern `p ∈ pats`. -/
theorem checkPatterns_ok_exhaustive
    {oracle : MarangetOracle} {scrutTy : MColTy} {pats : List MPat}
    (hPatsOk : ∀ p ∈ pats, patArityOk p)
    (hOk : checkPatterns oracle scrutTy pats = .ok) :
    ∀ v, WellTypedVal oracle scrutTy v →
      ∃ p ∈ pats, matchesPat p v = true := by
  have hNone : findMissing 256 oracle [scrutTy] (pats.map (fun p => [p])) = .ok none := by
    have := checkRows_ok_implies_findMissing_none hOk
    simpa using this
  have hMatOk : matArityOk (pats.map (fun p => [p])) := by
    intro row hmem
    rcases List.mem_map.mp hmem with ⟨p, hpIn, rfl⟩
    exact ⟨hPatsOk p hpIn, trivial⟩
  have hWidth : ∀ row ∈ pats.map (fun p => [p]), row.length = 1 := by
    intro row hmem
    rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
    rfl
  intro v hV
  have hWT : WellTypedVals oracle [scrutTy] [v] :=
    WellTypedVals.cons hV WellTypedVals.nil
  have hMatch := findMissing_none_implies_exhaustive 256 oracle [scrutTy]
    (pats.map (fun p => [p])) [v] hMatOk hWidth hWT hNone
  unfold matchesMatrix at hMatch
  simp only [List.any_eq_true, List.mem_map] at hMatch
  rcases hMatch with ⟨row, ⟨p, hpIn, rfl⟩, hrowMatch⟩
  simp only [matchesRow, Bool.and_true] at hrowMatch
  exact ⟨p, hpIn, hrowMatch⟩

theorem findMissing_fuel_zero_err (oracle : MarangetOracle) (colTys : List MColTy)
    (mat : List (List MPat)) :
    ∃ msg, findMissing 0 oracle colTys mat = .error msg :=
  ⟨"pattern exhaustiveness check depth exceeded", by simp [findMissing]⟩

theorem isUseful_fuel_zero_err (oracle : MarangetOracle) (colTys : List MColTy)
    (mat : List (List MPat)) (vec : List MPat) :
    ∃ msg, isUseful 0 oracle colTys mat vec = .error msg :=
  ⟨"pattern redundancy check depth exceeded", by simp [isUseful]⟩

end Xylem.Core
