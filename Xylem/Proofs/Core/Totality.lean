import Xylem.Core.Totality

namespace Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for the Totality Checker's Symbolic Linear Termination Solver
(`Xylem/Core/Totality.lean`):
- Exact integer valuation semantics `evalLinExpr` for `LinExpr.add`, `neg`, `sub`, `scale`, `substLinExpr`.
- `tightenLinConds_sound`: integer disequality tightening preserves satisfaction under every valuation.
- `provesNonNeg_sound`: whenever `provesNonNeg conds target = true`, every valuation satisfying
  `conds` satisfies `0 ≤ evalLinExpr val target`.
- `decreases_check_implies_wf_descent`: whenever `provesNonNeg` discharges both strict decrease
  (`mCurr - mCall - 1 ≥ 0`) and non-negativity (`mCall ≥ 0 ∨ mCurr - 1 ≥ 0`), the measure strictly
  descends in `ℤ` with a lower bound of `0` (genuine well-founded descent on `ℕ`!).
-/

instance : LawfulBEq LinExpr where
  eq_of_beq {a b} h := by
    rcases a with ⟨c1, ts1⟩; rcases b with ⟨c2, ts2⟩
    simp only [BEq.beq, instBEqLinExpr.beq, Bool.and_eq_true] at h
    have hc : c1 = c2 := eq_of_beq h.1
    have ht : ts1 = ts2 := eq_of_beq h.2
    subst hc; subst ht; rfl
  rfl {a} := by
    rcases a with ⟨c, ts⟩
    simp only [BEq.beq, instBEqLinExpr.beq, Bool.and_eq_true]
    exact ⟨rfl, beq_self_eq_true ts⟩

def evalLinCoeffs (val : String -> Int) : List (String × Int) -> Int
  | [] => 0
  | (k, c) :: rest => c * val k + evalLinCoeffs val rest

def evalLinExpr (val : String -> Int) (e : LinExpr) : Int :=
  e.const + evalLinCoeffs val e.coeffs

def satisfiesLinCond (val : String -> Int) : LinCond -> Prop
  | .leZero e => evalLinExpr val e ≤ 0
  | .neqZero e => evalLinExpr val e ≠ 0

theorem evalLinCoeffs_addCoeff (val : String -> Int) (v : String) (c : Int) (ts : List (String × Int)) :
    evalLinCoeffs val (addCoeff v c ts) = c * val v + evalLinCoeffs val ts := by
  induction ts with
  | nil =>
    unfold addCoeff
    by_cases hc : c = 0
    · subst hc; simp [evalLinCoeffs]
    · have hne : (c == 0) = false := beq_false_of_ne hc
      simp [hne, evalLinCoeffs]
  | cons p rest ih =>
    rcases p with ⟨k, cur⟩
    unfold addCoeff
    by_cases hkv : k = v
    · subst hkv
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hz : cur + c = 0
      · have hb : (cur + c == 0) = true := beq_iff_eq.mpr hz
        simp only [hb, ↓reduceIte, evalLinCoeffs]
        have : c * val k + cur * val k = 0 := by
          have h1 : c * val k + cur * val k = (cur + c) * val k := by
            rw [Int.add_mul, Int.add_comm]
          rw [h1, hz, Int.zero_mul]
        omega
      · have hb : (cur + c == 0) = false := beq_false_of_ne hz
        simp only [hb, Bool.false_eq_true, ↓reduceIte, evalLinCoeffs]
        have : (cur + c) * val k = c * val k + cur * val k := by
          rw [Int.add_mul, Int.add_comm]
        omega
    · have hne : (k == v) = false := beq_false_of_ne hkv
      simp only [hne, Bool.false_eq_true, ↓reduceIte, evalLinCoeffs, ih]
      omega

private theorem evalLinCoeffs_foldl_addCoeff (val : String -> Int) (acc bs : List (String × Int)) :
    evalLinCoeffs val (bs.foldl (fun a (v, c) => addCoeff v c a) acc) =
    evalLinCoeffs val acc + evalLinCoeffs val bs := by
  induction bs generalizing acc with
  | nil => simp [evalLinCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    simp only [List.foldl_cons, evalLinCoeffs]
    rw [ih, evalLinCoeffs_addCoeff]
    omega

theorem evalLinExpr_add (val : String -> Int) (a b : LinExpr) :
    evalLinExpr val (LinExpr.add a b) = evalLinExpr val a + evalLinExpr val b := by
  unfold evalLinExpr LinExpr.add
  dsimp only
  rw [evalLinCoeffs_foldl_addCoeff]
  omega

private theorem evalLinCoeffs_map_neg (val : String -> Int) (ts : List (String × Int)) :
    evalLinCoeffs val (ts.map fun (v, c) => (v, -c)) = -evalLinCoeffs val ts := by
  induction ts with
  | nil => simp [evalLinCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    simp only [List.map_cons, evalLinCoeffs, ih, Int.neg_mul]
    omega

theorem evalLinExpr_neg (val : String -> Int) (a : LinExpr) :
    evalLinExpr val a.neg = -evalLinExpr val a := by
  unfold evalLinExpr LinExpr.neg
  dsimp only
  rw [evalLinCoeffs_map_neg]
  omega

theorem evalLinExpr_sub (val : String -> Int) (a b : LinExpr) :
    evalLinExpr val (LinExpr.sub a b) = evalLinExpr val a - evalLinExpr val b := by
  unfold LinExpr.sub
  rw [evalLinExpr_add, evalLinExpr_neg]
  omega

private theorem evalLinCoeffs_map_scale (val : String -> Int) (k : Int) (ts : List (String × Int)) :
    evalLinCoeffs val (ts.map fun (v, c) => (v, k * c)) = k * evalLinCoeffs val ts := by
  induction ts with
  | nil => simp [evalLinCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    simp only [List.map_cons, evalLinCoeffs, ih, Int.mul_add, Int.mul_assoc]

theorem evalLinExpr_scale (val : String -> Int) (k : Int) (a : LinExpr) :
    evalLinExpr val (LinExpr.scale k a) = k * evalLinExpr val a := by
  unfold LinExpr.scale
  by_cases hk : k = 0
  · subst hk; simp [LinExpr.zero, evalLinExpr, evalLinCoeffs]
  · have hne : (k == 0) = false := beq_false_of_ne hk
    simp only [hne, Bool.false_eq_true, ↓reduceIte, evalLinExpr]
    rw [evalLinCoeffs_map_scale, Int.mul_add]

/-- Simultaneous linear substitution soundness: substituting `env` into `e` evaluates identically
    to evaluating `e` under the updated valuation `val'`. -/
theorem evalLinExpr_substLinExpr (val : String -> Int) (env : List (String × LinExpr))
    (e e' : LinExpr) (h : substLinExpr env e = some e') :
    evalLinExpr val e' =
      evalLinExpr (fun v => match env.find? (fun (k, _) => k == v) with
                            | some (_, repl) => evalLinExpr val repl
                            | none => val v) e := by
  unfold substLinExpr at h
  have hGo : ∀ (acc : LinExpr) (cs : List (String × Int)) (out : LinExpr),
      substLinExpr.go env acc cs = some out →
      evalLinExpr val out =
        evalLinExpr val acc +
        evalLinCoeffs (fun v => match env.find? (fun (k, _) => k == v) with
                                | some (_, repl) => evalLinExpr val repl
                                | none => val v) cs := by
    intro acc cs
    induction cs generalizing acc with
    | nil =>
      intro out ho
      simp only [substLinExpr.go, Option.some.injEq] at ho
      subst ho
      simp [evalLinCoeffs]
    | cons p rest ih =>
      rcases p with ⟨v, c⟩
      intro out ho
      unfold substLinExpr.go at ho
      cases hfind : env.find? (fun (k, _) => k == v) with
      | some kr =>
        rcases kr with ⟨k, repl⟩
        simp only [hfind] at ho
        have hih := ih _ out ho
        rw [hih, evalLinExpr_add, evalLinExpr_scale]
        simp only [evalLinCoeffs, hfind]
        omega
      | none =>
        simp only [hfind] at ho
        have hih := ih _ out ho
        rw [hih, evalLinExpr_add]
        simp only [evalLinCoeffs, hfind, evalLinExpr, Int.zero_add, Int.add_zero]
        omega
  have := hGo (LinExpr.ofInt e.const) e.coeffs e' h
  simpa [evalLinExpr, LinExpr.ofInt, evalLinCoeffs] using this

theorem tightenLinConds_sound (val : String -> Int) (conds : List LinCond)
    (hConds : ∀ c ∈ conds, satisfiesLinCond val c) :
    ∀ c ∈ tightenLinConds conds, satisfiesLinCond val c := by
  unfold tightenLinConds
  have hFold : ∀ (work acc : List LinCond),
      (∀ c ∈ work, satisfiesLinCond val c) →
      (∀ c ∈ acc, satisfiesLinCond val c) →
      ∀ c ∈ work.foldl (fun acc c =>
        match c with
        | .leZero e =>
          let hasNeq := conds.any fun c2 =>
            match c2 with
            | .neqZero d => d == e || d == e.neg
            | .leZero _ => false
          if hasNeq then .leZero (LinExpr.add e (LinExpr.ofInt 1)) :: acc else acc
        | .neqZero _ => acc) acc, satisfiesLinCond val c := by
    intro work
    induction work with
    | nil => intro acc _ hAcc; exact hAcc
    | cons c0 rest ih =>
      intro acc hWork hAcc
      simp only [List.foldl_cons]
      apply ih _ (fun c hc => hWork c (List.Mem.tail _ hc))
      cases c0 with
      | neqZero _ => exact hAcc
      | leZero e =>
        dsimp only
        split
        · rename_i hHas
          intro x hx
          cases hx with
          | tail _ ht => exact hAcc x ht
          | head =>
            have heLe : evalLinExpr val e ≤ 0 := hWork (.leZero e) (List.Mem.head _)
            rcases List.any_eq_true.mp hHas with ⟨c2, hc2In, hc2Eq⟩
            cases c2 with
            | leZero _ => cases hc2Eq
            | neqZero d =>
              have hdNe : evalLinExpr val d ≠ 0 := hConds (.neqZero d) hc2In
              have heNe : evalLinExpr val e ≠ 0 := by
                rcases Bool.or_eq_true_iff.mp hc2Eq with h1 | h2
                · have : d = e := eq_of_beq h1; subst this; exact hdNe
                · have : d = e.neg := eq_of_beq h2
                  subst this
                  rw [evalLinExpr_neg] at hdNe
                  omega
              simp only [satisfiesLinCond, evalLinExpr_add]
              have h1 : evalLinExpr val (LinExpr.ofInt 1) = 1 := by
                simp [LinExpr.ofInt, evalLinExpr, evalLinCoeffs]
              rw [h1]
              omega
        · exact hAcc
  exact hFold conds conds hConds hConds

/-- **Main Totality Solver Soundness Theorem (`provesNonNeg_sound`):**
    Whenever `provesNonNeg conds target = true`, every valuation `val` satisfying `conds`
    satisfies `0 ≤ evalLinExpr val target`. -/
theorem provesNonNeg_sound (val : String -> Int) (conds : List LinCond) (target : LinExpr)
    (hConds : ∀ c ∈ conds, satisfiesLinCond val c)
    (hProves : provesNonNeg conds target = true) :
    0 ≤ evalLinExpr val target := by
  unfold provesNonNeg at hProves
  dsimp only at hProves
  cases hEmpty : target.coeffs.isEmpty with
  | true =>
    simp only [hEmpty, ↓reduceIte, decide_eq_true_eq] at hProves
    cases hcs : target.coeffs with
    | nil =>
      simp only [evalLinExpr, hcs, evalLinCoeffs, Int.add_zero]
      omega
    | cons _ _ => simp [hcs] at hEmpty
  | false =>
    simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hProves
    have hTight2 : ∀ c ∈ tightenLinConds (tightenLinConds conds), satisfiesLinCond val c :=
      tightenLinConds_sound val _ (tightenLinConds_sound val conds hConds)
    split at hProves
    · rename_i hDirect
      rcases List.any_eq_true.mp hDirect with ⟨c, hcIn, hcHit⟩
      cases c with
      | neqZero _ => cases hcHit
      | leZero ce =>
        rcases Bool.and_eq_true_iff.mp hcHit with ⟨hDiffEmpty, hDiffLe⟩
        have hCe : evalLinExpr val ce ≤ 0 := hTight2 (.leZero ce) hcIn
        have hDiffConst : (LinExpr.sub target.neg ce).const ≤ 0 := decide_eq_true_eq.mp hDiffLe
        have hDiffEval : evalLinExpr val (LinExpr.sub target.neg ce) = (LinExpr.sub target.neg ce).const := by
          unfold evalLinExpr
          cases hcs : (LinExpr.sub target.neg ce).coeffs with
          | nil => simp [evalLinCoeffs]
          | cons _ _ => simp [hcs] at hDiffEmpty
        rw [evalLinExpr_sub, evalLinExpr_neg] at hDiffEval
        omega
    · rcases List.any_eq_true.mp hProves with ⟨c1, hc1In, hc1Hit⟩
      cases c1 with
      | neqZero _ => cases hc1Hit
      | leZero e1 =>
        rcases List.any_eq_true.mp hc1Hit with ⟨c2, hc2In, hc2Hit⟩
        cases c2 with
        | neqZero _ => cases hc2Hit
        | leZero e2 =>
          rcases Bool.and_eq_true_iff.mp hc2Hit with ⟨hDiffEmpty, hDiffLe⟩
          have hE1 : evalLinExpr val e1 ≤ 0 := hTight2 (.leZero e1) hc1In
          have hE2 : evalLinExpr val e2 ≤ 0 := hTight2 (.leZero e2) hc2In
          have hDiffConst : (LinExpr.sub target.neg (LinExpr.add e1 e2)).const ≤ 0 :=
            decide_eq_true_eq.mp hDiffLe
          have hDiffEval : evalLinExpr val (LinExpr.sub target.neg (LinExpr.add e1 e2)) =
              (LinExpr.sub target.neg (LinExpr.add e1 e2)).const := by
            unfold evalLinExpr
            cases hcs : (LinExpr.sub target.neg (LinExpr.add e1 e2)).coeffs with
            | nil => simp [evalLinCoeffs]
            | cons _ _ => simp [hcs] at hDiffEmpty
          rw [evalLinExpr_sub, evalLinExpr_neg, evalLinExpr_add] at hDiffEval
          omega

/-- **Well-Founded Descent Corollary:**
    When `checkDecreasesCall` succeeds on `mCurr` and `mCall` under `strictLowerBound = true`,
    every valuation satisfying `conds` satisfies strict well-founded descent `eval mCall < eval mCurr`
    and `0 ≤ eval mCurr` (and `mCall.toNat < mCurr.toNat` in `ℕ`!). -/
theorem decreases_check_implies_wf_descent (val : String -> Int) (conds : List LinCond)
    (mCurr mCall : LinExpr)
    (hConds : ∀ c ∈ conds, satisfiesLinCond val c)
    (hDec : provesNonNeg conds (LinExpr.sub (LinExpr.sub mCurr mCall) (LinExpr.ofInt 1)) = true)
    (hBound : provesNonNeg conds mCall = true ∨
              provesNonNeg conds (LinExpr.sub mCurr (LinExpr.ofInt 1)) = true) :
    evalLinExpr val mCall < evalLinExpr val mCurr ∧
    0 ≤ evalLinExpr val mCurr ∧
    (evalLinExpr val mCall).toNat < (evalLinExpr val mCurr).toNat := by
  have h1 := provesNonNeg_sound val conds _ hConds hDec
  rw [evalLinExpr_sub, evalLinExpr_sub] at h1
  have hOne : evalLinExpr val (LinExpr.ofInt 1) = 1 := by
    simp [LinExpr.ofInt, evalLinExpr, evalLinCoeffs]
  rw [hOne] at h1
  rcases hBound with hCallNN | hCurrPos
  · have h2 := provesNonNeg_sound val conds mCall hConds hCallNN
    refine ⟨by omega, by omega, by omega⟩
  · have h2 := provesNonNeg_sound val conds _ hConds hCurrPos
    rw [evalLinExpr_sub, hOne] at h2
    refine ⟨by omega, by omega, by omega⟩

end Xylem.Core
