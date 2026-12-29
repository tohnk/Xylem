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
- `texprToLin?_sound` & `extractCondsFromBool_sound`: connects surface integer/boolean `TExpr`
  guards directly to `satisfiesLinCond` (end-to-end bridge from surface guards to well-founded descent).
- `dropSubterms_no_shadowed`, `dropAliases_no_shadowed`, `dropConds_no_shadowed`, and
  `collectCallSites_fuel_zero_fails`: strict binder shadowing non-leakage & fail-closed collection.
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

/-! ### Surface `TExpr` Linear & Boolean Guard Extraction Soundness -/

/-- Pure integer evaluation semantics for linear `TExpr` fragments. -/
def evalTExprInt? (val : String -> Int) : TExpr -> Option Int
  | .intLit n _ => some n
  | .localVar v _ _ => some (val v)
  | .call (.builtinRef op _ _ _) [arg] _ _ =>
    match lenBuiltinTag? op, unwrapLocalVar? arg with
    | some tag, some v => some (val s!"@len:{tag}:{v}")
    | _, _ => none
  | .unary .neg arg _ _ => (evalTExprInt? val arg).map (- ·)
  | .binary .add l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (a + b)
    | _, _ => none
  | .binary .sub l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (a - b)
    | _, _ => none
  | .binary .mul l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (a * b)
    | _, _ => none
  | _ => none

/-- Pure boolean evaluation semantics for linear comparison & logical `TExpr` guards. -/
def evalTExprBool? (val : String -> Int) : TExpr -> Option Bool
  | .unary .not arg _ _ => (evalTExprBool? val arg).map (! ·)
  | .binary .and l r _ _ _ =>
    match evalTExprBool? val l, evalTExprBool? val r with
    | some a, some b => some (a && b)
    | _, _ => none
  | .binary .or l r _ _ _ =>
    match evalTExprBool? val l, evalTExprBool? val r with
    | some a, some b => some (a || b)
    | _, _ => none
  | .binary .lt l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (decide (a < b))
    | _, _ => none
  | .binary .le l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (decide (a ≤ b))
    | _, _ => none
  | .binary .gt l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (decide (a > b))
    | _, _ => none
  | .binary .ge l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (decide (a ≥ b))
    | _, _ => none
  | .binary .eq l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (decide (a = b))
    | _, _ => none
  | .binary .neq l r _ _ _ =>
    match evalTExprInt? val l, evalTExprInt? val r with
    | some a, some b => some (decide (a ≠ b))
    | _, _ => none
  | _ => none

theorem texprToLin?_fuel_zero_none (e : TExpr) : texprToLin? 0 e = none := rfl

/-- **Linear Expression Parser Soundness (`texprToLin?_sound`):**
    Whenever `texprToLin? fuel e = some lin`, `e` evaluates under every integer valuation `val`
    to `evalLinExpr val lin`. -/
theorem texprToLin?_sound (fuel : Nat) (val : String -> Int) (e : TExpr) (lin : LinExpr)
    (h : texprToLin? fuel e = some lin) :
    evalTExprInt? val e = some (evalLinExpr val lin) := by
  induction fuel generalizing e lin with
  | zero => cases h
  | succ fuel' ih =>
    unfold texprToLin? at h
    split at h
    · rename_i n sp
      simp only [Option.some.injEq] at h; subst h
      simp [evalTExprInt?, evalLinExpr, LinExpr.ofInt, evalLinCoeffs]
    · rename_i v ty sp
      simp only [Option.some.injEq] at h; subst h
      simp [evalTExprInt?, evalLinExpr, LinExpr.ofVar, evalLinCoeffs]
    · rename_i op b1 b2 b3 arg ct sp
      cases htag : lenBuiltinTag? op with
      | none => simp [htag] at h
      | some tag =>
        cases hv : unwrapLocalVar? arg with
        | none => simp [htag, hv] at h
        | some v =>
          simp only [htag, hv, Option.some.injEq] at h; subst h
          simp [evalTExprInt?, htag, hv, evalLinExpr, LinExpr.ofVar, evalLinCoeffs]
    · rename_i arg ty sp
      cases ha : texprToLin? fuel' arg with
      | none => simp [ha] at h
      | some la =>
        simp only [ha, Option.some.injEq] at h; subst h
        rw [evalTExprInt?, ih arg la ha]
        simp [evalLinExpr_neg]
    · rename_i l r ot rt sp
      cases hl : texprToLin? fuel' l with
      | none => simp [hl] at h
      | some la =>
        cases hr : texprToLin? fuel' r with
        | none => simp [hl, hr] at h
        | some rb =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [evalTExprInt?, ih l la hl, ih r rb hr, evalLinExpr_add]
    · rename_i l r ot rt sp
      cases hl : texprToLin? fuel' l with
      | none => simp [hl] at h
      | some la =>
        cases hr : texprToLin? fuel' r with
        | none => simp [hl, hr] at h
        | some rb =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [evalTExprInt?, ih l la hl, ih r rb hr, evalLinExpr_sub]
    · rename_i k sp1 r ot rt sp
      cases hr : texprToLin? fuel' r with
      | none => simp [hr] at h
      | some rb =>
        simp only [hr, Option.some.injEq] at h; subst h
        rw [evalTExprInt?, evalTExprInt?, ih r rb hr, evalLinExpr_scale]
    · rename_i l k sp1 ot rt sp _
      cases hl : texprToLin? fuel' l with
      | none => simp [hl] at h
      | some la =>
        simp only [hl, Option.some.injEq] at h; subst h
        rw [evalTExprInt?, ih l la hl, evalTExprInt?, evalLinExpr_scale, Int.mul_comm]
    · cases h

/-- **Surface Boolean Guard Extraction Soundness (`extractCondsFromBool_sound`):**
    Whenever a surface boolean guard `e` evaluates to `!negate` under valuation `val`, every
    linear condition emitted by `extractCondsFromBool fuel negate e` holds under `val`. -/
theorem extractCondsFromBool_sound (fuel : Nat) (val : String -> Int) (negate : Bool) (e : TExpr)
    (hEval : evalTExprBool? val e = some (!negate)) :
    ∀ c ∈ extractCondsFromBool fuel negate e, satisfiesLinCond val c := by
  induction fuel generalizing negate e with
  | zero => intro c hc; cases hc
  | succ fuel' ih =>
    unfold extractCondsFromBool
    cases e with
    | unary op arg ty sp =>
      cases op with
      | not =>
        simp only [evalTExprBool?] at hEval
        cases ha : evalTExprBool? val arg with
        | none => simp [ha] at hEval
        | some b =>
          simp only [ha, Option.map_some, Option.some.injEq] at hEval
          have hb : evalTExprBool? val arg = some (!(!negate)) := by
            rw [ha]; congr 1; cases b <;> cases negate <;> simp_all
          exact ih (!negate) arg hb
      | neg => intro c hc; cases hc
    | binary op l r ot rt sp =>
      cases op with
      | and =>
        cases negate with
        | true => intro c hc; cases hc
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          simp only [evalTExprBool?, Bool.not_false] at hEval
          cases hl : evalTExprBool? val l with
          | none => simp [hl] at hEval
          | some bl =>
            cases hr : evalTExprBool? val r with
            | none => simp [hl, hr] at hEval
            | some br =>
              simp only [hl, hr, Option.some.injEq, Bool.and_eq_true] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              intro c hc
              rcases List.mem_append.mp hc with hcL | hcR
              · exact ih false l hl c hcL
              · exact ih false r hr c hcR
      | or =>
        cases negate with
        | false => intro c hc; cases hc
        | true =>
          simp only [↓reduceIte]
          simp only [evalTExprBool?, Bool.not_true] at hEval
          cases hl : evalTExprBool? val l with
          | none => simp [hl] at hEval
          | some bl =>
            cases hr : evalTExprBool? val r with
            | none => simp [hl, hr] at hEval
            | some br =>
              simp only [hl, hr, Option.some.injEq, Bool.or_eq_false_iff] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              intro c hc
              rcases List.mem_append.mp hc with hcL | hcR
              · exact ih true l hl c hcL
              · exact ih true r hr c hcR
      | lt =>
        dsimp only
        cases hl : texprToLin? 32 l with
        | none => dsimp only; intro c hc; cases hc
        | some la =>
          cases hr : texprToLin? 32 r with
          | none => dsimp only; intro c hc; cases hc
          | some rb =>
            dsimp only
            simp only [evalTExprBool?, texprToLin?_sound 32 val l la hl,
              texprToLin?_sound 32 val r rb hr, Option.some.injEq] at hEval
            have hOne : evalLinExpr val (LinExpr.ofInt 1) = 1 := by
              simp [LinExpr.ofInt, evalLinExpr, evalLinCoeffs]
            cases negate with
            | false =>
              simp only [Bool.not_false, decide_eq_true_eq] at hEval
              simp only [Bool.not_false, ↓reduceIte, List.mem_singleton]
              intro c hc; subst hc
              simp only [satisfiesLinCond, evalLinExpr_add, evalLinExpr_sub, hOne]; omega
            | true =>
              simp only [Bool.not_true, decide_eq_false_iff_not] at hEval
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
              intro c hc; subst hc
              simp only [satisfiesLinCond, evalLinExpr_sub]; omega
      | le =>
        dsimp only
        cases hl : texprToLin? 32 l with
        | none => dsimp only; intro c hc; cases hc
        | some la =>
          cases hr : texprToLin? 32 r with
          | none => dsimp only; intro c hc; cases hc
          | some rb =>
            dsimp only
            simp only [evalTExprBool?, texprToLin?_sound 32 val l la hl,
              texprToLin?_sound 32 val r rb hr, Option.some.injEq] at hEval
            have hOne : evalLinExpr val (LinExpr.ofInt 1) = 1 := by
              simp [LinExpr.ofInt, evalLinExpr, evalLinCoeffs]
            cases negate with
            | false =>
              simp only [Bool.not_false, decide_eq_true_eq] at hEval
              simp only [Bool.not_false, ↓reduceIte, List.mem_singleton]
              intro c hc; subst hc
              simp only [satisfiesLinCond, evalLinExpr_sub]; omega
            | true =>
              simp only [Bool.not_true, decide_eq_false_iff_not] at hEval
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
              intro c hc; subst hc
              simp only [satisfiesLinCond, evalLinExpr_add, evalLinExpr_sub, hOne]; omega
      | gt =>
        have hSwapped : evalTExprBool? val
            (.binary .lt r l .int .bool (Span.point { offset := 0, line := 1, col := 1 })) =
            some (!negate) := by
          simp only [evalTExprBool?] at hEval ⊢
          cases hl : evalTExprInt? val l <;> cases hr : evalTExprInt? val r <;>
            simp [hl, hr] at hEval ⊢
          exact hEval
        exact ih negate _ hSwapped
      | ge =>
        have hSwapped : evalTExprBool? val
            (.binary .le r l .int .bool (Span.point { offset := 0, line := 1, col := 1 })) =
            some (!negate) := by
          simp only [evalTExprBool?] at hEval ⊢
          cases hl : evalTExprInt? val l <;> cases hr : evalTExprInt? val r <;>
            simp [hl, hr] at hEval ⊢
          exact hEval
        exact ih negate _ hSwapped
      | eq =>
        dsimp only
        cases hl : texprToLin? 32 l with
        | none => dsimp only; intro c hc; cases hc
        | some la =>
          cases hr : texprToLin? 32 r with
          | none => dsimp only; intro c hc; cases hc
          | some rb =>
            dsimp only
            simp only [evalTExprBool?, texprToLin?_sound 32 val l la hl,
              texprToLin?_sound 32 val r rb hr, Option.some.injEq] at hEval
            cases negate with
            | false =>
              simp only [Bool.not_false, decide_eq_true_eq] at hEval
              simp only [Bool.not_false, ↓reduceIte, List.mem_cons]
              intro c hc
              rcases hc with rfl | rfl | hNil
              · simp only [satisfiesLinCond, evalLinExpr_sub]; omega
              · simp only [satisfiesLinCond, evalLinExpr_neg, evalLinExpr_sub]; omega
              · cases hNil
            | true =>
              simp only [Bool.not_true, decide_eq_false_iff_not] at hEval
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
              intro c hc; subst hc
              simp only [satisfiesLinCond, evalLinExpr_sub]; omega
      | neq =>
        have hSwapped : evalTExprBool? val
            (.binary .eq l r .int .bool (Span.point { offset := 0, line := 1, col := 1 })) =
            some (!(!negate)) := by
          simp only [evalTExprBool?] at hEval ⊢
          cases hl : evalTExprInt? val l <;> cases hr : evalTExprInt? val r <;>
            simp [hl, hr] at hEval ⊢
          cases negate <;> simp_all
        exact ih (!negate) _ hSwapped
      | _ => intro c hc; cases hc
    | _ => intro c hc; cases hc

/-! ### Strict Shadowing Non-Leakage & Fail-Closed Call-Site Collection -/

/-- No shadowed variable in `names` can ever remain in `dropSubterms names sub`. -/
theorem dropSubterms_no_shadowed (names : List String) (sub : SubtermMap) (v : String)
    (hShad : v ∈ names) :
    lookupSubterm v (dropSubterms names sub) = none := by
  induction sub with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨k, root, strict⟩
    unfold dropSubterms
    simp only [List.filter_cons]
    by_cases hk : names.contains k = true
    · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hNe : k ≠ v := fun heq => hk (heq ▸ List.contains_iff_mem.mpr hShad)
      simp only [hk, Bool.not_false, ↓reduceIte, lookupSubterm, beq_false_of_ne hNe,
        Bool.false_eq_true]
      exact ih

/-- Every alias surviving `dropAliases names als` has neither its LHS variable nor any RHS
    variable in the shadowed set `names`. -/
theorem dropAliases_no_shadowed (names : List String) (als : List (String × LinExpr)) :
    ∀ p ∈ dropAliases names als,
      p.1 ∉ names ∧ linExprMentionsAny names p.2 = false := by
  intro p hp
  unfold dropAliases at hp
  have ⟨_, hPred⟩ := List.mem_filter.mp hp
  rcases Bool.and_eq_true_iff.mp hPred with ⟨h1, h2⟩
  refine ⟨(fun hMem => by rw [List.contains_iff_mem.mpr hMem] at h1; cases h1), ?_⟩
  cases hm : linExprMentionsAny names p.2 with
  | false => rfl
  | true => simp [hm] at h2

/-- No linear condition surviving `dropConds names conds` mentions any shadowed variable in `names`. -/
theorem dropConds_no_shadowed (names : List String) (conds : List LinCond) :
    ∀ c ∈ dropConds names conds, linCondMentionsAny names c = false := by
  intro c hc
  unfold dropConds at hc
  have ⟨_, hPred⟩ := List.mem_filter.mp hc
  cases hm : linCondMentionsAny names c with
  | false => rfl
  | true => simp [hm] at hPred

theorem collectTotPatNames_fuel_zero_fails (p : TPat) :
    ∃ err, collectTotPatNames 0 p = .error err :=
  ⟨_, rfl⟩

/-- **Fail-Closed Call-Site Collection:** exhausting recursion fuel in `collectCallSites` always
    returns `.error` (NEVER silently returns `[]`, which would falsely accept non-terminating loops). -/
theorem collectCallSites_fuel_zero_fails (file : String) (localNames : List String)
    (subterms : SubtermMap) (conds : List LinCond) (aliases : List (String × LinExpr))
    (shadowed : List String) (e : TExpr) :
    ∃ err, collectCallSites 0 file localNames subterms conds aliases shadowed e = .error err :=
  ⟨_, rfl⟩

end Xylem.Core
