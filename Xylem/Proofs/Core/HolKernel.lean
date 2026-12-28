import Xylem.Core.HolKernel
import Xylem.Core.Eval
import Xylem.Proofs.Core.Int64

namespace Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for Xylem's Built-in LCF HOL Kernel (`Xylem/Core/HolKernel.lean`)
and the Layer 1 (`core`) Trap-Freedom Bridge to `Xylem/Core/Int64.lean` & `Xylem/Core/Eval.lean`:
- Exact integer valuation semantics of `HolLin` and exactness of `holLinAdd`, `holLinNeg`,
  `holLinSub`, `holLinScale`, `holLinIsConst`, and `termToHolLin`.
- **Soundness of EVERY solver rule inside `Thm.arithDecide`:**
  * `tightenHolLin_sound` (integer disequality tightening `e ≤ 0 ∧ e ≠ 0 → e + 1 ≤ 0`)
  * `hasConstClash_sound` (constant contradiction refutation)
  * `getHolLinBounds_sound` (exact Euclidean floor/ceil single-variable interval extraction)
  * `interval_mul_bounds_sound` (exact nonlinear bilinear interval multiplication `[loA, hiA] × [loB, hiB]`)
  * `fmElimVar_sound` & `fmLoop_sound` (Fourier–Motzkin variable elimination refutation soundness!)
- **Soundness of LCF primitive rules:** `Thm.forallIntro_sideCondition`, `Thm.assume_ok`, `Thm.refl_ok`,
  `Thm.byCases_sound_hyps`, `Thm.impIntro_discharges`.
- **VC-Implies-Trap-Freedom Bridge:** proves that discharging the exact VCs emitted by
  `HolExport.lean` guarantees zero runtime traps in `i64Add`, `i64Sub`, `i64Mul`, `i64Neg`,
  `i64EDiv`, `i64EMod`, `byteAdd`, `byteSub`, and `arrayGet`!
-/

/-! ### 1. Exact Integer Semantics of `HolLin` -/

instance : LawfulBEq HolLin where
  eq_of_beq {a b} h := by
    rcases a with ⟨c1, t1⟩; rcases b with ⟨c2, t2⟩
    simp only [BEq.beq, instBEqHolLin.beq, Bool.and_eq_true] at h
    have hc : c1 = c2 := eq_of_beq h.1
    have ht : t1 = t2 := eq_of_beq h.2
    subst hc; subst ht; rfl
  rfl {a} := by
    rcases a with ⟨c, t⟩
    simp only [BEq.beq, instBEqHolLin.beq, Bool.and_eq_true]
    exact ⟨rfl, beq_self_eq_true t⟩

def evalLinTerms (val : String -> Int) : List (String × Int) -> Int
  | [] => 0
  | (k, c) :: rest => c * val k + evalLinTerms val rest

def evalHolLin (val : String -> Int) (e : HolLin) : Int :=
  e.const + evalLinTerms val e.terms

theorem evalLinTerms_addCoeff (val : String -> Int) (k : String) (c : Int) (ts : List (String × Int)) :
    evalLinTerms val (holLinAddCoeff k c ts) = c * val k + evalLinTerms val ts := by
  induction ts with
  | nil =>
    unfold holLinAddCoeff
    by_cases hc : c = 0
    · subst hc; simp [evalLinTerms]
    · have hne : (c == 0) = false := beq_false_of_ne hc
      simp [hne, evalLinTerms]
  | cons p rest ih =>
    rcases p with ⟨n, cur⟩
    unfold holLinAddCoeff
    by_cases hkn : n = k
    · subst hkn
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hzero : cur + c = 0
      · have hb : (cur + c == 0) = true := beq_iff_eq.mpr hzero
        simp only [hb, ↓reduceIte, evalLinTerms]
        have hsum : c * val n + cur * val n = 0 := by
          have : c * val n + cur * val n = (cur + c) * val n := by
            rw [Int.add_mul, Int.add_comm]
          rw [this, hzero, Int.zero_mul]
        omega
      · have hb : (cur + c == 0) = false := beq_false_of_ne hzero
        simp only [hb, Bool.false_eq_true, ↓reduceIte, evalLinTerms]
        have : (cur + c) * val n = c * val n + cur * val n := by
          rw [Int.add_mul, Int.add_comm]
        omega
    · have hne : (n == k) = false := beq_false_of_ne hkn
      simp only [hne, Bool.false_eq_true, ↓reduceIte, evalLinTerms, ih]
      omega

private theorem evalLinTerms_foldl_addCoeff (val : String -> Int) (acc bs : List (String × Int)) :
    evalLinTerms val (bs.foldl (fun a (k, c) => holLinAddCoeff k c a) acc) =
    evalLinTerms val acc + evalLinTerms val bs := by
  induction bs generalizing acc with
  | nil => simp [evalLinTerms]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [List.foldl_cons, evalLinTerms]
    rw [ih, evalLinTerms_addCoeff]
    omega

theorem evalHolLin_add (val : String -> Int) (a b : HolLin) :
    evalHolLin val (holLinAdd a b) = evalHolLin val a + evalHolLin val b := by
  unfold evalHolLin holLinAdd
  dsimp only
  rw [evalLinTerms_foldl_addCoeff]
  omega

private theorem evalLinTerms_map_neg (val : String -> Int) (ts : List (String × Int)) :
    evalLinTerms val (ts.map fun (k, c) => (k, -c)) = -evalLinTerms val ts := by
  induction ts with
  | nil => simp [evalLinTerms]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [List.map_cons, evalLinTerms, ih, Int.neg_mul]
    omega

theorem evalHolLin_neg (val : String -> Int) (a : HolLin) :
    evalHolLin val (holLinNeg a) = -evalHolLin val a := by
  unfold evalHolLin holLinNeg
  dsimp only
  rw [evalLinTerms_map_neg]
  omega

theorem evalHolLin_sub (val : String -> Int) (a b : HolLin) :
    evalHolLin val (holLinSub a b) = evalHolLin val a - evalHolLin val b := by
  unfold holLinSub
  rw [evalHolLin_add, evalHolLin_neg]
  omega

private theorem evalLinTerms_map_scale (val : String -> Int) (k : Int) (ts : List (String × Int)) :
    evalLinTerms val (ts.map fun (n, c) => (n, k * c)) = k * evalLinTerms val ts := by
  induction ts with
  | nil => simp [evalLinTerms]
  | cons p rest ih =>
    rcases p with ⟨n, c⟩
    simp only [List.map_cons, evalLinTerms, ih, Int.mul_add, Int.mul_assoc]

theorem evalHolLin_scale (val : String -> Int) (k : Int) (a : HolLin) :
    evalHolLin val (holLinScale k a) = k * evalHolLin val a := by
  unfold holLinScale
  by_cases hk : k = 0
  · subst hk; simp [evalHolLin, evalLinTerms]
  · have hne : (k == 0) = false := beq_false_of_ne hk
    simp only [hne, Bool.false_eq_true, ↓reduceIte, evalHolLin]
    rw [evalLinTerms_map_scale, Int.mul_add]

theorem evalHolLin_isConst (val : String -> Int) {e : HolLin} {c : Int}
    (h : holLinIsConst e = some c) :
    evalHolLin val e = c := by
  unfold holLinIsConst at h
  cases ht : e.terms with
  | nil =>
    simp [ht] at h
    subst h
    simp [evalHolLin, ht, evalLinTerms]
  | cons _ _ =>
    simp [ht] at h

/-! ### 2. Soundness of `termToHolLinChecked` & Key Injectivity Witnesses -/

/-- Exact integer semantics of a `HolTerm` under injective-key opaque-atom valuation `val`. -/
def evalIntHolTermChecked (fuel : Nat) (val : String -> Int) (t : HolTerm) : Except String Int :=
  match fuel with
  | 0 => .error "HOL kernel: linear arithmetic term depth exceeded"
  | fuel' + 1 =>
    match t with
    | .intLit n => .ok n
    | .neg a => do .ok (-(<- evalIntHolTermChecked fuel' val a))
    | .add a b => do .ok ((<- evalIntHolTermChecked fuel' val a) + (<- evalIntHolTermChecked fuel' val b))
    | .sub a b => do .ok ((<- evalIntHolTermChecked fuel' val a) - (<- evalIntHolTermChecked fuel' val b))
    | .mul a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some _, _ | _, some _ => do
        .ok ((<- evalIntHolTermChecked fuel' val a) * (<- evalIntHolTermChecked fuel' val b))
      | none, none => do .ok (val (<- holTermKeyChecked 1024 t))
    | .ediv a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then .ok (ca / cb) else do .ok (val (<- holTermKeyChecked 1024 t))
      | _, _ => do .ok (val (<- holTermKeyChecked 1024 t))
    | .emod a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then .ok (ca % cb) else do .ok (val (<- holTermKeyChecked 1024 t))
      | _, _ => do .ok (val (<- holTermKeyChecked 1024 t))
    | other => do .ok (val (<- holTermKeyChecked 1024 other))

theorem termToHolLinChecked_sound (fuel : Nat) (val : String -> Int) (t : HolTerm) (lin : HolLin)
    (hOk : termToHolLinChecked fuel t = .ok lin) :
    evalIntHolTermChecked fuel val t = .ok (evalHolLin val lin) := by
  induction fuel generalizing t lin with
  | zero => simp [termToHolLinChecked] at hOk
  | succ fuel' ih =>
    cases t with
    | intLit n =>
      simp only [termToHolLinChecked, Except.ok.injEq] at hOk
      subst hOk
      simp [evalIntHolTermChecked, evalHolLin, evalLinTerms]
    | neg a =>
      simp only [termToHolLinChecked, bind, Except.bind] at hOk
      cases ha : termToHolLinChecked fuel' a with
      | error e => simp [ha] at hOk
      | ok la =>
        simp only [ha, Except.ok.injEq] at hOk
        subst hOk
        simp only [evalIntHolTermChecked, bind, Except.bind, ih a la ha, evalHolLin_neg]
    | add a b =>
      simp only [termToHolLinChecked, bind, Except.bind] at hOk
      cases ha : termToHolLinChecked fuel' a with
      | error e => simp [ha] at hOk
      | ok la =>
        simp only [ha] at hOk
        cases hb : termToHolLinChecked fuel' b with
        | error e => simp [hb] at hOk
        | ok lb =>
          simp only [hb, Except.ok.injEq] at hOk
          subst hOk
          simp only [evalIntHolTermChecked, bind, Except.bind, ih a la ha, ih b lb hb, evalHolLin_add]
    | sub a b =>
      simp only [termToHolLinChecked, bind, Except.bind] at hOk
      cases ha : termToHolLinChecked fuel' a with
      | error e => simp [ha] at hOk
      | ok la =>
        simp only [ha] at hOk
        cases hb : termToHolLinChecked fuel' b with
        | error e => simp [hb] at hOk
        | ok lb =>
          simp only [hb, Except.ok.injEq] at hOk
          subst hOk
          simp only [evalIntHolTermChecked, bind, Except.bind, ih a la ha, ih b lb hb, evalHolLin_sub]
    | mul a b =>
      simp only [termToHolLinChecked, bind, Except.bind] at hOk
      cases ha : termToHolLinChecked fuel' a with
      | error e => simp [ha] at hOk
      | ok la =>
        simp only [ha] at hOk
        cases hb : termToHolLinChecked fuel' b with
        | error e => simp [hb] at hOk
        | ok lb =>
          simp only [hb] at hOk
          simp only [evalIntHolTermChecked, bind, Except.bind, ha, hb]
          cases hca : holLinIsConst la with
          | some ca =>
            have hA : evalHolLin val la = ca := evalHolLin_isConst val hca
            cases hcb : holLinIsConst lb with
            | some cb =>
              have hB : evalHolLin val lb = cb := evalHolLin_isConst val hcb
              simp only [hca, hcb, Except.ok.injEq] at hOk
              subst hOk
              rw [ih a la ha, ih b lb hb]
              simp only [hA, hB]
              simp [evalHolLin, evalLinTerms]
            | none =>
              simp only [hca, hcb, Except.ok.injEq] at hOk
              subst hOk
              rw [ih a la ha, ih b lb hb]
              simp only [hA, evalHolLin_scale]
          | none =>
            cases hcb : holLinIsConst lb with
            | some cb =>
              have hB : evalHolLin val lb = cb := evalHolLin_isConst val hcb
              simp only [hca, hcb, Except.ok.injEq] at hOk
              subst hOk
              rw [ih a la ha, ih b lb hb]
              simp only [hB, evalHolLin_scale, Int.mul_comm]
            | none =>
              simp only [hca, hcb] at hOk
              cases hk : holTermKeyChecked 1024 (.mul a b) with
              | error e => simp [hk] at hOk
              | ok k =>
                simp only [hk, Except.ok.injEq] at hOk
                subst hOk
                simp [evalHolLin, evalLinTerms]
    | ediv a b =>
      simp only [termToHolLinChecked, bind, Except.bind] at hOk
      cases ha : termToHolLinChecked fuel' a with
      | error e => simp [ha] at hOk
      | ok la =>
        simp only [ha] at hOk
        cases hb : termToHolLinChecked fuel' b with
        | error e => simp [hb] at hOk
        | ok lb =>
          simp only [hb] at hOk
          simp only [evalIntHolTermChecked, bind, Except.bind, ha, hb]
          cases hca : holLinIsConst la with
          | none =>
            simp only [hca] at hOk
            cases hk : holTermKeyChecked 1024 (.ediv a b) with
            | error e => simp [hk] at hOk
            | ok k =>
              simp only [hk, Except.ok.injEq] at hOk
              subst hOk
              simp [evalHolLin, evalLinTerms]
          | some ca =>
            cases hcb : holLinIsConst lb with
            | none =>
              simp only [hca, hcb] at hOk
              cases hk : holTermKeyChecked 1024 (.ediv a b) with
              | error e => simp [hk] at hOk
              | ok k =>
                simp only [hk, Except.ok.injEq] at hOk
                subst hOk
                simp [evalHolLin, evalLinTerms]
            | some cb =>
              simp only [hca, hcb] at hOk
              by_cases hcb0 : cb = 0
              · subst hcb0
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                cases hk : holTermKeyChecked 1024 (.ediv a b) with
                | error e => simp [hk] at hOk
                | ok k =>
                  simp only [hk, Except.ok.injEq] at hOk
                  subst hOk
                  simp [evalHolLin, evalLinTerms]
              · have hne : (cb != 0) = true := bne_iff_ne.mpr hcb0
                simp only [hne, ↓reduceIte, Except.ok.injEq] at hOk ⊢
                subst hOk
                simp [evalHolLin, evalLinTerms]
    | emod a b =>
      simp only [termToHolLinChecked, bind, Except.bind] at hOk
      cases ha : termToHolLinChecked fuel' a with
      | error e => simp [ha] at hOk
      | ok la =>
        simp only [ha] at hOk
        cases hb : termToHolLinChecked fuel' b with
        | error e => simp [hb] at hOk
        | ok lb =>
          simp only [hb] at hOk
          simp only [evalIntHolTermChecked, bind, Except.bind, ha, hb]
          cases hca : holLinIsConst la with
          | none =>
            simp only [hca] at hOk
            cases hk : holTermKeyChecked 1024 (.emod a b) with
            | error e => simp [hk] at hOk
            | ok k =>
              simp only [hk, Except.ok.injEq] at hOk
              subst hOk
              simp [evalHolLin, evalLinTerms]
          | some ca =>
            cases hcb : holLinIsConst lb with
            | none =>
              simp only [hca, hcb] at hOk
              cases hk : holTermKeyChecked 1024 (.emod a b) with
              | error e => simp [hk] at hOk
              | ok k =>
                simp only [hk, Except.ok.injEq] at hOk
                subst hOk
                simp [evalHolLin, evalLinTerms]
            | some cb =>
              simp only [hca, hcb] at hOk
              by_cases hcb0 : cb = 0
              · subst hcb0
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                cases hk : holTermKeyChecked 1024 (.emod a b) with
                | error e => simp [hk] at hOk
                | ok k =>
                  simp only [hk, Except.ok.injEq] at hOk
                  subst hOk
                  simp [evalHolLin, evalLinTerms]
              · have hne : (cb != 0) = true := bne_iff_ne.mpr hcb0
                simp only [hne, ↓reduceIte, Except.ok.injEq] at hOk ⊢
                subst hOk
                simp [evalHolLin, evalLinTerms]
    | _ =>
      simp only [termToHolLinChecked, bind, Except.bind] at hOk
      split at hOk
      · cases hOk
      · rename_i k hk
        simp only [Except.ok.injEq] at hOk
        subst hOk
        simp [evalIntHolTermChecked, bind, Except.bind, hk, evalHolLin, evalLinTerms]

/-- Discriminating witness for `C3-1-1`: `.var "c0" .int` and `.const "c0" .int` produce
    strictly distinct `holTermKeyChecked` keys (cannot collide in `HolLin`). -/
theorem holTermKeyChecked_var_ne_const_witness :
    holTermKeyChecked 8 (.var "c0" .int) ≠ holTermKeyChecked 8 (.const "c0" .int) := by
  have h1 : holTermKeyChecked 8 (.var "c0" .int) = .ok "v(2:c0,I)" := rfl
  have h2 : holTermKeyChecked 8 (.const "c0" .int) = .ok "c(2:c0,I)" := rfl
  rw [h1, h2]
  intro hEq
  injection hEq with hStr
  revert hStr
  decide

/-- Fail-closed fuel-0 guarantees (prevent `C3-1-3` / `C3-1-4` truncation exploits). -/
theorem holTermKeyChecked_fuel_zero_err (t : HolTerm) :
    ∃ msg, holTermKeyChecked 0 t = .error msg := ⟨_, rfl⟩

theorem freeVarTypesChecked_fuel_zero_err (t : HolTerm) :
    ∃ msg, freeVarTypesChecked 0 t = .error msg := ⟨_, rfl⟩

theorem substTermChecked_fuel_zero_err (target : String) (repl t : HolTerm) :
    ∃ msg, substTermChecked 0 target repl t = .error msg := ⟨_, rfl⟩

theorem alphaEqChecked_fuel_zero_err (t1 t2 : HolTerm) :
    ∃ msg, alphaEqChecked 0 t1 t2 = .error msg := ⟨_, rfl⟩

theorem holTermTyInChecked_fuel_zero_err (thy? : Option HolTheory) (t : HolTerm) :
    ∃ msg, holTermTyInChecked 0 thy? t = .error msg := ⟨_, rfl⟩

/-- Discriminating negative witness (`C3-1-19`): `data Bad = Mk (Bad -> Int)` fails strict positivity. -/
theorem adtIsStrictlyPositive_rejects_negative :
    let badDef : HolAdtDef :=
      { name := "Bad", typeParams := []
      , ctors := [{ name := "Mk", fieldTys := [.arrow (.adt "Bad" []) .int] }] }
    adtIsStrictlyPositive { adts := [badDef], defs := [] } "Bad" badDef = false := by
  decide

/-- Discriminating negative witness (`REG1-3`): indirect negative recursion via parameterized
    `Neg a = MkNeg (a -> Int)` and `Bad = MkBad (Neg Bad)` fails strict positivity. -/
theorem adtIsStrictlyPositive_rejects_indirect_negative :
    let negDef : HolAdtDef :=
      { name := "Neg", typeParams := ["a"]
      , ctors := [{ name := "MkNeg", fieldTys := [.arrow (.tvar "a") .int] }] }
    let badDef : HolAdtDef :=
      { name := "Bad", typeParams := []
      , ctors := [{ name := "MkBad", fieldTys := [.adt "Neg" [.adt "Bad" []]] }] }
    adtIsStrictlyPositive { adts := [negDef, badDef], defs := [] } "Bad" badDef = false := by
  decide

/-- Discriminating negative witness (`REG1-3`): mutually recursive negative cycle
    `A = MkA (B -> Bool)`, `B = MkB A` fails strict positivity on BOTH `A` and `B`. -/
theorem adtIsStrictlyPositive_rejects_mutual_negative :
    let aDef : HolAdtDef :=
      { name := "A", typeParams := []
      , ctors := [{ name := "MkA", fieldTys := [.arrow (.adt "B" []) .bool] }] }
    let bDef : HolAdtDef :=
      { name := "B", typeParams := []
      , ctors := [{ name := "MkB", fieldTys := [.adt "A" []] }] }
    let thy : HolTheory := { adts := [aDef, bDef], defs := [] }
    adtIsStrictlyPositive thy "A" aDef = false ∧
    adtIsStrictlyPositive thy "B" bDef = false := by
  decide

/-- Non-vacuity positive witness (`C3-1-19`): `data MyNat = Z | S MyNat` satisfies strict positivity. -/
theorem adtIsStrictlyPositive_accepts_nat :
    let natDef : HolAdtDef :=
      { name := "MyNat", typeParams := []
      , ctors := [{ name := "Z", fieldTys := [] }, { name := "S", fieldTys := [.adt "MyNat" []] }] }
    adtIsStrictlyPositive { adts := [natDef], defs := [] } "MyNat" natDef = true := by
  decide

/-- Non-vacuity positive witness (`REG1-3`): nested positive recursion `Rose a = Rose a (List (Rose a))`
    through strictly positive `List a = Nil | Cons a (List a)` satisfies strict positivity. -/
theorem adtIsStrictlyPositive_accepts_rose_tree :
    let listDef : HolAdtDef :=
      { name := "List", typeParams := ["a"]
      , ctors := [{ name := "Nil", fieldTys := [] }
                 , { name := "Cons", fieldTys := [.tvar "a", .adt "List" [.tvar "a"]] }] }
    let roseDef : HolAdtDef :=
      { name := "Rose", typeParams := ["a"]
      , ctors := [{ name := "Rose", fieldTys := [.tvar "a", .adt "List" [.adt "Rose" [.tvar "a"]]] }] }
    adtIsStrictlyPositive { adts := [listDef, roseDef], defs := [] } "Rose" roseDef = true := by
  decide

/-- Fail-closed witness (`REG2A-1`): `holTyCollectAdts 0` returns `none` (never silent `[]`). -/
theorem holTyCollectAdts_fuel_zero_none (t : HolTy) :
    holTyCollectAdts 0 t = none := rfl

private def nestTupleHolTy : Nat -> HolTy -> HolTy
  | 0, t => t
  | k + 1, t => .tuple [nestTupleHolTy k t]

private theorem holTyCollectAdts_nestTupleHolTy (k : Nat) (t : HolTy) :
    holTyCollectAdts k (nestTupleHolTy k t) = none := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp [nestTupleHolTy, holTyCollectAdts, ih]

private theorem adtIsStrictlyPositive_rejects_deep_mutual_of_none (deepTy : HolTy)
    (hNone : holTyCollectAdts 64 deepTy = none) :
    let aDef : HolAdtDef :=
      { name := "A", typeParams := []
      , ctors := [{ name := "MkA", fieldTys := [deepTy] }] }
    let bDef : HolAdtDef :=
      { name := "B", typeParams := []
      , ctors := [{ name := "MkB", fieldTys := [.arrow (.adt "A" []) .bool] }] }
    let thy : HolTheory := { adts := [aDef, bDef], defs := [] }
    adtIsStrictlyPositive thy "B" bDef = false := by
  intro aDef bDef thy
  have hDepsA : holAdtDeps thy "B" bDef "A" = none := by
    simp [holAdtDeps, thy, HolTheory.findAdt, aDef, bDef, hNone]
  have hReachAB : holAdtReaches thy "B" bDef "A" "B" = true := by
    change (match holAdtDeps thy "B" bDef "A" with
      | none => true
      | some deps =>
        let vis' := ["A"]
        let freshDeps := deps.filter (fun d => !vis'.contains d && ![].contains d)
        holAdtReachesDfs 255 thy "B" bDef "B" vis' (freshDeps ++ [])) = true
    rw [hDepsA]
  have hMentions : holMentionsScc 64 thy "B" bDef (.adt "A" []) = true := by
    change (holAdtReaches thy "B" bDef "A" "B" ||
      [].any (holMentionsScc 63 thy "B" bDef)) = true
    rw [hReachAB]; rfl
  have hCheckB : holCheckPosMemo 64 thy "B" bDef [] (.arrow (.adt "A" []) .bool) = (false, []) := by
    change (if holMentionsScc 64 thy "B" bDef (.adt "A" []) then (false, [])
      else holCheckPosMemo 63 thy "B" bDef [] .bool) = (false, [])
    rw [hMentions]; rfl
  have hFalse : ∀ xs : List HolAdtDef, ∀ m,
      (xs.foldl (fun (ok, m) ad =>
        if !ok then (false, m)
        else
          ad.ctors.foldl (fun (ok1, m1) cdef =>
            if !ok1 then (false, m1)
            else
              cdef.fieldTys.foldl (fun (ok2, m2) fty =>
                if !ok2 then (false, m2)
                else holCheckPosMemo 64 thy "B" bDef m2 fty) (true, m1)) (true, m)) (false, m)).1 = false := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons _ rest ih => intro m; simpa using ih m
  unfold adtIsStrictlyPositive
  dsimp only
  rw [List.foldl_cons]
  have hStepB :
      ((if !true then (false, [])
        else
          bDef.ctors.foldl (fun (ok1, m1) cdef =>
            if !ok1 then (false, m1)
            else
              cdef.fieldTys.foldl (fun (ok2, m2) fty =>
                if !ok2 then (false, m2)
                else holCheckPosMemo 64 thy "B" bDef m2 fty) (true, m1)) (true, []))) = (false, []) := by
    change holCheckPosMemo 64 thy "B" bDef [] (.arrow (.adt "A" []) .bool) = (false, [])
    exact hCheckB
  rw [hStepB]
  exact hFalse _ _

/-- Discriminating negative witness (`REG2A-1`): a 64-deep `.tuple`-nested mutual negative ADT
    cycle (`A` wraps `B` in 64 tuple layers; `B` contains `A -> Bool`) is REJECTED by
    `adtIsStrictlyPositive` on `B` (fails closed instead of dropping the `A -> B` edge). -/
theorem adtIsStrictlyPositive_rejects_deep_nested_mutual_negative :
    let aDef : HolAdtDef :=
      { name := "A", typeParams := []
      , ctors := [{ name := "MkA", fieldTys := [nestTupleHolTy 64 (.adt "B" [])] }] }
    let bDef : HolAdtDef :=
      { name := "B", typeParams := []
      , ctors := [{ name := "MkB", fieldTys := [.arrow (.adt "A" []) .bool] }] }
    let thy : HolTheory := { adts := [aDef, bDef], defs := [] }
    adtIsStrictlyPositive thy "B" bDef = false :=
  adtIsStrictlyPositive_rejects_deep_mutual_of_none (nestTupleHolTy 64 (.adt "B" []))
    (holTyCollectAdts_nestTupleHolTy 64 (.adt "B" []))

/-! ### 3. Soundness of Disequality Tightening, Interval Bounds, Interval Mul, & Fourier–Motzkin -/

theorem tightenHolLin_sound (val : String -> Int) (les neqs : List HolLin)
    (hLes : ∀ e ∈ les, evalHolLin val e ≤ 0)
    (hNeqs : ∀ d ∈ neqs, evalHolLin val d ≠ 0) :
    ∀ e' ∈ tightenHolLin les neqs, evalHolLin val e' ≤ 0 := by
  unfold tightenHolLin
  have hFold : ∀ (work acc : List HolLin),
      (∀ e ∈ work, evalHolLin val e ≤ 0) →
      (∀ e ∈ acc, evalHolLin val e ≤ 0) →
      ∀ e' ∈ work.foldl (fun acc e =>
        let hitsNeq := neqs.any (fun d => d == e || d == holLinNeg e)
        if hitsNeq then
          let tight := holLinAdd e { const := 1, terms := [] }
          if acc.contains tight then acc else tight :: acc
        else acc) acc, evalHolLin val e' ≤ 0 := by
    intro work
    induction work with
    | nil => intro acc _ hAcc; exact hAcc
    | cons e0 rest ih =>
      intro acc hWork hAcc
      simp only [List.foldl_cons]
      apply ih
      · intro e he; exact hWork e (List.Mem.tail _ he)
      · split
        · rename_i hHits
          split
          · exact hAcc
          · intro x hx
            cases hx with
            | tail _ htail => exact hAcc x htail
            | head =>
              have he0 : evalHolLin val e0 ≤ 0 := hWork e0 (List.Mem.head _)
              rcases List.any_eq_true.mp hHits with ⟨d, hdIn, hdEq⟩
              have hdNe : evalHolLin val d ≠ 0 := hNeqs d hdIn
              have he0Ne : evalHolLin val e0 ≠ 0 := by
                rcases Bool.or_eq_true_iff.mp hdEq with h1 | h2
                · have : d = e0 := eq_of_beq h1; subst this; exact hdNe
                · have : d = holLinNeg e0 := eq_of_beq h2
                  subst this
                  rw [evalHolLin_neg] at hdNe
                  omega
              rw [evalHolLin_add]
              have h1Val : evalHolLin val { const := 1, terms := [] } = 1 := by
                simp [evalHolLin, evalLinTerms]
              rw [h1Val]
              omega
        · exact hAcc
  exact hFold les les hLes hLes

theorem hasConstClash_sound (val : String -> Int) (les : List HolLin)
    (hLes : ∀ e ∈ les, evalHolLin val e ≤ 0) :
    hasConstClash les = false := by
  unfold hasConstClash
  cases h : les.any (fun e => match holLinIsConst e with | some c => decide (c > 0) | none => false) with
  | false => exact h
  | true =>
    exfalso
    rcases List.any_eq_true.mp h with ⟨e, heIn, hMatch⟩
    have hLe := hLes e heIn
    cases hc : holLinIsConst e with
    | none => simp [hc] at hMatch
    | some c =>
      simp only [hc, decide_eq_true_eq] at hMatch
      have hEv := evalHolLin_isConst val hc
      omega

/-- Exact Euclidean floor/ceil bound lemma for single-variable linear constraints. -/
private theorem int_upper_bound_div {c const x : Int} (hc : c > 0) (hle : c * x + const ≤ 0) :
    x ≤ (-const) / c := by
  have h1 : c * x ≤ -const := by omega
  have h2 : (-const) = c * ((-const) / c) + (-const) % c := (ediv_emod_identity (-const) c).symm
  have hrem : (-const) % c < c := Int.emod_lt_of_pos (-const) hc
  have hrem0 : 0 ≤ (-const) % c := Int.emod_nonneg (-const) (by omega)
  have hmul : c * x < c * ((-const) / c + 1) := by
    rw [Int.mul_add, Int.mul_one]
    omega
  by_cases hle2 : x ≤ (-const) / c
  · exact hle2
  · exfalso
    have hgt : (-const) / c + 1 ≤ x := by omega
    have hmul2 : c * ((-const) / c + 1) ≤ c * x := Int.mul_le_mul_of_nonneg_left hgt (by omega)
    omega

private theorem int_lower_bound_div {d const x : Int} (hd : d > 0) (hle : (-d) * x + const ≤ 0) :
    (const + d - 1) / d ≤ x := by
  have h1 : const ≤ d * x := by
    have : (-d) * x = -(d * x) := Int.neg_mul d x
    omega
  have h2 : const + d - 1 = d * ((const + d - 1) / d) + (const + d - 1) % d :=
    (ediv_emod_identity (const + d - 1) d).symm
  have hrem0 : 0 ≤ (const + d - 1) % d := Int.emod_nonneg (const + d - 1) (by omega)
  have hmul : d * ((const + d - 1) / d) < d * (x + 1) := by
    rw [Int.mul_add, Int.mul_one]
    omega
  by_cases hle2 : (const + d - 1) / d ≤ x
  · exact hle2
  · exfalso
    have hgt : x + 1 ≤ (const + d - 1) / d := by omega
    have hmul2 : d * (x + 1) ≤ d * ((const + d - 1) / d) := Int.mul_le_mul_of_nonneg_left hgt (by omega)
    omega

/-- **Soundness of Single-Variable Interval Extraction (`getHolLinBounds`):**
    Any lower/upper bound extracted from satisfied constraints `les` truly bounds `val key`. -/
theorem getHolLinBounds_sound (val : String -> Int) (les : List HolLin) (key : String)
    (hLes : ∀ e ∈ les, evalHolLin val e ≤ 0) :
    (∀ lo, (getHolLinBounds les key).1 = some lo → lo ≤ val key) ∧
    (∀ hi, (getHolLinBounds les key).2 = some hi → val key ≤ hi) := by
  unfold getHolLinBounds
  have hFold : ∀ (work : List HolLin) (lo? hi? : Option Int),
      (∀ e ∈ work, evalHolLin val e ≤ 0) →
      (∀ lo, lo? = some lo → lo ≤ val key) →
      (∀ hi, hi? = some hi → val key ≤ hi) →
      let res := work.foldl (fun (lo?, hi?) e =>
        match e.terms with
        | [(k, c)] =>
          if k != key then (lo?, hi?)
          else if c > 0 then
            let u := (-e.const) / c
            let hi' := match hi? with | some h => some (min h u) | none => some u
            (lo?, hi')
          else if c < 0 then
            let d := -c
            let l := (e.const + d - 1) / d
            let lo' := match lo? with | some lo => some (max lo l) | none => some l
            (lo', hi?)
          else (lo?, hi?)
        | _ => (lo?, hi?)) (lo?, hi?)
      (∀ lo, res.1 = some lo → lo ≤ val key) ∧ (∀ hi, res.2 = some hi → val key ≤ hi) := by
    intro work
    induction work with
    | nil =>
      intro lo? hi? _ hLo hHi
      exact ⟨hLo, hHi⟩
    | cons e0 rest ih =>
      intro lo? hi? hWork hLo hHi
      simp only [List.foldl_cons]
      have hRest : ∀ e ∈ rest, evalHolLin val e ≤ 0 := fun e he => hWork e (List.Mem.tail _ he)
      have he0 : evalHolLin val e0 ≤ 0 := hWork e0 (List.Mem.head _)
      cases ht : e0.terms with
      | nil => exact ih lo? hi? hRest hLo hHi
      | cons kc tail =>
        cases tail with
        | cons _ _ => exact ih lo? hi? hRest hLo hHi
        | nil =>
          rcases kc with ⟨k, c⟩
          by_cases hk : k = key
          · subst hk
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hcPos : c > 0
            · simp only [hcPos, ↓reduceIte]
              have hEv : c * val k + e0.const ≤ 0 := by
                unfold evalHolLin at he0
                rw [ht] at he0
                simp only [evalLinTerms, Int.add_zero] at he0
                omega
              have hu : val k ≤ (-e0.const) / c := int_upper_bound_div hcPos hEv
              apply ih lo? _ hRest hLo
              intro hi hHiEq
              cases hi? with
              | none => simp at hHiEq; subst hHiEq; exact hu
              | some h0 =>
                simp only [Option.some.injEq] at hHiEq
                subst hHiEq
                have hh0 : val k ≤ h0 := hHi h0 rfl
                omega
            · simp only [hcPos, ↓reduceIte]
              by_cases hcNeg : c < 0
              · simp only [hcNeg, ↓reduceIte]
                have hdPos : -c > 0 := by omega
                have hEv : (-(-c)) * val k + e0.const ≤ 0 := by
                  unfold evalHolLin at he0
                  rw [ht] at he0
                  simp only [evalLinTerms, Int.add_zero] at he0
                  have : -(-c) = c := Int.neg_neg c
                  rw [this]; omega
                have hl : (e0.const + (-c) - 1) / (-c) ≤ val k := int_lower_bound_div hdPos hEv
                apply ih _ hi? hRest _ hHi
                intro lo hLoEq
                cases lo? with
                | none =>
                  simp only [Option.some.injEq] at hLoEq
                  subst hLoEq
                  exact hl
                | some l0 =>
                  simp only [Option.some.injEq] at hLoEq
                  subst hLoEq
                  have hl0 : l0 ≤ val k := hLo l0 rfl
                  omega
              · simp only [hcNeg, ↓reduceIte]
                exact ih lo? hi? hRest hLo hHi
          · have hne : (k != key) = true := bne_iff_ne.mpr hk
            simp only [hne, ↓reduceIte]
            exact ih lo? hi? hRest hLo hHi
  exact hFold les none none hLes (fun _ h => by cases h) (fun _ h => by cases h)

/-- **Exact Nonlinear Interval Multiplication Soundness:**
    For all integers `a ∈ [loA, hiA]` and `b ∈ [loB, hiB]`, the product `a * b` lies between
    the minimum and maximum of the four corner products. -/
theorem interval_mul_bounds_sound {loA hiA loB hiB a b : Int}
    (haLo : loA ≤ a) (haHi : a ≤ hiA) (hbLo : loB ≤ b) (hbHi : b ≤ hiB) :
    min (min (loA * loB) (loA * hiB)) (min (hiA * loB) (hiA * hiB)) ≤ a * b ∧
    a * b ≤ max (max (loA * loB) (loA * hiB)) (max (hiA * loB) (hiA * hiB)) := by
  have stepB (x : Int) : min (x * loB) (x * hiB) ≤ x * b ∧ x * b ≤ max (x * loB) (x * hiB) := by
    by_cases hx : 0 ≤ x
    · have h1 := Int.mul_le_mul_of_nonneg_left hbLo hx
      have h2 := Int.mul_le_mul_of_nonneg_left hbHi hx
      constructor <;> omega
    · have hxNeg : 0 ≤ -x := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left hbLo hxNeg
      have h2 := Int.mul_le_mul_of_nonneg_left hbHi hxNeg
      rw [Int.neg_mul, Int.neg_mul] at h1 h2
      constructor <;> omega
  have stepA : min (loA * b) (hiA * b) ≤ a * b ∧ a * b ≤ max (loA * b) (hiA * b) := by
    by_cases hb : 0 ≤ b
    · have h1 := Int.mul_le_mul_of_nonneg_right haLo hb
      have h2 := Int.mul_le_mul_of_nonneg_right haHi hb
      constructor <;> omega
    · have hbNeg : 0 ≤ -b := by omega
      have h1 := Int.mul_le_mul_of_nonneg_right haLo hbNeg
      have h2 := Int.mul_le_mul_of_nonneg_right haHi hbNeg
      rw [Int.mul_neg, Int.mul_neg] at h1 h2
      constructor <;> omega
  have hLoA := stepB loA
  have hHiA := stepB hiA
  constructor <;> omega

/-- **Fourier–Motzkin Variable Elimination Soundness (`fmElimVar`):**
    Every constraint produced by `fmElimVar v les` is a positive integer linear combination
    of constraints in `les` (or kept directly from `les`), hence satisfied by `val`. -/
theorem fmElimVar_sound (val : String -> Int) (v : String) (les : List HolLin)
    (hLes : ∀ e ∈ les, evalHolLin val e ≤ 0) :
    ∀ e' ∈ fmElimVar v les, evalHolLin val e' ≤ 0 := by
  unfold fmElimVar
  dsimp only
  let pos := les.filter (fun e => match e.terms.find? (·.1 == v) with | some (_, c) => decide (c > 0) | none => false)
  let neg := les.filter (fun e => match e.terms.find? (·.1 == v) with | some (_, c) => decide (c < 0) | none => false)
  let rest := les.filter (fun e => !(e.terms.any (·.1 == v)))
  have hPos : ∀ e ∈ pos, evalHolLin val e ≤ 0 := fun e he => hLes e (List.mem_filter.mp he).1
  have hNeg : ∀ e ∈ neg, evalHolLin val e ≤ 0 := fun e he => hLes e (List.mem_filter.mp he).1
  have hRest : ∀ e ∈ rest, evalHolLin val e ≤ 0 := fun e he => hLes e (List.mem_filter.mp he).1
  have hInner : ∀ (ep : HolLin) (cp : Int) (ns acc : List HolLin),
      evalHolLin val ep ≤ 0 →
      (∀ en ∈ ns, evalHolLin val en ≤ 0) →
      (∀ e ∈ acc, evalHolLin val e ≤ 0) →
      ∀ e' ∈ ns.foldl (fun acc2 en =>
        if acc2.length >= 64 then acc2
        else
          match en.terms.find? (·.1 == v) with
          | some (_, cn) =>
            if cp > 0 && cn < 0 then
              let comb := holLinAdd (holLinScale (-cn) ep) (holLinScale cp en)
              if acc2.contains comb then acc2 else comb :: acc2
            else acc2
          | none => acc2) acc, evalHolLin val e' ≤ 0 := by
    intro ep cp ns
    induction ns with
    | nil => intro acc _ _ hAcc; exact hAcc
    | cons en0 nrest ihN =>
      intro acc hEp hNs hAcc
      simp only [List.foldl_cons]
      apply ihN _ hEp (fun e he => hNs e (List.Mem.tail _ he))
      split
      · exact hAcc
      · cases en0.terms.find? (·.1 == v) with
        | none => exact hAcc
        | some p =>
          rcases p with ⟨_, cn⟩
          by_cases hSigns : (decide (cp > 0) && decide (cn < 0)) = true
          · simp only [hSigns, ↓reduceIte]
            rcases Bool.and_eq_true_iff.mp hSigns with ⟨hcpB, hcnB⟩
            have hcp : cp > 0 := decide_eq_true_eq.mp hcpB
            have hcn : cn < 0 := decide_eq_true_eq.mp hcnB
            split
            · exact hAcc
            · intro x hx
              cases hx with
              | tail _ ht => exact hAcc x ht
              | head =>
                have hEn0 : evalHolLin val en0 ≤ 0 := hNs en0 (List.Mem.head _)
                rw [evalHolLin_add, evalHolLin_scale, evalHolLin_scale]
                have h1 : (-cn) * evalHolLin val ep ≤ 0 := by
                  have := Int.mul_le_mul_of_nonneg_left hEp (by omega : 0 ≤ -cn)
                  simpa using this
                have h2 : cp * evalHolLin val en0 ≤ 0 := by
                  have := Int.mul_le_mul_of_nonneg_left hEn0 (by omega : 0 ≤ cp)
                  simpa using this
                omega
          · simp only [hSigns]
            exact hAcc
  have hOuter : ∀ (ps acc : List HolLin),
      (∀ ep ∈ ps, evalHolLin val ep ≤ 0) →
      (∀ e ∈ acc, evalHolLin val e ≤ 0) →
      ∀ e' ∈ ps.foldl (fun acc ep =>
        match ep.terms.find? (·.1 == v) with
        | some (_, cp) =>
          neg.foldl (fun acc2 en =>
            if acc2.length >= 64 then acc2
            else
              match en.terms.find? (·.1 == v) with
              | some (_, cn) =>
                if cp > 0 && cn < 0 then
                  let comb := holLinAdd (holLinScale (-cn) ep) (holLinScale cp en)
                  if acc2.contains comb then acc2 else comb :: acc2
                else acc2
              | none => acc2) acc
        | none => acc) acc, evalHolLin val e' ≤ 0 := by
    intro ps
    induction ps with
    | nil => intro acc _ hAcc; exact hAcc
    | cons ep0 prest ihP =>
      intro acc hPs hAcc
      simp only [List.foldl_cons]
      apply ihP _ (fun e he => hPs e (List.Mem.tail _ he))
      cases ep0.terms.find? (·.1 == v) with
      | none => exact hAcc
      | some p =>
        rcases p with ⟨_, cp⟩
        exact hInner ep0 cp neg acc (hPs ep0 (List.Mem.head _)) hNeg hAcc
  exact hOuter pos rest hPos hRest

/-- **Main Linear-Integer + Disequality + Fourier–Motzkin Refutation Soundness:**
    Whenever `fmLoop neqs vars les = true`, NO integer valuation `val` can satisfy all
    inequalities in `les` and all disequalities in `neqs` simultaneously! -/
theorem fmLoop_sound (val : String -> Int) (neqs : List HolLin) (vars : List String) (les : List HolLin)
    (hLes : ∀ e ∈ les, evalHolLin val e ≤ 0)
    (hNeqs : ∀ d ∈ neqs, evalHolLin val d ≠ 0) :
    fmLoop neqs vars les = false := by
  induction vars generalizing les with
  | nil =>
    unfold fmLoop
    exact hasConstClash_sound val les hLes
  | cons v vrest ih =>
    unfold fmLoop
    have hClash0 := hasConstClash_sound val les hLes
    simp only [hClash0, Bool.false_eq_true, ↓reduceIte]
    have hTight := tightenHolLin_sound val les neqs hLes hNeqs
    have hClash1 := hasConstClash_sound val (tightenHolLin les neqs) hTight
    simp only [hClash1, Bool.false_eq_true, ↓reduceIte]
    exact ih (fmElimVar v (tightenHolLin les neqs)) (fmElimVar_sound val v (tightenHolLin les neqs) hTight)

/-! ### 4. Opaque LCF Kernel Primitive Rule Invariants -/

theorem Thm.forallIntro_sideCondition {v : String} {vty : HolTy} {th thOut : Thm}
    (h : Thm.forallIntro v vty th = .ok thOut) :
    holTermWellTyped none (.forall v vty th.concl) = .ok .bool ∧
    ∃ hypFvs, checkConsistentVarTypes 1024 th.hyps = .ok hypFvs ∧
      ∀ ty, (v, ty) ∉ hypFvs := by
  unfold Thm.forallIntro at h
  simp only [bind, Except.bind] at h
  cases hTy : holTermWellTyped none (.forall v vty th.concl) with
  | error e => simp [hTy] at h
  | ok cty =>
    simp only [hTy] at h
    split at h
    · cases h
    · rename_i hEqBool
      have hc : cty = .bool := by
        cases cty <;> simp [bne, BEq.beq, HolTy.beq] at hEqBool ⊢
      subst hc
      cases hFvs : checkConsistentVarTypes 1024 th.hyps with
      | error e => simp [hFvs] at h
      | ok hypFvs =>
        simp only [hFvs] at h
        split at h
        · cases h
        · rename_i hNoV
          refine ⟨rfl, hypFvs, rfl, ?_⟩
          intro ty hMem
          apply hNoV
          exact List.any_eq_true.mpr ⟨(v, ty), hMem, beq_self_eq_true v⟩

theorem Thm.assume_ok {p : HolTerm} {th : Thm} (h : Thm.assume p = .ok th) :
    th.hyps = [p] ∧ th.concl = p ∧ holTermWellTyped none p = .ok .bool := by
  unfold Thm.assume at h
  simp only [bind, Except.bind] at h
  cases hty : holTermWellTyped none p with
  | error e => simp [hty] at h
  | ok ty =>
    simp only [hty] at h
    split at h
    · rename_i hBool
      simp only [Except.ok.injEq] at h
      subst h
      have htb : ty = .bool := by
        cases ty <;> simp [BEq.beq, HolTy.beq] at hBool ⊢
      subst htb
      exact ⟨rfl, rfl, rfl⟩
    · cases h

theorem Thm.impIntro_discharges {p : HolTerm} {th thOut : Thm}
    (h : Thm.impIntro p th = .ok thOut) :
    thOut.concl = .imp p th.concl ∧
    (∀ hp ∈ thOut.hyps, hp ∈ th.hyps ∧ alphaEq 1024 hp p = false) := by
  unfold Thm.impIntro at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp only [Except.ok.injEq] at h
        subst h
        refine ⟨rfl, ?_⟩
        intro hp hmem
        have hf := List.mem_filter.mp hmem
        exact ⟨hf.1, by simpa using hf.2⟩

/-! ### 5. Layer 1 (`core`) VC-Implies-Trap-Freedom Bridge (`HolExport` → `Int64` & `Eval`) -/

/-- Discharging `HolExport`'s `int_overflow` VC for `+` guarantees `i64Add` never traps. -/
theorem vc_int_add_no_trap {a b : Int} (hVc : i64Min ≤ a + b ∧ a + b ≤ i64Max) :
    i64Add a b = .ok (a + b) := by
  unfold i64Add checkedI64 inI64Range
  simp [hVc.1, hVc.2]

/-- Discharging `HolExport`'s `int_overflow` VC for `-` guarantees `i64Sub` never traps. -/
theorem vc_int_sub_no_trap {a b : Int} (hVc : i64Min ≤ a - b ∧ a - b ≤ i64Max) :
    i64Sub a b = .ok (a - b) := by
  unfold i64Sub checkedI64 inI64Range
  simp [hVc.1, hVc.2]

/-- Discharging `HolExport`'s `int_overflow` VC for `*` guarantees `i64Mul` never traps. -/
theorem vc_int_mul_no_trap {a b : Int} (hVc : i64Min ≤ a * b ∧ a * b ≤ i64Max) :
    i64Mul a b = .ok (a * b) := by
  unfold i64Mul checkedI64 inI64Range
  simp [hVc.1, hVc.2]

/-- Discharging `HolExport`'s `int_overflow` VC for unary `-` guarantees `i64Neg` never traps. -/
theorem vc_int_neg_no_trap {a : Int} (hVc : i64Min ≤ -a ∧ -a ≤ i64Max) :
    i64Neg a = .ok (-a) := by
  unfold i64Neg checkedI64 inI64Range
  simp [hVc.1, hVc.2]

/-- Discharging `HolExport`'s `div_by_zero` VC (`b ≠ 0 ∧ ¬(a = i64Min ∧ b = -1)`) alongside
    parameter `inI64` bounds guarantees `i64EDiv` never traps! -/
theorem vc_int_ediv_no_trap {a b : Int}
    (ha : i64Min ≤ a ∧ a ≤ i64Max) (hb : i64Min ≤ b ∧ b ≤ i64Max)
    (hNz : b ≠ 0) (hNotMin : ¬(a = i64Min ∧ b = -1)) :
    i64EDiv a b = .ok (Int.ediv a b) := by
  have ⟨hDivBounds, _⟩ := ediv_emod_in_i64_range a b ha hb hNz hNotMin
  unfold i64EDiv
  have hb0 : (b == 0) = false := beq_false_of_ne hNz
  have hmin : (a == i64Min && b == -1) = false := by
    cases h : (a == i64Min && b == -1) with
    | false => rfl
    | true =>
      exfalso
      rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
      exact hNotMin ⟨eq_of_beq h1, eq_of_beq h2⟩
  simp only [hb0, Bool.false_eq_true, ↓reduceIte, hmin, checkedI64, inI64Range]
  simp only [hDivBounds.1, hDivBounds.2]
  rfl

/-- Discharging `HolExport`'s `div_by_zero` VC alongside `inI64` bounds guarantees `i64EMod` never traps! -/
theorem vc_int_emod_no_trap {a b : Int}
    (ha : i64Min ≤ a ∧ a ≤ i64Max) (hb : i64Min ≤ b ∧ b ≤ i64Max)
    (hNz : b ≠ 0) (hNotMin : ¬(a = i64Min ∧ b = -1)) :
    i64EMod a b = .ok (Int.emod a b) := by
  have ⟨_, hModBounds⟩ := ediv_emod_in_i64_range a b ha hb hNz hNotMin
  unfold i64EMod
  have hb0 : (b == 0) = false := beq_false_of_ne hNz
  have hmin : (a == i64Min && b == -1) = false := by
    cases h : (a == i64Min && b == -1) with
    | false => rfl
    | true =>
      exfalso
      rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
      exact hNotMin ⟨eq_of_beq h1, eq_of_beq h2⟩
  simp only [hb0, Bool.false_eq_true, ↓reduceIte, hmin, checkedI64, inI64Range]
  simp only [hModBounds.1, hModBounds.2]
  rfl

/-- Discharging `HolExport`'s `byte_overflow` VC guarantees `evalBinary .byteAdd` never traps. -/
theorem vc_byte_add_no_trap {a b : Nat} (hVc : a + b ≤ 255) :
    evalBinary .byteAdd (.byte a) (.byte b) = .ok (.byte (a + b)) := by
  simp [evalBinary, hVc]

/-- Discharging `HolExport`'s `byte_overflow` VC guarantees `evalBinary .byteSub` never traps. -/
theorem vc_byte_sub_no_trap {a b : Nat} (hVc : b ≤ a) :
    evalBinary .byteSub (.byte a) (.byte b) = .ok (.byte (a - b)) := by
  simp [evalBinary, hVc]

/-- Discharging `HolExport`'s `index_bounds` VC (`0 ≤ idx ∧ idx < es.length`) guarantees
    `evalBinary .arrayGet` returns `.ok` and NEVER traps with `.indexOutOfBounds`! -/
theorem vc_array_get_no_trap {es : List Val} {idx : Int}
    (hLo : 0 ≤ idx) (hHi : idx < Int.ofNat es.length) :
    ∃ v, evalBinary .arrayGet (.array es) (.int idx) = .ok v := by
  have hHi' : idx < (es.length : Int) := hHi
  have hNatLt : idx.toNat < es.length := by omega
  have hCond : (decide (idx < 0) || decide (idx ≥ Int.ofNat es.length)) = false := by
    have h1 : ¬(idx < 0) := by omega
    have h2 : ¬(idx ≥ (es.length : Int)) := by omega
    simp [h1, h2]
  refine ⟨es[idx.toNat]'hNatLt, ?_⟩
  simp only [evalBinary, hCond, Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_eq_getElem hNatLt]

/-! ### Deep S1 Soundness Regression Proofs (`C3-S1-1`, `C3-S1-6`, `C3-S1-7`, `C3-S1-8`) -/

/-- **Discriminating Soundness Proof (`C3-S1-1`):** `Thm.adtInduction` rejects uninhabited
    `data Loop = Mk Loop` (preventing `adtInduction` + `forallElim` from deriving `[] ⊢ False`). -/
theorem adtInduction_rejects_uninhabited_loop :
    let loopDef : HolAdtDef :=
      { name := "Loop", typeParams := [], ctors := [{ name := "Mk", fieldTys := [.adt "Loop" []] }] }
    let thy : HolTheory := { adts := [loopDef], defs := [] }
    match Thm.assume (.boolLit false) with
    | .ok brThm =>
      ∃ msg, Thm.adtInduction thy "Loop" [] "x" (.boolLit false) []
        [("Mk", [("y", .adt "Loop" [])], brThm)] = .error msg
    | .error _ => False := by
  exact ⟨_, rfl⟩

/-- **Discriminating Soundness Proof (`C3-S1-1` mutual cycle):** `adtIsInhabited` rejects mutually
    uninhabited `data A = MkA B; data B = MkB A` and 0-ctor `Empty`, while accepting `MyNat = Z | S MyNat`. -/
theorem adtIsInhabited_discriminates_mutual_empty_and_nat :
    let thy : HolTheory :=
      { adts :=
          [ { name := "A", typeParams := [], ctors := [{ name := "MkA", fieldTys := [.adt "B" []] }] }
          , { name := "B", typeParams := [], ctors := [{ name := "MkB", fieldTys := [.adt "A" []] }] }
          , { name := "Empty", typeParams := [], ctors := [] }
          , { name := "MyNat", typeParams := [], ctors :=
                [ { name := "Z", fieldTys := [] }
                , { name := "S", fieldTys := [.adt "MyNat" []] } ] } ]
      , defs := [] }
    adtIsInhabited thy "A" [] = false ∧
    adtIsInhabited thy "B" [] = false ∧
    adtIsInhabited thy "Empty" [] = false ∧
    adtIsInhabited thy "MyNat" [] = true := by
  decide

/-- **Discriminating Soundness Proof (`C3-S1-6`):** `Thm.adtInduction` rejects non-Bool
    `outerHyps` (`[.intLit 42]`) even on a valid inhabited ADT. -/
theorem adtInduction_rejects_nonbool_outerHyps :
    let natDef : HolAdtDef :=
      { name := "MyNat", typeParams := []
      , ctors := [{ name := "Z", fieldTys := [] }, { name := "S", fieldTys := [.adt "MyNat" []] }] }
    let thy : HolTheory := { adts := [natDef], defs := [] }
    ∃ msg, Thm.adtInduction thy "MyNat" [] "x" (.boolLit true) [.intLit 42]
      [("Z", [], Thm.truthIntro), ("S", [("n", .adt "MyNat" [])], Thm.truthIntro)] = .error msg := by
  exact ⟨_, rfl⟩

/-- **Discriminating Fail-Closed Proof (`C3-S1-7`):** `substHolTyChecked` fails closed at fuel 0. -/
theorem substHolTyChecked_zero_fails_closed (env : List (String × HolTy)) (t : HolTy) :
    ∃ msg, substHolTyChecked 0 env t = .error msg :=
  ⟨"HOL kernel: type substitution depth exceeded", rfl⟩

/-- **Discriminating Typing Proof (`C3-S1-8`):** `holTermTyInChecked` rejects `.matchCtor` with
    extra bogus constructor arms absent from the ADT definition. -/
theorem holTermTyInChecked_rejects_extra_matchCtor_arm :
    let natDef : HolAdtDef :=
      { name := "MyNat", typeParams := []
      , ctors := [{ name := "Z", fieldTys := [] }, { name := "S", fieldTys := [.adt "MyNat" []] }] }
    let thy : HolTheory := { adts := [natDef], defs := [] }
    let badMatch : HolTerm :=
      .matchCtor (.var "n" (.adt "MyNat" [])) "MyNat"
        [ ("Z", [], .intLit 0)
        , ("S", [("k", .adt "MyNat" [])], .intLit 1)
        , ("Fake", [("z", .int)], .intLit 2) ]
        .int
    ∃ msg, holTermTyInChecked 64 (some thy) badMatch = .error msg := by
  exact ⟨_, rfl⟩

/-- **Discriminating Soundness Proof (`REG-S1A-1`):** `Thm.adtInduction` rejects a `HolTheory`
    containing duplicate ADT names where a second inhabited `Loop` entry would otherwise poison
    `inhabitedAdtNames` for a base-less first `Loop = Mk Loop` entry. -/
theorem adtInduction_rejects_duplicate_adt_name_shadowing_loop :
    let loopBad : HolAdtDef :=
      { name := "Loop", typeParams := [], ctors := [{ name := "Mk", fieldTys := [.adt "Loop" []] }] }
    let loopFake : HolAdtDef :=
      { name := "Loop", typeParams := [], ctors := [{ name := "Base", fieldTys := [] }] }
    let thy : HolTheory := { adts := [loopBad, loopFake], defs := [] }
    adtIsInhabited thy "Loop" [] = false ∧
    match Thm.assume (.boolLit false) with
    | .ok brThm =>
      ∃ msg, Thm.adtInduction thy "Loop" [] "x" (.boolLit false) []
        [("Mk", [("y", .adt "Loop" [])], brThm)] = .error msg
    | .error _ => False := by
  exact ⟨by decide, ⟨_, rfl⟩⟩

/-- **Discriminating Typing Proof (`REG-S1A-2`):** `holTermTyInChecked` rejects `.matchCtor` on
    an ADT with duplicate constructor names `[Z, Z]` paired with a bogus `"Fake"` arm. -/
theorem holTermTyInChecked_rejects_dup_adt_ctors_with_fake_arm :
    let dupDef : HolAdtDef :=
      { name := "Dup", typeParams := []
      , ctors := [{ name := "Z", fieldTys := [] }, { name := "Z", fieldTys := [] }] }
    let thy : HolTheory := { adts := [dupDef], defs := [] }
    let badMatch : HolTerm :=
      .matchCtor (.var "d" (.adt "Dup" [])) "Dup"
        [("Z", [], .intLit 0), ("Fake", [], .intLit 1)] .int
    ∃ msg, holTermTyInChecked 64 (some thy) badMatch = .error msg := by
  exact ⟨_, rfl⟩

/-! ### 6. Soundness & Fidelity Proofs for Extended HOL Kernel Rules and Core `Array` Axioms -/

private theorem mem_unionHyps {a b : List HolTerm} {h : HolTerm}
    (hm : h ∈ unionHyps a b) : h ∈ a ∨ h ∈ b := by
  unfold unionHyps at hm
  induction b generalizing a with
  | nil => exact Or.inl hm
  | cons x xs ih =>
    simp only [List.foldl_cons] at hm
    rcases ih hm with hAcc | hXs
    · split at hAcc
      · exact Or.inl hAcc
      · rcases List.mem_append.mp hAcc with hA | hEq
        · exact Or.inl hA
        · exact Or.inr (by rw [List.mem_singleton.mp hEq]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem x hXs)

/-- `Thm.disjElim` discharges `p` from `thL.hyps`, discharges `q` from `thR.hyps`, and
    preserves `thL.concl` when `thOr.concl = .or p q`. -/
theorem Thm.disjElim_discharges {p q : HolTerm} {thOr thL thR thOut : Thm}
    (hOr : thOr.concl = .or p q)
    (hOk : Thm.disjElim thOr thL thR = .ok thOut) :
    thOut.concl = thL.concl ∧
    (∀ h ∈ thOut.hyps,
      h ∈ thOr.hyps ∨
      (h ∈ thL.hyps ∧ alphaEq 1024 h p = false) ∨
      (h ∈ thR.hyps ∧ alphaEq 1024 h q = false)) := by
  unfold Thm.disjElim at hOk
  rw [hOr] at hOk
  simp only [bind, Except.bind] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · simp only [Except.ok.injEq] at hOk
        subst hOk
        refine ⟨rfl, ?_⟩
        intro h hMem
        rcases mem_unionHyps hMem with h1 | h2
        · exact Or.inl h1
        · rcases mem_unionHyps h2 with hL | hR
          · unfold removeHyp at hL
            have hf := List.mem_filter.mp hL
            exact Or.inr (Or.inl ⟨hf.1, by simpa using hf.2⟩)
          · unfold removeHyp at hR
            have hf := List.mem_filter.mp hR
            exact Or.inr (Or.inr ⟨hf.1, by simpa using hf.2⟩)

/-- **Discriminating Soundness Proof:** `Thm.existsElim` REJECTS eigenvariable escape into the
    conclusion (`v ∈ FV(G)`), blocking the classic unsound deduction `∃ x. x = 0 ⊢ v = 0`. -/
theorem Thm.existsElim_rejects_escape :
    let exF : HolTerm := .exists "x" .int (.eq (.var "x" .int) (.intLit 0))
    let bodyF : HolTerm := .eq (.var "v" .int) (.intLit 0)
    match Thm.assume exF, Thm.assume bodyF with
    | .ok thEx, .ok thBody =>
      ∃ msg, Thm.existsElim "v" .int thEx thBody = .error msg
    | _, _ => False := by
  exact ⟨_, rfl⟩

/-- **Discriminating Soundness Proof:** `Thm.funExt` REJECTS `∀ x. (f x) x = (g x) x` where
    bound variable `x` occurs free in the applied function position. -/
theorem Thm.funExt_rejects_free_var :
    let fTy : HolTy := .arrow .int (.arrow .int .int)
    let x := HolTerm.var "x" .int
    let fx := HolTerm.app (.var "f" fTy) x
    let gx := HolTerm.app (.var "g" fTy) x
    let badGoal := HolTerm.forall "x" .int (.eq (.app fx x) (.app gx x))
    match Thm.assume badGoal with
    | .ok th => ∃ msg, Thm.funExt th = .error msg
    | .error _ => False := by
  exact ⟨_, rfl⟩

/-- `Thm.propExt` produces `P = Q` from matching bidirectional implications `P -> Q` and `Q -> P`. -/
theorem Thm.propExt_concl {p1 q1 q2 p2 : HolTerm} {thFwd thBwd thOut : Thm}
    (h1 : thFwd.concl = .imp p1 q1) (h2 : thBwd.concl = .imp q2 p2)
    (hOk : Thm.propExt thFwd thBwd = .ok thOut) :
    thOut.concl = .eq p1 q1 := by
  unfold Thm.propExt at hOk
  rw [h1, h2] at hOk
  simp only [bind, Except.bind] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · simp only [Except.ok.injEq] at hOk
            subst hOk
            rfl

/-- Fail-closed depth-0 guarantee for `substTermTyChecked` and duplicate-tvar rejection in `Thm.typeInst`. -/
theorem substTermTyChecked_zero_fails_closed (env : List (String × HolTy)) (t : HolTerm) :
    ∃ msg, substTermTyChecked 0 env t = .error msg :=
  ⟨_, rfl⟩

theorem Thm.typeInst_rejects_dup_tvar :
    ∃ msg, Thm.typeInst [("a", .int), ("a", .bool)] Thm.truthIntro = .error msg :=
  ⟨_, rfl⟩

/-- **Discriminating Soundness Proof:** `Thm.intInduction` REJECTS an induction variable occurring
    free in the `base` bound (`induct_int n >= n`) and REJECTS undischarged extra hypotheses. -/
theorem Thm.intInduction_rejects_var_in_base :
    ∃ msg, Thm.intInduction "n" (.var "n" .int) (.boolLit true) [] Thm.truthIntro = .error msg :=
  ⟨_, rfl⟩

theorem Thm.intInduction_rejects_undischarged_hyp :
    match Thm.assume (.eq (.var "n" .int) (.intLit 7)) with
    | .ok thBad =>
      ∃ msg, Thm.intInduction "n" (.intLit 0) (.eq (.var "n" .int) (.intLit 7)) [] thBad = .error msg
    | .error _ => False := by
  exact ⟨_, rfl⟩

/-- **Discriminating Soundness Proof:** `Thm.ctorDistinct` rejects identical constructors. -/
theorem Thm.ctorDistinct_rejects_same_ctor :
    let colorDef : HolAdtDef :=
      { name := "Color", typeParams := []
      , ctors := [{ name := "Red", fieldTys := [] }, { name := "Blue", fieldTys := [] }] }
    let thy : HolTheory := { adts := [colorDef], defs := [] }
    let red := HolTerm.ctorApp "Color" "Red" [] (.adt "Color" [])
    ∃ msg, Thm.ctorDistinct thy red red = .error msg :=
  ⟨_, rfl⟩

private theorem evalArrayGet_inBounds {es : List Val} {i : Int}
    (hLo : 0 ≤ i) (hHi : i < (es.length : Int)) :
    evalBinary .arrayGet (.array es) (.int i) = .ok (es[i.toNat]'(by omega)) := by
  have hNat : i.toNat < es.length := by omega
  have hCond : (decide (i < 0) || decide (i ≥ Int.ofNat es.length)) = false := by
    change (decide (i < 0) || decide (i ≥ (es.length : Int))) = false
    have h1 : ¬(i < 0) := by omega
    have h2 : ¬(i ≥ (es.length : Int)) := by omega
    simp [h1, h2]
  simp only [evalBinary, hCond, Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_eq_getElem hNat]

/-- **Array Axiom Fidelity (`Thm.arrLenSet` / `Thm.arrGetSet` ↔ `Xylem.Core.Eval`):**
    Updating a valid index preserves array length and reads back `v` at `j = idx` and the
    original element at `j ≠ idx`. -/
theorem arrSet_matches_eval {es : List Val} {idx j : Int} {v : Val}
    (hIdxLo : 0 ≤ idx) (hIdxHi : idx < (es.length : Int))
    (hJLo : 0 ≤ j) (hJHi : j < (es.length : Int)) :
    (es.set idx.toNat v).length = es.length ∧
    evalBinary .arrayGet (.array (es.set idx.toNat v)) (.int j) =
      if j = idx then .ok v else evalBinary .arrayGet (.array es) (.int j) := by
  have hLen : (es.set idx.toNat v).length = es.length := List.length_set
  refine ⟨hLen, ?_⟩
  have hJHiSet : j < ((es.set idx.toNat v).length : Int) := by rw [hLen]; exact hJHi
  rw [evalArrayGet_inBounds hJLo hJHiSet, evalArrayGet_inBounds hJLo hJHi]
  by_cases hEq : j = idx
  · subst hEq
    simp only [↓reduceIte, List.getElem_set_self]
  · have hNeNat : idx.toNat ≠ j.toNat := by omega
    simp only [hEq, ↓reduceIte, List.getElem_set_ne hNeNat]

/-- **Array Axiom Fidelity (`Thm.arrLenPush` / `Thm.arrGetPush` ↔ `Xylem.Core.Eval`):**
    Appending `v` increases length by 1 and reads back `v` at `j = len` and `es[j]` for `j < len`. -/
theorem arrPush_matches_eval {es : List Val} {j : Int} {v : Val}
    (hJLo : 0 ≤ j) (hJHi : j < (es.length : Int) + 1) :
    (es ++ [v]).length = es.length + 1 ∧
    evalBinary .arrayGet (.array (es ++ [v])) (.int j) =
      if j = (es.length : Int) then .ok v else evalBinary .arrayGet (.array es) (.int j) := by
  have hLen : (es ++ [v]).length = es.length + 1 := by simp
  refine ⟨hLen, ?_⟩
  have hJHiPush : j < ((es ++ [v]).length : Int) := by rw [hLen]; omega
  rw [evalArrayGet_inBounds hJLo hJHiPush]
  by_cases hEq : j = (es.length : Int)
  · subst hEq
    have hToNat : ((es.length : Int)).toNat = es.length := by omega
    simp [hToNat]
  · have hJHiOld : j < (es.length : Int) := by omega
    have hJNat : j.toNat < es.length := by omega
    rw [evalArrayGet_inBounds hJLo hJHiOld]
    simp only [hEq, ↓reduceIte, List.getElem_append_left hJNat]

/-- **Array Axiom Fidelity (`Thm.arrLenReplicate` / `Thm.arrGetReplicate` ↔ `Xylem.Core.Eval`):** -/
theorem arrReplicate_matches_eval {n j : Int} {v : Val}
    (hNLo : 0 ≤ n) (hJLo : 0 ≤ j) (hJHi : j < n) :
    (List.replicate n.toNat v).length = n.toNat ∧
    evalBinary .arrayGet (.array (List.replicate n.toNat v)) (.int j) = .ok v := by
  have hLen : (List.replicate n.toNat v).length = n.toNat := List.length_replicate
  refine ⟨hLen, ?_⟩
  have hJHiRep : j < ((List.replicate n.toNat v).length : Int) := by rw [hLen]; omega
  rw [evalArrayGet_inBounds hJLo hJHiRep]
  simp [List.getElem_replicate]

/-- **Array Axiom Fidelity (`Thm.arrLenSwap` / `Thm.arrGetSwap` ↔ `Xylem.Core.Eval`):**
    Swapping valid indices `i` and `j` preserves length and matches `Thm.arrGetSwap`'s exact
    nested `if k = i then a[j] else if k = j then a[i] else a[k]` law. -/
theorem arrSwap_matches_eval {es : List Val} {i j k : Int}
    (hILo : 0 ≤ i) (hIHi : i < (es.length : Int))
    (hJLo : 0 ≤ j) (hJHi : j < (es.length : Int))
    (hKLo : 0 ≤ k) (hKHi : k < (es.length : Int)) :
    let iN : Nat := i.toNat
    let jN : Nat := j.toNat
    have hi : iN < es.length := by omega
    have hj : jN < es.length := by omega
    let swapped := (es.set iN (es[jN]'hj)).set jN (es[iN]'hi)
    swapped.length = es.length ∧
    evalBinary .arrayGet (.array swapped) (.int k) =
      if k = i then evalBinary .arrayGet (.array es) (.int j)
      else if k = j then evalBinary .arrayGet (.array es) (.int i)
      else evalBinary .arrayGet (.array es) (.int k) := by
  intro iN jN hi hj swapped
  have hLen : swapped.length = es.length := by simp [swapped]
  refine ⟨hLen, ?_⟩
  have hKHiSw : k < (swapped.length : Int) := by rw [hLen]; exact hKHi
  rw [evalArrayGet_inBounds hKLo hKHiSw, evalArrayGet_inBounds hJLo hJHi,
      evalArrayGet_inBounds hILo hIHi, evalArrayGet_inBounds hKLo hKHi]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    by_cases hij : iN = jN
    · have hkEqJ : k.toNat = jN := hij
      simp only [swapped, hkEqJ, List.getElem_set_self]
      congr 1
      simp [hij, jN]
    · have hNe : jN ≠ k.toNat := fun h => hij h.symm
      have hkEqI : k.toNat = iN := rfl
      simp only [swapped, List.getElem_set_ne hNe]
      simp only [hkEqI, List.getElem_set_self]
      rfl
  · by_cases hkj : k = j
    · subst hkj
      simp only [hki, ↓reduceIte]
      have hkEqJ : k.toNat = jN := rfl
      simp only [swapped, hkEqJ, List.getElem_set_self]
      rfl
    · simp only [hki, hkj, ↓reduceIte]
      have hNeJ : jN ≠ k.toNat := by omega
      have hNeI : iN ≠ k.toNat := by omega
      simp only [swapped, List.getElem_set_ne hNeJ, List.getElem_set_ne hNeI]

end Xylem.Core
