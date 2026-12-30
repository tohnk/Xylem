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
  `i64EDiv`, `i64EMod`, `byteAdd`, `byteSub`, `arrayGet`, and the `Int32`, `UInt32`, and `UInt64` operators.
- **Fixed-width integers:** `fixedInt_model` gives the integers from `lo` to `hi` as a model of the kernel's
  facts about them.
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
  | false => rfl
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

/-- `Thm.defUnfold` only unfolds definitions whose signature determines every type in their body and
    precondition, so `Thm.typeInst` cannot turn one definition into two contradictory equations. -/
theorem Thm.defUnfold_types_determined {thy : HolTheory} {fnName : String} {args : List HolTerm} {th : Thm}
    (h : Thm.defUnfold thy fnName args = .ok th) :
    ∃ defn sigVars, thy.findDef fnName = some defn ∧
      holTyVars? 64 (.tuple (defn.retTy :: defn.params.map Prod.snd)) = some sigVars ∧
      termTyVarsWithin sigVars 1024 defn.body = true ∧
      defn.precond?.all (termTyVarsWithin sigVars 1024) = true := by
  unfold Thm.defUnfold at h
  cases hDef : thy.findDef fnName with
  | none => simp [hDef] at h
  | some defn =>
    simp only [hDef, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases hVars : holTyVars? 64 (.tuple (defn.retTy :: defn.params.map Prod.snd)) with
    | none => simp [hVars] at h
    | some sigVars =>
      simp only [hVars] at h
      split at h
      · cases h
      · rename_i hOk
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hOk
        exact ⟨defn, sigVars, rfl, hVars, hOk.1, hOk.2⟩

/-- `Thm.forallIntro` adds no hypotheses. -/
theorem Thm.forallIntro_hyps {v : String} {vty : HolTy} {th thOut : Thm}
    (h : Thm.forallIntro v vty th = .ok thOut) : thOut.hyps = th.hyps := by
  unfold Thm.forallIntro at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (injection h with h; subst h; rfl)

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

/-- `ofInt` in the model behind `HolFixedInt`: any fixed value will do for an `n` that does not fit. -/
def fixedOfIntModel (f : HolFixedInt) (n : Int) : Int := if f.lo ≤ n ∧ n ≤ f.hi then n else f.lo

/-- The facts the kernel has about a fixed-width integer type hold for the integers from `lo` to `hi`:
    values are in range (`holAtomBounds?`), `Thm.fixedToIntOfInt`, and `Thm.fixedOfIntToInt`. -/
theorem fixedInt_model {ty : HolTy} {f : HolFixedInt} (hf : holFixedInt? ty = some f) :
    (∀ n, f.lo ≤ fixedOfIntModel f n ∧ fixedOfIntModel f n ≤ f.hi) ∧
    (∀ n, f.lo ≤ n → n ≤ f.hi → fixedOfIntModel f n = n) := by
  have hLe : f.lo ≤ f.hi := by
    unfold holFixedInt? at hf
    split at hf <;> cases hf <;> decide
  refine ⟨fun n => ?_, fun n h1 h2 => by simp [fixedOfIntModel, h1, h2]⟩
  unfold fixedOfIntModel
  split
  · assumption
  · exact ⟨Int.le_refl _, hLe⟩

/-- The trap condition for `+`, `-`, and `*` on `Int32` implies that they return the exact result. -/
theorem vc_int32_arith_no_trap {a b : Int} :
    (i32Min ≤ a + b ∧ a + b ≤ i32Max → evalBinary (.fixedAdd .i32) (.int32 a) (.int32 b) = .ok (.int32 (a + b))) ∧
    (i32Min ≤ a - b ∧ a - b ≤ i32Max → evalBinary (.fixedSub .i32) (.int32 a) (.int32 b) = .ok (.int32 (a - b))) ∧
    (i32Min ≤ a * b ∧ a * b ≤ i32Max → evalBinary (.fixedMul .i32) (.int32 a) (.int32 b) = .ok (.int32 (a * b))) ∧
    (i32Min ≤ -a ∧ -a ≤ i32Max → evalUnary .int32Neg (.int32 a) .int32 = .ok (.int32 (-a))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [evalBinary, evalUnary, i32Add, i32Sub, i32Mul, i32Neg, checkedI32, inI32Range, liftInt32Result, h]

/-- The trap condition for `/` and `%` on `Int32` implies that they return the exact result. -/
theorem vc_int32_div_no_trap {a b : Int} (ha : i32Min ≤ a ∧ a ≤ i32Max) (hb : i32Min ≤ b ∧ b ≤ i32Max)
    (hNz : b ≠ 0) (hNotMin : ¬(a = i32Min ∧ b = -1)) :
    evalBinary (.fixedDiv .i32) (.int32 a) (.int32 b) = .ok (.int32 (a / b)) ∧
    evalBinary (.fixedMod .i32) (.int32 a) (.int32 b) = .ok (.int32 (a % b)) := by
  simp [evalBinary, i32EDiv_ok_of_inRange a b ha hb hNz hNotMin, i32EMod_ok_of_inRange a b ha hb hNz hNotMin, liftInt32Result]

/-- The trap conditions on `UInt32` and `UInt64` imply that the operations return the exact result. -/
theorem vc_unsigned_no_trap {a b : Nat} :
    ((a : Int) + b ≤ Int.ofNat u32Max → evalBinary (.fixedAdd .u32) (.uint32 a) (.uint32 b) = .ok (.uint32 (a + b))) ∧
    (0 ≤ (a : Int) - b → evalBinary (.fixedSub .u32) (.uint32 a) (.uint32 b) = .ok (.uint32 (a - b)) ∧ ((a - b : Nat) : Int) = a - b) ∧
    ((a : Int) * b ≤ Int.ofNat u32Max → evalBinary (.fixedMul .u32) (.uint32 a) (.uint32 b) = .ok (.uint32 (a * b))) ∧
    ((b : Int) ≠ 0 → evalBinary (.fixedDiv .u32) (.uint32 a) (.uint32 b) = .ok (.uint32 (a / b)) ∧
      evalBinary (.fixedMod .u32) (.uint32 a) (.uint32 b) = .ok (.uint32 (a % b))) ∧
    ((a : Int) + b ≤ Int.ofNat u64Max → evalBinary (.fixedAdd .u64) (.uint64 a) (.uint64 b) = .ok (.uint64 (a + b))) ∧
    (0 ≤ (a : Int) - b → evalBinary (.fixedSub .u64) (.uint64 a) (.uint64 b) = .ok (.uint64 (a - b))) ∧
    ((a : Int) * b ≤ Int.ofNat u64Max → evalBinary (.fixedMul .u64) (.uint64 a) (.uint64 b) = .ok (.uint64 (a * b))) ∧
    ((b : Int) ≠ 0 → evalBinary (.fixedDiv .u64) (.uint64 a) (.uint64 b) = .ok (.uint64 (a / b)) ∧
      evalBinary (.fixedMod .u64) (.uint64 a) (.uint64 b) = .ok (.uint64 (a % b))) := by
  have cast : ∀ {m n : Nat}, (m : Int) ≤ Int.ofNat n → m ≤ n := fun h => Int.ofNat_le.mp h
  refine ⟨fun h => ?_, fun h => ⟨?_, by omega⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h : a + b ≤ u32Max := cast (by simpa using h)
    simp [evalBinary, h]
  · have h : b ≤ a := by omega
    simp [evalBinary, h]
  · have h : a * b ≤ u32Max := cast (by simpa using h)
    simp [evalBinary, h]
  · have h : b ≠ 0 := by omega
    simp [evalBinary, h]
  · have h : a + b ≤ u64Max := cast (by simpa using h)
    simp [evalBinary, h]
  · have h : b ≤ a := by omega
    simp [evalBinary, h]
  · have h : a * b ≤ u64Max := cast (by simpa using h)
    simp [evalBinary, h]
  · have h : b ≠ 0 := by omega
    simp [evalBinary, h]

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

/-! ### 7. General Injectivity of `holTyKeyChecked` & `holTermKeyChecked` (Prefix-Free Left-Inverse Parser) -/

private theorem toString_string_eq (s : String) : toString s = s := rfl

private theorem toList_intercalate_singleton (s : String) :
    (String.intercalate "," [s]).toList = s.toList := by
  simp

private theorem toList_intercalate_cons_cons (a b : String) (rest : List String) :
    (String.intercalate "," (a :: b :: rest)).toList =
      a.toList ++ ',' :: (String.intercalate "," (b :: rest)).toList := by
  simp [List.intercalate]

private def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def parseNatPrefixGo (acc : Nat) : List Char -> Nat × List Char
  | c :: rest =>
    if isAsciiDigit c then
      parseNatPrefixGo (acc * 10 + (c.toNat - '0'.toNat)) rest
    else (acc, c :: rest)
  | [] => (acc, [])

private theorem digitChar_parse (d : Nat) (hd : d < 10) :
    isAsciiDigit (Nat.digitChar d) = true ∧ (Nat.digitChar d).toNat - '0'.toNat = d := by
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | _ + 10 => omega

private theorem parseNatPrefixGo_toDigitsCore (fuel n : Nat) (ds : List Char) (hLt : n < fuel) :
    parseNatPrefixGo 0 (Nat.toDigitsCore 10 fuel n ds) = parseNatPrefixGo n ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ fuel' ih =>
    unfold Nat.toDigitsCore
    dsimp only
    have hMod : n % 10 < 10 := Nat.mod_lt n (by decide)
    have ⟨hDig, hVal⟩ := digitChar_parse (n % 10) hMod
    split
    · rename_i hDiv0
      simp only [parseNatPrefixGo, hDig, ↓reduceIte, hVal, Nat.zero_mul, Nat.zero_add]
      have hEq : n % 10 = n := by omega
      rw [hEq]
    · rename_i hDivNe
      have hSub : n / 10 < fuel' := by omega
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) hSub]
      simp only [parseNatPrefixGo, hDig, ↓reduceIte, hVal]
      have hEq : n / 10 * 10 + n % 10 = n := by omega
      rw [hEq]

private theorem parseNatPrefix_toString (n : Nat) (sep : Char) (rest : List Char)
    (hSep : isAsciiDigit sep = false) :
    parseNatPrefixGo 0 ((toString n).toList ++ sep :: rest) = (n, sep :: rest) := by
  have hStr : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    change (Nat.repr n).toList = _
    unfold Nat.repr Nat.toDigits
    simp [String.toList_ofList]
  have hApp : Nat.toDigitsCore 10 (n + 1) n [] ++ sep :: rest =
              Nat.toDigitsCore 10 (n + 1) n (sep :: rest) := by
    have hGen : ∀ (f m : Nat) (acc tail : List Char),
        Nat.toDigitsCore 10 f m acc ++ tail = Nat.toDigitsCore 10 f m (acc ++ tail) := by
      intro f
      induction f with
      | zero => intro m acc tail; rfl
      | succ f' ih =>
        intro m acc tail
        unfold Nat.toDigitsCore
        dsimp only
        split
        · rfl
        · exact ih (m / 10) (Nat.digitChar (m % 10) :: acc) tail
    simpa using hGen (n + 1) n [] (sep :: rest)
  rw [hStr, hApp, parseNatPrefixGo_toDigitsCore (n + 1) n (sep :: rest) (Nat.lt_succ_self n)]
  simp [parseNatPrefixGo, hSep]

private def parseEncStr (cs : List Char) : Option (String × List Char) :=
  let (len, rem) := parseNatPrefixGo 0 cs
  match rem with
  | ':' :: tail =>
    if tail.length >= len then
      some (String.ofList (tail.take len), tail.drop len)
    else none
  | _ => none

private theorem parseEncStr_roundtrip (s : String) (rest : List Char) :
    parseEncStr ((encStr s).toList ++ rest) = some (s, rest) := by
  have hEnc : (encStr s).toList ++ rest = (toString s.length).toList ++ ':' :: (s.toList ++ rest) := by
    unfold encStr
    simp [toString_string_eq, String.toList_append, List.append_assoc]
  unfold parseEncStr
  rw [hEnc, parseNatPrefix_toString s.length ':' (s.toList ++ rest) (by decide)]
  dsimp only
  have hLen : s.length = s.toList.length := by rw [String.length_toList]
  have hTake : (s.toList ++ rest).take s.length = s.toList := by
    rw [hLen]; exact List.take_left
  have hDrop : (s.toList ++ rest).drop s.length = rest := by
    rw [hLen]; exact List.drop_left
  simp only
  rw [hTake, hDrop]
  simp [hLen]

private def parseIntPrefix (cs : List Char) : Option (Int × List Char) :=
  match cs with
  | '-' :: tail =>
    let (k, rem) := parseNatPrefixGo 0 tail
    some (-(Int.ofNat k), rem)
  | _ =>
    let (k, rem) := parseNatPrefixGo 0 cs
    some (Int.ofNat k, rem)

private theorem parseIntPrefix_toString (n : Int) (rest : List Char) :
    parseIntPrefix ((toString n).toList ++ ')' :: rest) = some (n, ')' :: rest) := by
  cases n with
  | ofNat k =>
    have hStr : (toString (Int.ofNat k)).toList = (toString k).toList := by
      change (Int.repr (Int.ofNat k)).toList = (Nat.repr k).toList
      rfl
    have hNotDash : ∀ (c : Char) (cs : List Char), (toString k).toList = c :: cs -> c ≠ '-' := by
      intro c cs hEq
      have hDig : isAsciiDigit c = true := by
        have hGen : ∀ (f m : Nat) (acc : List Char),
            (∀ x ∈ acc, isAsciiDigit x = true) ->
            ∀ x ∈ Nat.toDigitsCore 10 f m acc, isAsciiDigit x = true := by
          intro f; induction f with
          | zero => intro _ _ hAcc; exact hAcc
          | succ f' ih =>
            intro m acc hAcc
            unfold Nat.toDigitsCore; dsimp only
            have hD := (digitChar_parse (m % 10) (Nat.mod_lt m (by decide))).1
            split
            · intro x hx; cases hx with | head => exact hD | tail _ ht => exact hAcc x ht
            · exact ih (m / 10) (Nat.digitChar (m % 10) :: acc)
                (fun x hx => by cases hx with | head => exact hD | tail _ ht => exact hAcc x ht)
        have hAll := hGen (k + 1) k [] (fun _ h => by cases h)
        have hMem : c ∈ Nat.toDigitsCore 10 (k + 1) k [] := by
          have : (toString k).toList = Nat.toDigitsCore 10 (k + 1) k [] := by
            change (Nat.repr k).toList = _; unfold Nat.repr Nat.toDigits; simp [String.toList_ofList]
          rw [← this, hEq]; exact List.mem_cons_self
        exact hAll c hMem
      intro hC; subst hC; simp [isAsciiDigit] at hDig
    rw [hStr]
    cases hList : (toString k).toList with
    | nil =>
      have hNe : (toString k).toList ≠ [] := by
        have h1 : (toString k).toList = Nat.toDigitsCore 10 (k + 1) k [] := by
          change (Nat.repr k).toList = _; unfold Nat.repr Nat.toDigits; simp [String.toList_ofList]
        rw [h1]
        have hGen : ∀ (f m : Nat) (acc : List Char), f > 0 -> Nat.toDigitsCore 10 f m acc ≠ [] := by
          intro f; induction f with
          | zero => intro _ _ h; omega
          | succ f' ih =>
            intro m acc _
            unfold Nat.toDigitsCore; dsimp only
            split
            · simp
            · cases f' with
              | zero => simp [Nat.toDigitsCore]
              | succ f'' => exact ih (m / 10) _ (Nat.succ_pos _)
        exact hGen (k + 1) k [] (Nat.succ_pos k)
      exact absurd hList hNe
    | cons c cs =>
      have hNd := hNotDash c cs hList
      have hRes : parseNatPrefixGo 0 (c :: (cs ++ ')' :: rest)) = (k, ')' :: rest) := by
        have h0 := parseNatPrefix_toString k ')' rest (by decide)
        rw [hList] at h0
        simpa [List.cons_append] using h0
      unfold parseIntPrefix
      simp only [List.cons_append]
      split
      · rename_i tail hEq; injection hEq with h1 _; exact absurd h1 hNd
      · rw [hRes]
  | negSucc k =>
    have hStr : (toString (Int.negSucc k)).toList = '-' :: (toString (k + 1)).toList := by
      change ("-" ++ Nat.repr (k + 1)).toList = '-' :: (Nat.repr (k + 1)).toList
      simp [String.toList_append]
    rw [hStr]
    simp only [List.cons_append, parseIntPrefix, parseNatPrefix_toString (k + 1) ')' rest (by decide)]
    rfl

private def parseCommaSep {α : Type} (parseOne : List Char -> Option (α × List Char)) :
    Nat -> List Char -> Option (List α × List Char)
  | 0, rem => some ([], rem)
  | 1, rem =>
    match parseOne rem with
    | some (x, r1) => some ([x], r1)
    | none => none
  | cnt' + 2, rem =>
    match parseOne rem with
    | some (x, ',' :: r1) =>
      match parseCommaSep parseOne (cnt' + 1) r1 with
      | some (xs, r2) => some (x :: xs, r2)
      | none => none
    | _ => none

private theorem parseCommaSep_roundtrip {α β : Type}
    (enc : α -> Except String String) (f : α -> β)
    (parseOne : List Char -> Option (β × List Char))
    (hOne : ∀ a k tail, enc a = .ok k -> parseOne (k.toList ++ tail) = some (f a, tail))
    (xs : List α) (ks : List String) (tail : List Char)
    (hMap : xs.mapM enc = .ok ks) :
    parseCommaSep parseOne xs.length ((String.intercalate "," ks).toList ++ tail) =
      some (xs.map f, tail) := by
  induction xs generalizing ks tail with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hMap
    subst hMap; rfl
  | cons x0 xrest ih =>
    simp only [List.mapM_cons, bind, Except.bind] at hMap
    cases h0 : enc x0 with
    | error _ => simp [h0] at hMap
    | ok k0 =>
      simp only [h0] at hMap
      cases hR : xrest.mapM enc with
      | error _ => simp [hR] at hMap
      | ok krest =>
        simp only [hR, pure, Except.pure, Except.ok.injEq] at hMap
        subst hMap
        cases xrest with
        | nil =>
          simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hR
          subst hR
          rw [toList_intercalate_singleton]
          simp only [List.length_cons, List.length_nil, parseCommaSep, List.map_cons, List.map_nil]
          rw [hOne x0 k0 tail h0]
        | cons x1 xtail =>
          cases krest with
          | nil =>
            simp only [List.mapM_cons, bind, Except.bind] at hR
            split at hR
            · cases hR
            · split at hR <;> simp [pure, Except.pure] at hR
          | cons k1 ktail =>
            rw [toList_intercalate_cons_cons, List.append_assoc, List.cons_append]
            simp only [List.length_cons, parseCommaSep, List.map_cons]
            rw [hOne x0 k0 (',' :: ((String.intercalate "," (k1 :: ktail)).toList ++ tail)) h0]
            simp only
            have hSub := ih (k1 :: ktail) tail hR
            simp only [List.length_cons] at hSub
            rw [hSub]; rfl

private def parseHolTyKey (fuel : Nat) (cs : List Char) : Option (HolTy × List Char) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match cs with
    | 'B' :: r => some (.bool, r)
    | 'I' :: r => some (.int, r)
    | 'Y' :: r => some (.byte, r)
    | 'F' :: r => some (.float, r)
    | 'C' :: r => some (.char, r)
    | 'S' :: r => some (.string, r)
    | 'U' :: r => some (.unit, r)
    | 'A' :: '(' :: r =>
      match parseHolTyKey fuel' r with
      | some (e, ')' :: r2) => some (.array e, r2)
      | _ => none
    | 'R' :: '(' :: r =>
      match parseHolTyKey fuel' r with
      | some (e, ')' :: r2) => some (.arena e, r2)
      | _ => none
    | 'W' :: '(' :: r =>
      match parseHolTyKey fuel' r with
      | some (d, ',' :: r1) =>
        match parseHolTyKey fuel' r1 with
        | some (c, ')' :: r2) => some (.arrow d c, r2)
        | _ => none
      | _ => none
    | 'V' :: '(' :: r =>
      match parseEncStr r with
      | some (n, ')' :: r2) => some (.tvar n, r2)
      | _ => none
    | 'T' :: r =>
      let (cnt, r1) := parseNatPrefixGo 0 r
      match r1 with
      | '(' :: r2 =>
        match parseCommaSep (parseHolTyKey fuel') cnt r2 with
        | some (es, ')' :: r3) => some (.tuple es, r3)
        | _ => none
      | _ => none
    | 'D' :: '(' :: r =>
      match parseEncStr r with
      | some (n, ',' :: r1) =>
        let (cnt, r2) := parseNatPrefixGo 0 r1
        match r2 with
        | ',' :: r3 =>
          match parseCommaSep (parseHolTyKey fuel') cnt r3 with
          | some (args, ')' :: r4) => some (.adt n args, r4)
          | _ => none
        | _ => none
      | _ => none
    | _ => none

private theorem parseHolTyKey_roundtrip (fuel : Nat) (t : HolTy) (k : String) (rest : List Char)
    (hOk : holTyKeyChecked fuel t = .ok k) :
    ∀ F, fuel ≤ F -> parseHolTyKey F (k.toList ++ rest) = some (t, rest) := by
  induction fuel generalizing t k rest with
  | zero => simp [holTyKeyChecked] at hOk
  | succ fuel' ih =>
    intro F hLe
    obtain ⟨F', rfl⟩ := Nat.exists_eq_add_of_le hLe
    have hF' : fuel' ≤ fuel' + F' := Nat.le_add_right fuel' F'
    have hFSucc : fuel' + 1 + F' = (fuel' + F') + 1 := by omega
    rw [hFSucc]
    cases t with
    | bool | int | byte | float | char | string | unit =>
      simp only [holTyKeyChecked, Except.ok.injEq] at hOk
      subst hOk; rfl
    | array e =>
      simp only [holTyKeyChecked, bind, Except.bind] at hOk
      cases he : holTyKeyChecked fuel' e with
      | error _ => simp [he] at hOk
      | ok ke =>
        simp only [he, Except.ok.injEq] at hOk; subst hOk
        have hStr : (s!"A({ke})").toList ++ rest = 'A' :: '(' :: (ke.toList ++ ')' :: rest) := by
          simp [toString_string_eq, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseHolTyKey]
        rw [ih e ke (')' :: rest) he (fuel' + F') hF']
        rfl
    | arena e =>
      simp only [holTyKeyChecked, bind, Except.bind] at hOk
      cases he : holTyKeyChecked fuel' e with
      | error _ => simp [he] at hOk
      | ok ke =>
        simp only [he, Except.ok.injEq] at hOk; subst hOk
        have hStr : (s!"R({ke})").toList ++ rest = 'R' :: '(' :: (ke.toList ++ ')' :: rest) := by
          simp [toString_string_eq, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseHolTyKey]
        rw [ih e ke (')' :: rest) he (fuel' + F') hF']
        rfl
    | arrow d c =>
      simp only [holTyKeyChecked, bind, Except.bind] at hOk
      cases hd : holTyKeyChecked fuel' d with
      | error _ => simp [hd] at hOk
      | ok kd =>
        simp only [hd] at hOk
        cases hc : holTyKeyChecked fuel' c with
        | error _ => simp [hc] at hOk
        | ok kc =>
          simp only [hc, Except.ok.injEq] at hOk; subst hOk
          have hStr : (s!"W({kd},{kc})").toList ++ rest =
              'W' :: '(' :: (kd.toList ++ ',' :: (kc.toList ++ ')' :: rest)) := by
            simp [toString_string_eq, String.toList_append, List.append_assoc]
          rw [hStr]; simp only [parseHolTyKey]
          rw [ih d kd (',' :: (kc.toList ++ ')' :: rest)) hd (fuel' + F') hF']; simp only
          rw [ih c kc (')' :: rest) hc (fuel' + F') hF']; rfl
    | tvar n =>
      simp only [holTyKeyChecked, Except.ok.injEq] at hOk; subst hOk
      have hStr : (s!"V({encStr n})").toList ++ rest =
          'V' :: '(' :: ((encStr n).toList ++ ')' :: rest) := by
        simp [toString_string_eq, String.toList_append, List.append_assoc]
      rw [hStr]; simp only [parseHolTyKey]
      rw [parseEncStr_roundtrip n (')' :: rest)]
      rfl
    | tuple es =>
      simp only [holTyKeyChecked, bind, Except.bind] at hOk
      cases hks : es.mapM (holTyKeyChecked fuel') with
      | error _ => simp [hks] at hOk
      | ok ks =>
        simp only [hks, Except.ok.injEq] at hOk; subst hOk
        have hStr : (s!"T{es.length}({String.intercalate "," ks})").toList ++ rest =
            'T' :: ((toString es.length).toList ++ '(' :: ((String.intercalate "," ks).toList ++ ')' :: rest)) := by
          simp [toString_string_eq, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseHolTyKey]
        rw [parseNatPrefix_toString es.length '(' ((String.intercalate "," ks).toList ++ ')' :: rest) (by decide)]
        simp only
        have hList := parseCommaSep_roundtrip (holTyKeyChecked fuel') id (parseHolTyKey (fuel' + F'))
          (fun a ak tl ha => ih a ak tl ha (fuel' + F') hF') es ks (')' :: rest) hks
        simp only [List.map_id] at hList
        rw [hList]; rfl
    | adt n args =>
      simp only [holTyKeyChecked, bind, Except.bind] at hOk
      cases hks : args.mapM (holTyKeyChecked fuel') with
      | error _ => simp [hks] at hOk
      | ok ks =>
        simp only [hks, Except.ok.injEq] at hOk; subst hOk
        have hStr : (s!"D({encStr n},{args.length},{String.intercalate "," ks})").toList ++ rest =
            'D' :: '(' :: ((encStr n).toList ++ ',' :: ((toString args.length).toList ++ ',' :: ((String.intercalate "," ks).toList ++ ')' :: rest))) := by
          simp [toString_string_eq, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseHolTyKey]
        rw [parseEncStr_roundtrip n]; simp only
        rw [parseNatPrefix_toString args.length ',' _ (by decide)]; simp only
        have hList := parseCommaSep_roundtrip (holTyKeyChecked fuel') id (parseHolTyKey (fuel' + F'))
          (fun a ak tl ha => ih a ak tl ha (fuel' + F') hF') args ks (')' :: rest) hks
        simp only [List.map_id] at hList
        rw [hList]; rfl

/-- **General Injectivity of `holTyKeyChecked`:** Two `HolTy` values producing the same canonical
    key (at any fuels `f1`, `f2`) are strictly identical (`t1 = t2`). -/
theorem holTyKeyChecked_injective {f1 f2 : Nat} {t1 t2 : HolTy} {k : String}
    (h1 : holTyKeyChecked f1 t1 = .ok k) (h2 : holTyKeyChecked f2 t2 = .ok k) :
    t1 = t2 := by
  have p1 := parseHolTyKey_roundtrip f1 t1 k [] h1 (max f1 f2) (Nat.le_max_left f1 f2)
  have p2 := parseHolTyKey_roundtrip f2 t2 k [] h2 (max f1 f2) (Nat.le_max_right f1 f2)
  rw [p1] at p2
  injection p2 with hPair
  exact (Prod.mk.inj hPair).1

/-- Exact IEEE-754 normalized bit representation used by `holTermKeyChecked` on `.floatLit`. -/
def normFloatBits (fv : Float) : UInt64 :=
  if fv == 0.0 then (0.0 : Float).toBits else fv.toBits

/- Canonical float-bit-normalized AST returned by our left-inverse parser for `holTermKeyChecked`. -/
mutual
  /-- Canonical float-bit-normalized AST returned by our left-inverse parser for `holTermKeyChecked`. -/
  def canonicalizeHolTerm : HolTerm -> HolTerm
    | .floatLit _ fv => .floatLit "" (Float.ofBits (normFloatBits fv))
    | .app f a => .app (canonicalizeHolTerm f) (canonicalizeHolTerm a)
    | .lam v vt b => .lam v vt (canonicalizeHolTerm b)
    | .eq l r => .eq (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .not p => .not (canonicalizeHolTerm p)
    | .and l r => .and (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .or l r => .or (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .imp l r => .imp (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .ite c x y => .ite (canonicalizeHolTerm c) (canonicalizeHolTerm x) (canonicalizeHolTerm y)
    | .forall v vt b => .forall v vt (canonicalizeHolTerm b)
    | .exists v vt b => .exists v vt (canonicalizeHolTerm b)
    | .add l r => .add (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .sub l r => .sub (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .mul l r => .mul (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .ediv l r => .ediv (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .emod l r => .emod (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .neg a => .neg (canonicalizeHolTerm a)
    | .lt l r => .lt (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .le l r => .le (canonicalizeHolTerm l) (canonicalizeHolTerm r)
    | .ctorApp adt cn args ty => .ctorApp adt cn (canonicalizeHolTermList args) ty
    | .matchCtor s adt arms rty => .matchCtor (canonicalizeHolTerm s) adt (canonicalizeHolArmList arms) rty
    | .var n ty => .var n ty
    | .const n ty => .const n ty
    | .boolLit b => .boolLit b
    | .charLit c => .charLit c
    | .intLit n => .intLit n
    | .strLit s => .strLit s

  def canonicalizeHolTermList : List HolTerm -> List HolTerm
    | [] => []
    | t :: ts => canonicalizeHolTerm t :: canonicalizeHolTermList ts

  def canonicalizeHolArmList : List (String × List (String × HolTy) × HolTerm) ->
      List (String × List (String × HolTy) × HolTerm)
    | [] => []
    | (cn, ps, b) :: rest => (cn, ps, canonicalizeHolTerm b) :: canonicalizeHolArmList rest
end

private theorem canonicalizeHolTermList_eq_map (ts : List HolTerm) :
    canonicalizeHolTermList ts = ts.map canonicalizeHolTerm := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [canonicalizeHolTermList, ih]

private theorem canonicalizeHolArmList_eq_map (arms : List (String × List (String × HolTy) × HolTerm)) :
    canonicalizeHolArmList arms = arms.map (fun (cn, ps, b) => (cn, ps, canonicalizeHolTerm b)) := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨cn, ps, b⟩
    simp [canonicalizeHolArmList, ih]

private def parseOneParam (rem : List Char) : Option ((String × HolTy) × List Char) :=
  match rem with
  | '(' :: r1 =>
    match parseEncStr r1 with
    | some (pn, ':' :: r2) =>
      match parseHolTyKey 128 r2 with
      | some (pt, ')' :: r3) => some ((pn, pt), r3)
      | _ => none
    | _ => none
  | _ => none

private theorem parseOneParam_roundtrip (p : String × HolTy) (k : String) (tail : List Char)
    (hOk : (do .ok s!"({encStr p.1}:{<- holTyKeyChecked 128 p.2})") = .ok k) :
    parseOneParam (k.toList ++ tail) = some (p, tail) := by
  rcases p with ⟨pn, pt⟩
  simp only [bind, Except.bind] at hOk
  cases hty : holTyKeyChecked 128 pt with
  | error _ => simp [hty] at hOk
  | ok tk =>
    simp only [hty, Except.ok.injEq] at hOk; subst hOk
    have hStr : (s!"({encStr pn}:{tk})").toList ++ tail =
        '(' :: ((encStr pn).toList ++ ':' :: (tk.toList ++ ')' :: tail)) := by
      simp [toString_string_eq, String.toList_append, List.append_assoc]
    rw [hStr]; simp only [parseOneParam]
    rw [parseEncStr_roundtrip pn]; simp only
    rw [parseHolTyKey_roundtrip 128 pt tk (')' :: tail) hty 128 (Nat.le_refl _)]; rfl

private def parseOneArm (parseBody : List Char -> Option (HolTerm × List Char))
    (rem : List Char) : Option ((String × List (String × HolTy) × HolTerm) × List Char) :=
  match rem with
  | '(' :: r1 =>
    match parseEncStr r1 with
    | some (cn, ',' :: r2) =>
      let (pcnt, r3) := parseNatPrefixGo 0 r2
      match r3 with
      | ',' :: r4 =>
        match parseCommaSep parseOneParam pcnt r4 with
        | some (ps, ',' :: r5) =>
          match parseBody r5 with
          | some (b, ')' :: r6) => some ((cn, ps, b), r6)
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private def parseHolTermKey (fuel : Nat) (cs : List Char) : Option (HolTerm × List Char) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let parseBin (mk : HolTerm -> HolTerm -> HolTerm) (r : List Char) : Option (HolTerm × List Char) :=
      match parseHolTermKey fuel' r with
      | some (l, ',' :: r1) =>
        match parseHolTermKey fuel' r1 with
        | some (rhs, ')' :: r2) => some (mk l rhs, r2)
        | _ => none
      | _ => none
    let parseUn (mk : HolTerm -> HolTerm) (r : List Char) : Option (HolTerm × List Char) :=
      match parseHolTermKey fuel' r with
      | some (a, ')' :: r1) => some (mk a, r1)
      | _ => none
    let parseBinder (mk : String -> HolTy -> HolTerm -> HolTerm) (r : List Char) : Option (HolTerm × List Char) :=
      match parseEncStr r with
      | some (v, ',' :: r1) =>
        match parseHolTyKey 128 r1 with
        | some (vt, ',' :: r2) =>
          match parseHolTermKey fuel' r2 with
          | some (b, ')' :: r3) => some (mk v vt b, r3)
          | _ => none
        | _ => none
      | _ => none
    match cs with
    | 'v' :: '(' :: r =>
      match parseEncStr r with
      | some (n, ',' :: r1) =>
        match parseHolTyKey 128 r1 with
        | some (ty, ')' :: r2) => some (.var n ty, r2)
        | _ => none
      | _ => none
    | 'c' :: '(' :: r =>
      match parseEncStr r with
      | some (n, ',' :: r1) =>
        match parseHolTyKey 128 r1 with
        | some (ty, ')' :: r2) => some (.const n ty, r2)
        | _ => none
      | _ => none
    | 'b' :: '(' :: '1' :: ')' :: r => some (.boolLit true, r)
    | 'b' :: '(' :: '0' :: ')' :: r => some (.boolLit false, r)
    | 'h' :: '(' :: r =>
      let (k, r1) := parseNatPrefixGo 0 r
      match r1 with
      | ')' :: r2 => some (.charLit (Char.ofNat k), r2)
      | _ => none
    | 'i' :: '(' :: r =>
      match parseIntPrefix r with
      | some (n, ')' :: r2) => some (.intLit n, r2)
      | _ => none
    | 's' :: '(' :: r =>
      match parseEncStr r with
      | some (s, ')' :: r2) => some (.strLit s, r2)
      | _ => none
    | 'f' :: '(' :: r =>
      let (bits, r1) := parseNatPrefixGo 0 r
      match r1 with
      | ')' :: r2 => some (.floatLit "" (Float.ofBits (UInt64.ofNat bits)), r2)
      | _ => none
    | 'a' :: '(' :: r => parseBin .app r
    | 'l' :: '(' :: r => parseBinder .lam r
    | '=' :: '(' :: r => parseBin .eq r
    | '~' :: '(' :: r => parseUn .not r
    | '&' :: '(' :: r => parseBin .and r
    | '|' :: '(' :: r => parseBin .or r
    | '>' :: '(' :: r => parseBin .imp r
    | '?' :: '(' :: r =>
      match parseHolTermKey fuel' r with
      | some (c, ',' :: r1) =>
        match parseHolTermKey fuel' r1 with
        | some (x, ',' :: r2) =>
          match parseHolTermKey fuel' r2 with
          | some (y, ')' :: r3) => some (.ite c x y, r3)
          | _ => none
        | _ => none
      | _ => none
    | 'Q' :: '(' :: r => parseBinder .forall r
    | 'E' :: '(' :: r => parseBinder .exists r
    | '+' :: '(' :: r => parseBin .add r
    | '-' :: '(' :: r => parseBin .sub r
    | '*' :: '(' :: r => parseBin .mul r
    | '/' :: '(' :: r => parseBin .ediv r
    | '%' :: '(' :: r => parseBin .emod r
    | 'n' :: '(' :: r => parseUn .neg r
    | '<' :: '(' :: r => parseBin .lt r
    | 'L' :: '(' :: r => parseBin .le r
    | 'K' :: '(' :: r =>
      match parseEncStr r with
      | some (adt, ',' :: r1) =>
        match parseEncStr r1 with
        | some (cn, ',' :: r2) =>
          match parseHolTyKey 128 r2 with
          | some (ty, ',' :: r3) =>
            let (cnt, r4) := parseNatPrefixGo 0 r3
            match r4 with
            | ',' :: r5 =>
              match parseCommaSep (parseHolTermKey fuel') cnt r5 with
              | some (args, ')' :: r6) => some (.ctorApp adt cn args ty, r6)
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | 'M' :: '(' :: r =>
      match parseHolTermKey fuel' r with
      | some (s, ',' :: r1) =>
        match parseEncStr r1 with
        | some (adt, ',' :: r2) =>
          match parseHolTyKey 128 r2 with
          | some (rty, ',' :: r3) =>
            let (cnt, r4) := parseNatPrefixGo 0 r3
            match r4 with
            | ',' :: r5 =>
              match parseCommaSep (parseOneArm (parseHolTermKey fuel')) cnt r5 with
              | some (arms, ')' :: r6) => some (.matchCtor s adt arms rty, r6)
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | _ => none

private theorem toList_bin_key (tag : String) (c : Char) (ht : tag.toList = [c, '('])
    (a b : String) (rest : List Char) :
    (toString tag ++ toString a ++ toString "," ++ toString b ++ toString ")").toList ++ rest =
      c :: '(' :: (a.toList ++ ',' :: (b.toList ++ ')' :: rest)) := by
  simp [toString_string_eq, String.toList_append, ht, List.append_assoc]

private theorem toList_un_key (tag : String) (c : Char) (ht : tag.toList = [c, '('])
    (a : String) (rest : List Char) :
    (toString tag ++ toString a ++ toString ")").toList ++ rest =
      c :: '(' :: (a.toList ++ ')' :: rest) := by
  simp [toString_string_eq, String.toList_append, ht, List.append_assoc]

private theorem toList_binder_key (tag : String) (c : Char) (ht : tag.toList = [c, '('])
    (v vt b : String) (rest : List Char) :
    (toString tag ++ toString v ++ toString "," ++ toString vt ++ toString "," ++ toString b ++ toString ")").toList ++ rest =
      c :: '(' :: (v.toList ++ ',' :: (vt.toList ++ ',' :: (b.toList ++ ')' :: rest))) := by
  simp [toString_string_eq, String.toList_append, ht, List.append_assoc]

private theorem parseHolTermKey_roundtrip (fuel : Nat) (t : HolTerm) (k : String) (rest : List Char)
    (hOk : holTermKeyChecked fuel t = .ok k) :
    ∀ F, fuel ≤ F -> parseHolTermKey F (k.toList ++ rest) = some (canonicalizeHolTerm t, rest) := by
  induction fuel generalizing t k rest with
  | zero => simp [holTermKeyChecked] at hOk
  | succ fuel' ih =>
    intro F hLe
    obtain ⟨F', rfl⟩ := Nat.exists_eq_add_of_le hLe
    have hF' : fuel' ≤ fuel' + F' := Nat.le_add_right fuel' F'
    have hFSucc : fuel' + 1 + F' = (fuel' + F') + 1 := by omega
    rw [hFSucc]
    have hBinStep : ∀ (tag : String) (c : Char) (mk : HolTerm -> HolTerm -> HolTerm)
        (f a : HolTerm) (kf ka : String),
        tag.toList = [c, '('] ->
        (∀ r, parseHolTermKey ((fuel' + F') + 1) (c :: '(' :: r) =
          match parseHolTermKey (fuel' + F') r with
          | some (l, ',' :: r1) =>
            match parseHolTermKey (fuel' + F') r1 with
            | some (rhs, ')' :: r2) => some (mk l rhs, r2)
            | _ => none
          | _ => none) ->
        holTermKeyChecked fuel' f = .ok kf ->
        holTermKeyChecked fuel' a = .ok ka ->
        parseHolTermKey ((fuel' + F') + 1)
          ((toString tag ++ toString kf ++ toString "," ++ toString ka ++ toString ")").toList ++ rest) =
          some (mk (canonicalizeHolTerm f) (canonicalizeHolTerm a), rest) := by
      intro tag c mk f a kf ka hTag hDef hf ha
      rw [toList_bin_key tag c hTag kf ka rest, hDef]
      rw [ih f kf (',' :: (ka.toList ++ ')' :: rest)) hf (fuel' + F') hF']; simp only
      rw [ih a ka (')' :: rest) ha (fuel' + F') hF']; rfl
    have hUnStep : ∀ (tag : String) (c : Char) (mk : HolTerm -> HolTerm)
        (p : HolTerm) (kp : String),
        tag.toList = [c, '('] ->
        (∀ r, parseHolTermKey ((fuel' + F') + 1) (c :: '(' :: r) =
          match parseHolTermKey (fuel' + F') r with
          | some (a, ')' :: r1) => some (mk a, r1)
          | _ => none) ->
        holTermKeyChecked fuel' p = .ok kp ->
        parseHolTermKey ((fuel' + F') + 1)
          ((toString tag ++ toString kp ++ toString ")").toList ++ rest) =
          some (mk (canonicalizeHolTerm p), rest) := by
      intro tag c mk p kp hTag hDef hp
      rw [toList_un_key tag c hTag kp rest, hDef]
      rw [ih p kp (')' :: rest) hp (fuel' + F') hF']; rfl
    have hBinderStep : ∀ (tag : String) (c : Char) (mk : String -> HolTy -> HolTerm -> HolTerm)
        (v : String) (vt : HolTy) (b : HolTerm) (kvt kb : String),
        tag.toList = [c, '('] ->
        (∀ r, parseHolTermKey ((fuel' + F') + 1) (c :: '(' :: r) =
          match parseEncStr r with
          | some (v0, ',' :: r1) =>
            match parseHolTyKey 128 r1 with
            | some (vt0, ',' :: r2) =>
              match parseHolTermKey (fuel' + F') r2 with
              | some (b0, ')' :: r3) => some (mk v0 vt0 b0, r3)
              | _ => none
            | _ => none
          | _ => none) ->
        holTyKeyChecked 128 vt = .ok kvt ->
        holTermKeyChecked fuel' b = .ok kb ->
        parseHolTermKey ((fuel' + F') + 1)
          ((toString tag ++ toString (encStr v) ++ toString "," ++ toString kvt ++ toString "," ++ toString kb ++ toString ")").toList ++ rest) =
          some (mk v vt (canonicalizeHolTerm b), rest) := by
      intro tag c mk v vt b kvt kb hTag hDef hvt hb
      rw [toList_binder_key tag c hTag (encStr v) kvt kb rest, hDef]
      rw [parseEncStr_roundtrip v]; simp only
      rw [parseHolTyKey_roundtrip 128 vt kvt _ hvt 128 (Nat.le_refl _)]; simp only
      rw [ih b kb (')' :: rest) hb (fuel' + F') hF']; rfl
    cases t with
    | var n ty =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hty : holTyKeyChecked 128 ty with
      | error _ => simp [hty] at hOk
      | ok tyk =>
        simp only [hty, Except.ok.injEq] at hOk; subst hOk
        have hStr : (s!"v({encStr n},{tyk})").toList ++ rest =
            'v' :: '(' :: ((encStr n).toList ++ ',' :: (tyk.toList ++ ')' :: rest)) := by
          simp [toString_string_eq, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm]
        rw [parseEncStr_roundtrip n]; simp only
        rw [parseHolTyKey_roundtrip 128 ty tyk (')' :: rest) hty 128 (Nat.le_refl _)]; rfl
    | const n ty =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hty : holTyKeyChecked 128 ty with
      | error _ => simp [hty] at hOk
      | ok tyk =>
        simp only [hty, Except.ok.injEq] at hOk; subst hOk
        have hStr : (s!"c({encStr n},{tyk})").toList ++ rest =
            'c' :: '(' :: ((encStr n).toList ++ ',' :: (tyk.toList ++ ')' :: rest)) := by
          simp [toString_string_eq, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm]
        rw [parseEncStr_roundtrip n]; simp only
        rw [parseHolTyKey_roundtrip 128 ty tyk (')' :: rest) hty 128 (Nat.le_refl _)]; rfl
    | boolLit b =>
      cases b <;> (simp only [holTermKeyChecked, Except.ok.injEq] at hOk; subst hOk; rfl)
    | charLit c =>
      simp only [holTermKeyChecked, Except.ok.injEq] at hOk; subst hOk
      have hStr : (s!"h({c.toNat})").toList ++ rest =
          'h' :: '(' :: ((toString c.toNat).toList ++ ')' :: rest) := by
        simp [toString_string_eq, String.toList_append, List.append_assoc]
      rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm]
      rw [parseNatPrefix_toString c.toNat ')' rest (by decide)]
      simp [Char.ofNat_toNat]
    | intLit n =>
      simp only [holTermKeyChecked, Except.ok.injEq] at hOk; subst hOk
      have hStr : (s!"i({n})").toList ++ rest =
          'i' :: '(' :: ((toString n).toList ++ ')' :: rest) := by
        simp [toString_string_eq, String.toList_append, List.append_assoc]
      rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm]
      rw [parseIntPrefix_toString n rest]
      rfl
    | strLit s =>
      simp only [holTermKeyChecked, Except.ok.injEq] at hOk; subst hOk
      have hStr : (s!"s({encStr s})").toList ++ rest =
          's' :: '(' :: ((encStr s).toList ++ ')' :: rest) := by
        simp [toString_string_eq, String.toList_append, List.append_assoc]
      rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm]
      rw [parseEncStr_roundtrip s (')' :: rest)]
      rfl
    | floatLit raw fv =>
      simp only [holTermKeyChecked] at hOk
      split at hOk
      · cases hOk
      · simp only [Except.ok.injEq] at hOk; subst hOk
        let nb := normFloatBits fv
        have hStr : (s!"f({nb})").toList ++ rest =
            'f' :: '(' :: ((toString nb.toNat).toList ++ ')' :: rest) := by
          have hU : toString nb = toString nb.toNat := rfl
          simp [nb, hU, toString_string_eq, String.toList_append, List.append_assoc]
        change parseHolTermKey _ ((s!"f({nb})").toList ++ rest) = _
        rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm]
        rw [parseNatPrefix_toString nb.toNat ')' rest (by decide)]
        simp [nb, UInt64.ofNat_toNat]
    | app f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "a(" 'a' .app f a kf ka rfl (fun _ => rfl) hf ha
    | eq f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "=(" '=' .eq f a kf ka rfl (fun _ => rfl) hf ha
    | and f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "&(" '&' .and f a kf ka rfl (fun _ => rfl) hf ha
    | or f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "|(" '|' .or f a kf ka rfl (fun _ => rfl) hf ha
    | imp f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep ">(" '>' .imp f a kf ka rfl (fun _ => rfl) hf ha
    | add f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "+(" '+' .add f a kf ka rfl (fun _ => rfl) hf ha
    | sub f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "-(" '-' .sub f a kf ka rfl (fun _ => rfl) hf ha
    | mul f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "*(" '*' .mul f a kf ka rfl (fun _ => rfl) hf ha
    | ediv f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "/(" '/' .ediv f a kf ka rfl (fun _ => rfl) hf ha
    | emod f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "%(" '%' .emod f a kf ka rfl (fun _ => rfl) hf ha
    | lt f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "<(" '<' .lt f a kf ka rfl (fun _ => rfl) hf ha
    | le f a =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hf : holTermKeyChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok kf =>
        simp only [hf] at hOk
        cases ha : holTermKeyChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ka =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          exact hBinStep "L(" 'L' .le f a kf ka rfl (fun _ => rfl) hf ha
    | not p =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hp : holTermKeyChecked fuel' p with
      | error _ => simp [hp] at hOk
      | ok kp =>
        simp only [hp, Except.ok.injEq] at hOk; subst hOk
        exact hUnStep "~(" '~' .not p kp rfl (fun _ => rfl) hp
    | neg p =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hp : holTermKeyChecked fuel' p with
      | error _ => simp [hp] at hOk
      | ok kp =>
        simp only [hp, Except.ok.injEq] at hOk; subst hOk
        exact hUnStep "n(" 'n' .neg p kp rfl (fun _ => rfl) hp
    | lam v vt b =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hvt : holTyKeyChecked 128 vt with
      | error _ => simp [hvt] at hOk
      | ok kvt =>
        simp only [hvt] at hOk
        cases hb : holTermKeyChecked fuel' b with
        | error _ => simp [hb] at hOk
        | ok kb =>
          simp only [hb, Except.ok.injEq] at hOk; subst hOk
          exact hBinderStep "l(" 'l' .lam v vt b kvt kb rfl (fun _ => rfl) hvt hb
    | «forall» v vt b =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hvt : holTyKeyChecked 128 vt with
      | error _ => simp [hvt] at hOk
      | ok kvt =>
        simp only [hvt] at hOk
        cases hb : holTermKeyChecked fuel' b with
        | error _ => simp [hb] at hOk
        | ok kb =>
          simp only [hb, Except.ok.injEq] at hOk; subst hOk
          exact hBinderStep "Q(" 'Q' .forall v vt b kvt kb rfl (fun _ => rfl) hvt hb
    | «exists» v vt b =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hvt : holTyKeyChecked 128 vt with
      | error _ => simp [hvt] at hOk
      | ok kvt =>
        simp only [hvt] at hOk
        cases hb : holTermKeyChecked fuel' b with
        | error _ => simp [hb] at hOk
        | ok kb =>
          simp only [hb, Except.ok.injEq] at hOk; subst hOk
          exact hBinderStep "E(" 'E' .exists v vt b kvt kb rfl (fun _ => rfl) hvt hb
    | ite c x y =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hc : holTermKeyChecked fuel' c with
      | error _ => simp [hc] at hOk
      | ok kc =>
        simp only [hc] at hOk
        cases hx : holTermKeyChecked fuel' x with
        | error _ => simp [hx] at hOk
        | ok kx =>
          simp only [hx] at hOk
          cases hy : holTermKeyChecked fuel' y with
          | error _ => simp [hy] at hOk
          | ok ky =>
            simp only [hy, Except.ok.injEq] at hOk; subst hOk
            have hStr : (s!"?({kc},{kx},{ky})").toList ++ rest =
                '?' :: '(' :: (kc.toList ++ ',' :: (kx.toList ++ ',' :: (ky.toList ++ ')' :: rest))) := by
              simp [toString_string_eq, String.toList_append, List.append_assoc]
            rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm]
            rw [ih c kc _ hc (fuel' + F') hF']; simp only
            rw [ih x kx _ hx (fuel' + F') hF']; simp only
            rw [ih y ky _ hy (fuel' + F') hF']; rfl
    | ctorApp adt cn args ty =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases haks : args.mapM (holTermKeyChecked fuel') with
      | error _ => simp [haks] at hOk
      | ok aks =>
        simp only [haks] at hOk
        cases htyk : holTyKeyChecked 128 ty with
        | error _ => simp [htyk] at hOk
        | ok tyk =>
          simp only [htyk, Except.ok.injEq] at hOk; subst hOk
          have hStr : (s!"K({encStr adt},{encStr cn},{tyk},{args.length},{String.intercalate "," aks})").toList ++ rest =
              'K' :: '(' :: ((encStr adt).toList ++ ',' :: ((encStr cn).toList ++ ',' :: (tyk.toList ++ ',' :: ((toString args.length).toList ++ ',' :: ((String.intercalate "," aks).toList ++ ')' :: rest))))) := by
            simp [toString_string_eq, String.toList_append, List.append_assoc]
          rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm, canonicalizeHolTermList_eq_map]
          rw [parseEncStr_roundtrip adt]; simp only
          rw [parseEncStr_roundtrip cn]; simp only
          rw [parseHolTyKey_roundtrip 128 ty tyk _ htyk 128 (Nat.le_refl _)]; simp only
          rw [parseNatPrefix_toString args.length ',' _ (by decide)]; simp only
          have hList := parseCommaSep_roundtrip (holTermKeyChecked fuel') canonicalizeHolTerm
            (parseHolTermKey (fuel' + F')) (fun a ak tl ha => ih a ak tl ha (fuel' + F') hF')
            args aks (')' :: rest) haks
          rw [hList]; rfl
    | matchCtor s adt arms rty =>
      simp only [holTermKeyChecked, bind, Except.bind] at hOk
      cases hsk : holTermKeyChecked fuel' s with
      | error _ => simp [hsk] at hOk
      | ok sk =>
        simp only [hsk] at hOk
        cases hrtk : holTyKeyChecked 128 rty with
        | error _ => simp [hrtk] at hOk
        | ok rtk =>
          simp only [hrtk] at hOk
          split at hOk
          · cases hOk
          · rename_i armKs harms
            simp only [Except.ok.injEq] at hOk; subst hOk
            have hStr : (s!"M({sk},{encStr adt},{rtk},{arms.length},{String.intercalate "," armKs})").toList ++ rest =
                'M' :: '(' :: (sk.toList ++ ',' :: ((encStr adt).toList ++ ',' :: (rtk.toList ++ ',' :: ((toString arms.length).toList ++ ',' :: ((String.intercalate "," armKs).toList ++ ')' :: rest))))) := by
              simp [toString_string_eq, String.toList_append, List.append_assoc]
            rw [hStr]; simp only [parseHolTermKey, canonicalizeHolTerm, canonicalizeHolArmList_eq_map]
            rw [ih s sk _ hsk (fuel' + F') hF']; simp only
            rw [parseEncStr_roundtrip adt]; simp only
            rw [parseHolTyKey_roundtrip 128 rty rtk _ hrtk 128 (Nat.le_refl _)]; simp only
            rw [parseNatPrefix_toString arms.length ',' _ (by decide)]; simp only
            have hList := parseCommaSep_roundtrip _
              (fun (cn, ps, b) => (cn, ps, canonicalizeHolTerm b))
              (parseOneArm (parseHolTermKey (fuel' + F')))
              (fun arm ak0 tl0 hA => by
                rcases arm with ⟨cn0, ps0, b0⟩
                dsimp only at hA
                split at hA
                · cases hA
                · rename_i pks0 hPks
                  cases hBk : holTermKeyChecked fuel' b0 with
                  | error _ => simp [hBk] at hA
                  | ok bk0 =>
                    simp only [hBk, Except.ok.injEq] at hA; subst hA
                    have hAStr : (s!"({encStr cn0},{ps0.length},{String.intercalate "," pks0},{bk0})").toList ++ tl0 =
                        '(' :: ((encStr cn0).toList ++ ',' :: ((toString ps0.length).toList ++ ',' :: ((String.intercalate "," pks0).toList ++ ',' :: (bk0.toList ++ ')' :: tl0)))) := by
                      simp [toString_string_eq, String.toList_append, List.append_assoc]
                    rw [hAStr]; simp only [parseOneArm]
                    rw [parseEncStr_roundtrip cn0]; simp only
                    rw [parseNatPrefix_toString ps0.length ',' _ (by decide)]; simp only
                    have hPL := parseCommaSep_roundtrip _ id parseOneParam
                      (fun p pk tl hp => by
                        rcases p with ⟨pn, pt⟩
                        apply parseOneParam_roundtrip (pn, pt) pk tl
                        simp only [bind, Except.bind]
                        cases hty : holTyKeyChecked 128 pt with
                        | error _ => simp [hty] at hp
                        | ok tk => simp [hty] at hp ⊢; exact hp)
                      ps0 pks0 (',' :: (bk0.toList ++ ')' :: tl0)) hPks
                    simp only [List.map_id] at hPL
                    rw [hPL]; simp only
                    rw [ih b0 bk0 (')' :: tl0) hBk (fuel' + F') hF']; rfl)
              arms armKs (')' :: rest) harms
            rw [hList]; rfl

/-- **General Injectivity of `holTermKeyChecked`:** Two `HolTerm`s producing the same canonical
    string key (at any fuels `f1`, `f2`) have identical float-bit-normalized ASTs
    (`canonicalizeHolTerm t1 = canonicalizeHolTerm t2`). In particular, EVERY non-float term
    (`.var`, `.const`, `.app`, `.add`, `.ctorApp`, etc.) is mapped strictly injectively! -/
theorem holTermKeyChecked_injective {f1 f2 : Nat} {t1 t2 : HolTerm} {k : String}
    (h1 : holTermKeyChecked f1 t1 = .ok k) (h2 : holTermKeyChecked f2 t2 = .ok k) :
    canonicalizeHolTerm t1 = canonicalizeHolTerm t2 := by
  have p1 := parseHolTermKey_roundtrip f1 t1 k [] h1 (max f1 f2) (Nat.le_max_left f1 f2)
  have p2 := parseHolTermKey_roundtrip f2 t2 k [] h2 (max f1 f2) (Nat.le_max_right f1 f2)
  rw [p1] at p2
  injection p2 with hPair
  exact (Prod.mk.inj hPair).1

/-! ### 8. End-to-End Semantic Soundness of `refuteFormulaList` & `Thm.arithDecide` -/

/-- Semantic model for `Thm.arithDecide`'s quantifier-free logic: an integer valuation `valInt`
    (keyed by `holTermKeyChecked`) paired with a truth predicate `holds : HolTerm -> Prop`
    satisfying classical propositional, equality, linear/bilinear integer, non-negative length,
    `ite`-hoisting, and finite-`Float` laws. -/
structure HolArithModel where
  valInt : String -> Int
  holds : HolTerm -> Prop
  alpha_iff : ∀ {p q}, alphaEq 1024 p q = true -> (holds p ↔ holds q)
  holds_true : holds (.boolLit true)
  not_holds_false : ¬holds (.boolLit false)
  holds_not : ∀ {p}, holds (.not p) ↔ ¬holds p
  holds_and : ∀ {p q}, holds (.and p q) ↔ (holds p ∧ holds q)
  holds_or : ∀ {p q}, holds (.or p q) ↔ (holds p ∨ holds q)
  holds_imp : ∀ {p q}, holds (.imp p q) ↔ (holds p -> holds q)
  holds_ite : ∀ {c t1 t2}, holds (.ite c t1 t2) ↔ ((holds c -> holds t1) ∧ (¬holds c -> holds t2))
  eq_alpha : ∀ {a b}, alphaEq 1024 a b = true -> holds (.eq a b)
  eq_symm : ∀ {a b}, holds (.eq a b) -> holds (.eq b a)
  eq_congr_alpha : ∀ {a b x y},
    alphaEq 1024 a x = true -> alphaEq 1024 b y = true -> holds (.eq x y) -> holds (.eq a b)
  char_eq_iff : ∀ {c1 c2}, holds (.eq (.charLit c1) (.charLit c2)) ↔ c1 = c2
  str_eq_iff : ∀ {s1 s2}, holds (.eq (.strLit s1) (.strLit s2)) ↔ s1 = s2
  bool_eq_true : ∀ {a}, holTermTy? 1024 a = some .bool -> (holds (.eq a (.boolLit true)) ↔ holds a)
  bool_eq_false : ∀ {a}, holTermTy? 1024 a = some .bool -> (holds (.eq a (.boolLit false)) ↔ ¬holds a)
  splitIte_sound : ∀ {fuel cur c onT onF},
    splitIteInTerm? fuel cur = some (c, onT, onF) ->
    holds cur -> (holds c ∧ holds onT) ∨ (¬holds c ∧ holds onF)
  lt_sound : ∀ {a b la lb},
    termToHolLinChecked 64 a = .ok la -> termToHolLinChecked 64 b = .ok lb ->
    (holds (.lt a b) ↔ evalHolLin valInt la < evalHolLin valInt lb)
  le_sound : ∀ {a b la lb},
    termToHolLinChecked 64 a = .ok la -> termToHolLinChecked 64 b = .ok lb ->
    (holds (.le a b) ↔ evalHolLin valInt la ≤ evalHolLin valInt lb)
  int_eq_sound : ∀ {a b la lb},
    holTermTy? 1024 a = some .int ->
    termToHolLinChecked 64 a = .ok la -> termToHolLinChecked 64 b = .ok lb ->
    (holds (.eq a b) ↔ evalHolLin valInt la = evalHolLin valInt lb)
  /-- Lengths are not negative, and a fixed-width integer is in the range of its type. -/
  atom_bounds : ∀ {fn headTy arg k lo hi?},
    holAtomBounds? fn headTy = some (lo, hi?) ->
    holTermKeyChecked 1024 (.app (.const fn headTy) arg) = .ok k ->
    lo ≤ valInt k ∧ ∀ hi, hi? = some hi -> valInt k ≤ hi
  mul_coherent : ∀ {a b la lb ka kb k},
    termToHolLinChecked 64 a = .ok la -> la = { const := 0, terms := [(ka, 1)] } ->
    termToHolLinChecked 64 b = .ok lb -> lb = { const := 0, terms := [(kb, 1)] } ->
    holTermKeyChecked 1024 (.mul a b) = .ok k ->
    valInt k = valInt ka * valInt kb
  ediv_coherent : ∀ {a b la lb k},
    termToHolLinChecked 64 a = .ok la ->
    termToHolLinChecked 64 b = .ok lb ->
    holTermKeyChecked 1024 (.ediv a b) = .ok k ->
    evalHolLin valInt lb ≠ 0 ->
    valInt k = evalHolLin valInt la / evalHolLin valInt lb
  emod_coherent : ∀ {a b la lb k},
    termToHolLinChecked 64 a = .ok la ->
    termToHolLinChecked 64 b = .ok lb ->
    holTermKeyChecked 1024 (.emod a b) = .ok k ->
    evalHolLin valInt lb ≠ 0 ->
    valInt k = evalHolLin valInt la % evalHolLin valInt lb
  floatLit_finite : ∀ {raw fv}, !(fv.isNaN || fv.isInf) = true -> holds (.isFinite (.floatLit raw fv))
  floatFromInt_finite : ∀ {iArg la},
    termToHolLinChecked 64 iArg = .ok la ->
    inI64Range (evalHolLin valInt la) = true ->
    holds (.isFinite (.floatFromInt iArg))
  floatNeg_finite : ∀ {x}, holds (.isFinite x) -> holds (.isFinite (.floatNeg x))
  floatAbs_finite : ∀ {x}, holds (.isFinite x) -> holds (.isFinite (.floatAbs x))
  floatSqrt_finite : ∀ {x},
    holds (.isFinite x) ->
    (holds (.floatLe (.floatLit "0.0" 0.0) x) ∨ holds (.floatLt (.floatLit "0.0" 0.0) x)) ->
    holds (.isFinite (.floatSqrt x))
  float32ToFloat_finite : ∀ {x},
    holds (.isFinite32 x) -> holds (.isFinite (.app (.const "Float32.toFloat" (.arrow holFloat32 .float)) x))
  float32Lit_finite : ∀ {raw fv},
    !(fv.toFloat32.isNaN || fv.toFloat32.isInf) = true -> holds (.isFinite32 (.float32Lit raw fv))
  float32FromInt_finite : ∀ {iArg la},
    termToHolLinChecked 64 iArg = .ok la ->
    inI64Range (evalHolLin valInt la) = true ->
    holds (.isFinite32 (.app (.const "Float32.fromInt" (.arrow .int holFloat32)) iArg))
  float32Neg_finite : ∀ {x}, holds (.isFinite32 x) -> holds (.isFinite32 (.float32Un "neg" x))
  float32Abs_finite : ∀ {x}, holds (.isFinite32 x) -> holds (.isFinite32 (.float32Un "abs" x))
  float32Sqrt_finite : ∀ {x},
    holds (.isFinite32 x) ->
    (holds (.float32Le (.float32Lit "0.0" 0.0) x) ∨ holds (.float32Lt (.float32Lit "0.0" 0.0) x)) ->
    holds (.isFinite32 (.float32Un "sqrt" x))

/-- Satisfaction of an accumulated `ArithFacts` state under model `M`. -/
def FactsSat (M : HolArithModel) (f : ArithFacts) : Prop :=
  f.contradiction = false ∧
  (∀ e ∈ f.leZeros, evalHolLin M.valInt e ≤ 0) ∧
  (∀ d ∈ f.neqZeros, evalHolLin M.valInt d ≠ 0) ∧
  (∀ p ∈ f.posAtoms, M.holds p) ∧
  (∀ n ∈ f.negAtoms, ¬M.holds n) ∧
  (∀ p ∈ f.eqPairs, M.holds (.eq p.1 p.2)) ∧
  (∀ p ∈ f.neqPairs, ¬M.holds (.eq p.1 p.2))

theorem factsSat_empty (M : HolArithModel) : FactsSat M ArithFacts.empty := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ h; cases h)

private theorem addLeZero_preserves_sat (M : HolArithModel) (e : HolLin) (f : ArithFacts)
    (hSat : FactsSat M f) (hLe : evalHolLin M.valInt e ≤ 0) :
    FactsSat M (addLeZero e f) := by
  unfold addLeZero
  cases hc : holLinIsConst e with
  | some c =>
    have hec := evalHolLin_isConst M.valInt hc
    have hNotPos : ¬(c > 0) := by omega
    simp only [hNotPos, ↓reduceIte]
    exact hSat
  | none =>
    simp only
    split
    · exact hSat
    · refine ⟨hSat.1, ?_, hSat.2.2.1, hSat.2.2.2.1, hSat.2.2.2.2.1, hSat.2.2.2.2.2.1, hSat.2.2.2.2.2.2⟩
      intro x hx
      cases hx with
      | head => exact hLe
      | tail _ ht => exact hSat.2.1 x ht

private theorem addNeqZero_preserves_sat (M : HolArithModel) (e : HolLin) (f : ArithFacts)
    (hSat : FactsSat M f) (hNe : evalHolLin M.valInt e ≠ 0) :
    FactsSat M (addNeqZero e f) := by
  unfold addNeqZero
  cases hc : holLinIsConst e with
  | some c =>
    have hec := evalHolLin_isConst M.valInt hc
    have hNot0 : (c == 0) = false := beq_false_of_ne (by omega)
    simp only [hNot0, Bool.false_eq_true, ↓reduceIte]
    exact hSat
  | none =>
    simp only
    split
    · exact hSat
    · refine ⟨hSat.1, hSat.2.1, ?_, hSat.2.2.2.1, hSat.2.2.2.2.1, hSat.2.2.2.2.2.1, hSat.2.2.2.2.2.2⟩
      intro x hx
      cases hx with
      | head => exact hNe
      | tail _ ht => exact hSat.2.2.1 x ht

private theorem collectNonNegAtomsChecked_sound (M : HolArithModel) (fuel : Nat) (t : HolTerm)
    (res : List HolLin) (hOk : collectNonNegAtomsChecked fuel t = .ok res) :
    ∀ e ∈ res, evalHolLin M.valInt e ≤ 0 := by
  induction fuel generalizing t res with
  | zero => simp [collectNonNegAtomsChecked] at hOk
  | succ fuel' ih =>
    cases t with
    | app f arg =>
      cases f with
      | const fn headTy =>
        simp only [collectNonNegAtomsChecked, bind, Except.bind] at hOk
        cases hSub : collectNonNegAtomsChecked fuel' arg with
        | error _ =>
          cases hB : holAtomBounds? fn headTy with
          | none => simp [hB, hSub] at hOk
          | some bounds =>
            obtain ⟨lo, hi?⟩ := bounds
            cases hk : holTermKeyChecked 1024 (.app (.const fn headTy) arg) with
            | error _ => simp [hB, hk] at hOk
            | ok k => cases hi? <;> simp [hB, hk, hSub] at hOk
        | ok sub =>
          simp only [hSub] at hOk
          cases hB : holAtomBounds? fn headTy with
          | none =>
            simp only [hB, List.nil_append, Except.ok.injEq] at hOk
            subst hOk
            exact ih arg sub hSub
          | some bounds =>
            obtain ⟨lo, hi?⟩ := bounds
            cases hk : holTermKeyChecked 1024 (.app (.const fn headTy) arg) with
            | error _ => simp [hB, hk] at hOk
            | ok k =>
              have ⟨hLo, hHi⟩ := M.atom_bounds hB hk
              cases hi? with
              | none =>
                simp only [hB, hk, Except.ok.injEq] at hOk
                subst hOk
                intro e he
                rcases List.mem_append.mp he with hHere | hInSub
                · rw [List.mem_singleton.mp hHere]
                  simp [evalHolLin, evalLinTerms]; omega
                · exact ih arg sub hSub e hInSub
              | some hi =>
                simp only [hB, hk, Except.ok.injEq] at hOk
                subst hOk
                intro e he
                have hHi := hHi hi rfl
                rcases List.mem_append.mp he with hHere | hInSub
                · rcases List.mem_cons.mp hHere with rfl | hHere
                  · simp [evalHolLin, evalLinTerms]; omega
                  · rw [List.mem_singleton.mp hHere]
                    simp [evalHolLin, evalLinTerms]; omega
                · exact ih arg sub hSub e hInSub
      | _ =>
        simp only [collectNonNegAtomsChecked, bind, Except.bind] at hOk
        split at hOk
        · cases hOk
        · rename_i rf hf
          split at hOk
          · cases hOk
          · rename_i ra ha
            simp only [Except.ok.injEq] at hOk; subst hOk
            intro e he
            rcases List.mem_append.mp he with h1 | h2
            · exact ih _ rf hf e h1
            · exact ih arg ra ha e h2
    | eq f a | and f a | or f a | imp f a
    | add f a | sub f a | mul f a | ediv f a | emod f a | lt f a | le f a =>
      simp only [collectNonNegAtomsChecked, bind, Except.bind] at hOk
      cases hf : collectNonNegAtomsChecked fuel' f with
      | error _ => simp [hf] at hOk
      | ok rf =>
        simp only [hf] at hOk
        cases ha : collectNonNegAtomsChecked fuel' a with
        | error _ => simp [ha] at hOk
        | ok ra =>
          simp only [ha, Except.ok.injEq] at hOk; subst hOk
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact ih f rf hf e h1
          · exact ih a ra ha e h2
    | not a | neg a =>
      simp only [collectNonNegAtomsChecked] at hOk
      exact ih a res hOk
    | ite c t1 t2 =>
      simp only [collectNonNegAtomsChecked, bind, Except.bind] at hOk
      cases hc : collectNonNegAtomsChecked fuel' c with
      | error _ => simp [hc] at hOk
      | ok rc =>
        simp only [hc] at hOk
        cases h1 : collectNonNegAtomsChecked fuel' t1 with
        | error _ => simp [h1] at hOk
        | ok r1 =>
          simp only [h1] at hOk
          cases h2 : collectNonNegAtomsChecked fuel' t2 with
          | error _ => simp [h2] at hOk
          | ok r2 =>
            simp only [h2, Except.ok.injEq] at hOk; subst hOk
            intro e he
            rcases List.mem_append.mp he with h12 | h3
            · rcases List.mem_append.mp h12 with hA | hB
              · exact ih c rc hc e hA
              · exact ih t1 r1 h1 e hB
            · exact ih t2 r2 h2 e h3
    | ctorApp _ _ args _ =>
      simp only [collectNonNegAtomsChecked] at hOk
      have hFold : ∀ (xs : List HolTerm) (acc out : List HolLin),
          (∀ e ∈ acc, evalHolLin M.valInt e ≤ 0) ->
          xs.foldlM (fun acc a => do .ok (acc ++ (<- collectNonNegAtomsChecked fuel' a))) acc = .ok out ->
          ∀ e ∈ out, evalHolLin M.valInt e ≤ 0 := by
        intro xs
        induction xs with
        | nil =>
          intro acc out hAcc hF
          simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
          subst hF; exact hAcc
        | cons x0 xrest ihX =>
          intro acc out hAcc hF
          simp only [List.foldlM_cons, bind, Except.bind] at hF
          cases hx : collectNonNegAtomsChecked fuel' x0 with
          | error _ => simp [hx] at hF
          | ok rx =>
            simp only [hx] at hF
            apply ihX (acc ++ rx) out _ hF
            intro e he
            rcases List.mem_append.mp he with hA | hB
            · exact hAcc e hA
            · exact ih x0 rx hx e hB
      exact hFold args [] res (fun _ h => by cases h) hOk
    | _ =>
      simp only [collectNonNegAtomsChecked, Except.ok.injEq] at hOk
      subst hOk; intro _ h; cases h

private theorem collectMulTerms_is_mul (fuel : Nat) (t : HolTerm) :
    ∀ item ∈ collectMulTerms fuel t, item.1 = .mul item.2.1 item.2.2 := by
  induction fuel generalizing t with
  | zero => intro _ h; cases h
  | succ fuel' ih =>
    cases t with
    | mul a b =>
      simp only [collectMulTerms]
      intro item h
      cases h with
      | head => rfl
      | tail _ ht =>
        rcases List.mem_append.mp ht with h1 | h2
        · exact ih a item h1
        · exact ih b item h2
    | ite c t1 t2 =>
      simp only [collectMulTerms]
      intro item h
      rcases List.mem_append.mp h with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact ih c item h1
        · exact ih t1 item h2
      · exact ih t2 item h3
    | app f a | eq f a | and f a | or f a | imp f a
    | add f a | sub f a | ediv f a | emod f a | lt f a | le f a =>
      simp only [collectMulTerms]
      intro item h
      rcases List.mem_append.mp h with h1 | h2
      · exact ih f item h1
      · exact ih a item h2
    | not a | neg a =>
      simp only [collectMulTerms]
      exact ih a
    | _ =>
      simp only [collectMulTerms]
      intro _ h; cases h

private theorem argProvablyInI64_sound (M : HolArithModel) (les : List HolLin) (arg : HolTerm)
    (hLes : ∀ e ∈ les, evalHolLin M.valInt e ≤ 0)
    (hOk : argProvablyInI64 les arg = true) :
    ∃ la, termToHolLinChecked 64 arg = .ok la ∧ inI64Range (evalHolLin M.valInt la) = true := by
  unfold argProvablyInI64 at hOk
  cases hla : termToHolLinChecked 64 arg with
  | error _ => simp [hla] at hOk
  | ok la =>
    simp only [hla] at hOk
    cases hc : holLinIsConst la with
    | some c =>
      simp only [hc] at hOk
      exact ⟨la, rfl, by rw [evalHolLin_isConst M.valInt hc]; exact hOk⟩
    | none =>
      simp only [hc] at hOk
      cases hts : la.terms with
      | nil => simp [hts] at hOk
      | cons p rest =>
        cases rest with
        | cons _ _ => simp [hts] at hOk
        | nil =>
          rcases p with ⟨k, coeff⟩
          cases hCoeff : coeff == 1 with
          | false =>
            have hNe : coeff ≠ 1 := fun h => by subst h; simp at hCoeff
            simp only [hts] at hOk
            split at hOk
            · rename_i heq; injection heq with h1 _; exact absurd (Prod.mk.inj h1).2 hNe
            · cases hOk
          | true =>
            have hC1 : coeff = 1 := eq_of_beq hCoeff
            subst hC1
            simp only [hts] at hOk
            split at hOk
            · rename_i hConst0
              have hC0 : la.const = 0 := eq_of_beq hConst0
              cases hB : getHolLinBounds les k with
              | mk lo? hi? =>
                simp only [hB] at hOk
                cases lo? with
                | none => simp at hOk
                | some lo =>
                  cases hi? with
                  | none => simp at hOk
                  | some hi =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
                    have ⟨hLo, hHi⟩ := getHolLinBounds_sound M.valInt les k hLes
                    rw [hB] at hLo hHi
                    have hVal : evalHolLin M.valInt la = M.valInt k := by
                      simp [evalHolLin, hC0, hts, evalLinTerms]
                    refine ⟨la, rfl, ?_⟩
                    unfold inI64Range
                    rw [decide_eq_true_eq, hVal]
                    have h1 := hLo lo rfl
                    have h2 := hHi hi rfl
                    omega
            · cases hOk

private theorem collectDivModTerms_spec (fuel : Nat) (t : HolTerm) :
    ∀ item ∈ collectDivModTerms fuel t,
      (item.2.1 = false ∧ item.1 = .ediv item.2.2.1 item.2.2.2) ∨
      (item.2.1 = true ∧ item.1 = .emod item.2.2.1 item.2.2.2) := by
  induction fuel generalizing t with
  | zero => intro item h; cases h
  | succ fuel' ih =>
    intro item h
    unfold collectDivModTerms at h
    cases t with
    | ediv a b =>
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with (rfl | h1) | h2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact ih a item h1
      · exact ih b item h2
    | emod a b =>
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with (rfl | h1) | h2
      · exact Or.inr ⟨rfl, rfl⟩
      · exact ih a item h1
      · exact ih b item h2
    | app f a | eq f a | and f a | or f a | imp f a
    | add f a | sub f a | mul f a | lt f a | le f a =>
      simp only [List.mem_append] at h
      rcases h with h1 | h2
      · exact ih f item h1
      · exact ih a item h2
    | not a | neg a => exact ih a item h
    | ite c t1 t2 =>
      simp only [List.mem_append] at h
      rcases h with (h1 | h2) | h3
      · exact ih c item h1
      · exact ih t1 item h2
      · exact ih t2 item h3
    | _ => cases h

private theorem getLinBounds_sound (val : String -> Int) (les : List HolLin) (l : HolLin)
    (hLes : ∀ e ∈ les, evalHolLin val e ≤ 0) :
    (∀ lo, (getLinBounds les l).1 = some lo -> lo ≤ evalHolLin val l) ∧
    (∀ hi, (getLinBounds les l).2 = some hi -> evalHolLin val l ≤ hi) := by
  unfold getLinBounds evalHolLin
  cases hT : l.terms with
  | nil =>
    simp only [evalLinTerms, Int.add_zero]
    exact ⟨fun lo h => by injection h with h; omega, fun hi h => by injection h with h; omega⟩
  | cons p rest =>
    cases rest with
    | nil =>
      rcases p with ⟨k, c⟩
      simp only [evalLinTerms, Int.add_zero]
      by_cases hC0 : c = 0
      · subst hC0; simp only [beq_self_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero]
        exact ⟨fun lo h => by injection h with h; omega, fun hi h => by injection h with h; omega⟩
      · have hC0b : (c == 0) = false := by cases h : (c == 0) with | false => rfl | true => exact absurd (eq_of_beq h) hC0
        simp only [hC0b, Bool.false_eq_true, ↓reduceIte]
        have ⟨hLoK, hHiK⟩ := getHolLinBounds_sound val les k hLes
        cases hB : getHolLinBounds les k with
        | mk lo? hi? =>
          rw [hB] at hLoK hHiK
          by_cases hPos : c > 0
          · simp only [hPos, ↓reduceIte]
            constructor
            · intro lo hEq
              cases lo? with
              | none => cases hEq
              | some lo0 =>
                simp only [Option.map_some, Option.some.injEq] at hEq
                have hLe := hLoK lo0 rfl
                have hMul := Int.mul_le_mul_of_nonneg_left hLe (show (0 : Int) ≤ c by omega)
                omega
            · intro hi hEq
              cases hi? with
              | none => cases hEq
              | some hi0 =>
                simp only [Option.map_some, Option.some.injEq] at hEq
                have hLe := hHiK hi0 rfl
                have hMul := Int.mul_le_mul_of_nonneg_left hLe (show (0 : Int) ≤ c by omega)
                omega
          · simp only [hPos, ↓reduceIte]
            have hNeg : c < 0 := by omega
            constructor
            · intro lo hEq
              cases hi? with
              | none => cases hEq
              | some hi0 =>
                simp only [Option.map_some, Option.some.injEq] at hEq
                have hLe := hHiK hi0 rfl
                have hMul := Int.mul_le_mul_of_nonneg_left hLe (show (0 : Int) ≤ -c by omega)
                have h1 : (-c) * val k = -(c * val k) := by rw [Int.neg_mul]
                have h2 : (-c) * hi0 = -(c * hi0) := by rw [Int.neg_mul]
                omega
            · intro hi hEq
              cases lo? with
              | none => cases hEq
              | some lo0 =>
                simp only [Option.map_some, Option.some.injEq] at hEq
                have hLe := hLoK lo0 rfl
                have hMul := Int.mul_le_mul_of_nonneg_left hLe (show (0 : Int) ≤ -c by omega)
                have h1 : (-c) * lo0 = -(c * lo0) := by rw [Int.neg_mul]
                have h2 : (-c) * val k = -(c * val k) := by rw [Int.neg_mul]
                omega
    | cons _ _ =>
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem ediv_nonneg_of_nonneg_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  have hId := ediv_emod_identity a b
  have hModLt := Int.emod_lt_of_pos a hb
  by_cases hLt : a / b < 0
  · have hLeNeg1 : a / b ≤ -1 := by omega
    have hMul := Int.mul_le_mul_of_nonneg_left hLeNeg1 (show (0 : Int) ≤ b by omega)
    omega
  · omega

private theorem ediv_le_self_of_nonneg_pos {a b : Int} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    a / b ≤ a := by
  have hId := ediv_emod_identity a b
  have hMod0 := Int.emod_nonneg a (show b ≠ 0 by omega)
  have hQ0 := ediv_nonneg_of_nonneg_pos ha (show 0 < b by omega)
  have hMul := Int.mul_le_mul_of_nonneg_right hb hQ0
  rw [Int.one_mul] at hMul
  omega

private theorem ediv_mono_of_pos {x y d : Int} (hd : 0 < d) (hxy : x ≤ y) :
    x / d ≤ y / d := by
  have hIx := ediv_emod_identity x d
  have hIy := ediv_emod_identity y d
  have hMx0 := Int.emod_nonneg x (show d ≠ 0 by omega)
  have hMyLt := Int.emod_lt_of_pos y hd
  by_cases hGt : y / d < x / d
  · have hStep : y / d + 1 ≤ x / d := by omega
    have hMul := Int.mul_le_mul_of_nonneg_left hStep (show (0 : Int) ≤ d by omega)
    rw [Int.mul_add, Int.mul_one] at hMul
    omega
  · omega

private theorem ediv_le_upper_of_pos_bounds {va vb hiA loB : Int}
    (hVa : va ≤ hiA) (hHiA : 0 ≤ hiA) (hLoB : 1 ≤ loB) (hVb : loB ≤ vb) :
    va / vb ≤ hiA / loB := by
  have hQHi0 := ediv_nonneg_of_nonneg_pos hHiA (show 0 < loB by omega)
  by_cases hQPos : va / vb ≤ 0
  · omega
  · have hQ0 : 0 ≤ va / vb := by omega
    have hIdV := ediv_emod_identity va vb
    have hModV0 := Int.emod_nonneg va (show vb ≠ 0 by omega)
    have hIdH := ediv_emod_identity hiA loB
    have hModHLt := Int.emod_lt_of_pos hiA (show 0 < loB by omega)
    have hMul1 := Int.mul_le_mul_of_nonneg_right hVb hQ0
    by_cases hGt : hiA / loB < va / vb
    · have hStep : hiA / loB + 1 ≤ va / vb := by omega
      have hMul2 := Int.mul_le_mul_of_nonneg_left hStep (show (0 : Int) ≤ loB by omega)
      rw [Int.mul_add, Int.mul_one] at hMul2
      omega
    · omega

private theorem refuteLeaf_sound (M : HolArithModel) (facts : ArithFacts)
    (hFacts : FactsSat M facts) :
    refuteFormulaList 0 [] facts = false := by
  unfold refuteFormulaList
  simp only [hFacts.1, Bool.false_eq_true, ↓reduceIte]
  have hPropFalse :
      (facts.posAtoms.any (fun p => facts.negAtoms.any (fun n => alphaEq 1024 p n))
      || facts.neqPairs.any (fun (a, b) => alphaEq 1024 a b)
      || facts.neqPairs.any (fun (a, b) =>
          facts.eqPairs.any (fun (x, y) =>
            (alphaEq 1024 a x && alphaEq 1024 b y) || (alphaEq 1024 a y && alphaEq 1024 b x)))) = false := by
    cases h : (facts.posAtoms.any (fun p => facts.negAtoms.any (fun n => alphaEq 1024 p n))
      || facts.neqPairs.any (fun (a, b) => alphaEq 1024 a b)
      || facts.neqPairs.any (fun (a, b) =>
          facts.eqPairs.any (fun (x, y) =>
            (alphaEq 1024 a x && alphaEq 1024 b y) || (alphaEq 1024 a y && alphaEq 1024 b x)))) with
    | false => rfl
    | true =>
      exfalso
      rcases Bool.or_eq_true_iff.mp h with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · rcases List.any_eq_true.mp h1 with ⟨p, hp, hpn⟩
          rcases List.any_eq_true.mp hpn with ⟨n, hn, hae⟩
          exact hFacts.2.2.2.2.1 n hn ((M.alpha_iff hae).mp (hFacts.2.2.2.1 p hp))
        · rcases List.any_eq_true.mp h2 with ⟨⟨a, b⟩, hab, hae⟩
          exact hFacts.2.2.2.2.2.2 (a, b) hab (M.eq_alpha hae)
      · rcases List.any_eq_true.mp h3 with ⟨⟨a, b⟩, hab, hEqs⟩
        rcases List.any_eq_true.mp hEqs with ⟨⟨x, y⟩, hxy, hOr⟩
        have hEqXY : M.holds (.eq x y) := hFacts.2.2.2.2.2.1 (x, y) hxy
        rcases Bool.or_eq_true_iff.mp hOr with hDir | hSwap
        · rcases Bool.and_eq_true_iff.mp hDir with ⟨hax, hby⟩
          exact hFacts.2.2.2.2.2.2 (a, b) hab (M.eq_congr_alpha hax hby hEqXY)
        · rcases Bool.and_eq_true_iff.mp hSwap with ⟨hay, hbx⟩
          exact hFacts.2.2.2.2.2.2 (a, b) hab (M.eq_congr_alpha hay hbx (M.eq_symm hEqXY))
  simp only [hPropFalse, Bool.false_eq_true, ↓reduceIte]
  let les1 := tightenHolLin (tightenHolLin facts.leZeros facts.neqZeros) facts.neqZeros
  have hLes1 : ∀ e ∈ les1, evalHolLin M.valInt e ≤ 0 :=
    tightenHolLin_sound M.valInt _ facts.neqZeros
      (tightenHolLin_sound M.valInt facts.leZeros facts.neqZeros hFacts.2.1 hFacts.2.2.1)
      hFacts.2.2.1
  have hClash1 : hasConstClash les1 = false := hasConstClash_sound M.valInt les1 hLes1
  change (if hasConstClash les1 then true else _) = false
  simp only [hClash1, Bool.false_eq_true, ↓reduceIte]
  have hFloatFalse :
      (facts.negAtoms.any fun na =>
        match na with
        | .app (.const "Float.isFinite" (.arrow .float .bool)) arg =>
          match arg with
          | .floatLit _ fv => !(fv.isNaN || fv.isInf)
          | .app (.const "Float.fromInt" (.arrow .int .float)) iArg => argProvablyInI64 les1 iArg
          | .app (.const "Float.neg" (.arrow .float .float)) inner
          | .app (.const "Float.abs" (.arrow .float .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner))
          | .app (.const "Float.sqrt" (.arrow .float .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner)) &&
            facts.posAtoms.any (fun p =>
              alphaEq 1024 p (.floatLe (.floatLit "0.0" 0.0) inner)
              || alphaEq 1024 p (.floatLt (.floatLit "0.0" 0.0) inner))
          | .app (.const "Float32.toFloat" (.arrow (.adt "Float32" []) .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner))
          | _ => false
        | .app (.const "Float32.isFinite" (.arrow (.adt "Float32" []) .bool)) arg =>
          match arg with
          | .app (.const "Float32.lit" (.arrow .float (.adt "Float32" []))) (.floatLit _ fv) =>
            !(fv.toFloat32.isNaN || fv.toFloat32.isInf)
          | .app (.const "Float32.fromInt" (.arrow .int (.adt "Float32" []))) iArg => argProvablyInI64 les1 iArg
          | .app (.const "Float32.neg" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner
          | .app (.const "Float32.abs" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner))
          | .app (.const "Float32.sqrt" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner)) &&
            facts.posAtoms.any (fun p =>
              alphaEq 1024 p (.float32Le (.float32Lit "0.0" 0.0) inner)
              || alphaEq 1024 p (.float32Lt (.float32Lit "0.0" 0.0) inner))
          | _ => false
        | _ => false) = false := by
    cases h : (facts.negAtoms.any fun na =>
        match na with
        | .app (.const "Float.isFinite" (.arrow .float .bool)) arg =>
          match arg with
          | .floatLit _ fv => !(fv.isNaN || fv.isInf)
          | .app (.const "Float.fromInt" (.arrow .int .float)) iArg => argProvablyInI64 les1 iArg
          | .app (.const "Float.neg" (.arrow .float .float)) inner
          | .app (.const "Float.abs" (.arrow .float .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner))
          | .app (.const "Float.sqrt" (.arrow .float .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner)) &&
            facts.posAtoms.any (fun p =>
              alphaEq 1024 p (.floatLe (.floatLit "0.0" 0.0) inner)
              || alphaEq 1024 p (.floatLt (.floatLit "0.0" 0.0) inner))
          | .app (.const "Float32.toFloat" (.arrow (.adt "Float32" []) .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner))
          | _ => false
        | .app (.const "Float32.isFinite" (.arrow (.adt "Float32" []) .bool)) arg =>
          match arg with
          | .app (.const "Float32.lit" (.arrow .float (.adt "Float32" []))) (.floatLit _ fv) =>
            !(fv.toFloat32.isNaN || fv.toFloat32.isInf)
          | .app (.const "Float32.fromInt" (.arrow .int (.adt "Float32" []))) iArg => argProvablyInI64 les1 iArg
          | .app (.const "Float32.neg" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner
          | .app (.const "Float32.abs" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner))
          | .app (.const "Float32.sqrt" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner)) &&
            facts.posAtoms.any (fun p =>
              alphaEq 1024 p (.float32Le (.float32Lit "0.0" 0.0) inner)
              || alphaEq 1024 p (.float32Lt (.float32Lit "0.0" 0.0) inner))
          | _ => false
        | _ => false) with
    | false => rfl
    | true =>
      exfalso
      rcases List.any_eq_true.mp h with ⟨na, hnaIn, hnaHit⟩
      have hNotNa : ¬M.holds na := hFacts.2.2.2.2.1 na hnaIn
      split at hnaHit
      · rename_i arg
        split at hnaHit
        · rename_i raw fv
          exact hNotNa (M.floatLit_finite hnaHit)
        · rename_i iArg
          obtain ⟨la, hla, hInI64⟩ := argProvablyInI64_sound M les1 iArg hLes1 hnaHit
          exact hNotNa (M.floatFromInt_finite hla hInI64)
        · rename_i inner
          rcases List.any_eq_true.mp hnaHit with ⟨p, hpIn, hpEq⟩
          have hFin : M.holds (.isFinite inner) := (M.alpha_iff hpEq).mp (hFacts.2.2.2.1 p hpIn)
          exact hNotNa (M.floatNeg_finite hFin)
        · rename_i inner
          rcases List.any_eq_true.mp hnaHit with ⟨p, hpIn, hpEq⟩
          have hFin : M.holds (.isFinite inner) := (M.alpha_iff hpEq).mp (hFacts.2.2.2.1 p hpIn)
          exact hNotNa (M.floatAbs_finite hFin)
        · rename_i inner
          rcases Bool.and_eq_true_iff.mp hnaHit with ⟨hFinAny, hGeAny⟩
          rcases List.any_eq_true.mp hFinAny with ⟨p1, hp1In, hp1Eq⟩
          rcases List.any_eq_true.mp hGeAny with ⟨p2, hp2In, hp2Or⟩
          have hFin : M.holds (.isFinite inner) := (M.alpha_iff hp1Eq).mp (hFacts.2.2.2.1 p1 hp1In)
          have hGe : M.holds (.floatLe (.floatLit "0.0" 0.0) inner) ∨
                     M.holds (.floatLt (.floatLit "0.0" 0.0) inner) := by
            rcases Bool.or_eq_true_iff.mp hp2Or with hLe | hLt
            · exact Or.inl ((M.alpha_iff hLe).mp (hFacts.2.2.2.1 p2 hp2In))
            · exact Or.inr ((M.alpha_iff hLt).mp (hFacts.2.2.2.1 p2 hp2In))
          exact hNotNa (M.floatSqrt_finite hFin hGe)
        · rcases List.any_eq_true.mp hnaHit with ⟨p, hpIn, hpEq⟩
          exact hNotNa (M.float32ToFloat_finite ((M.alpha_iff hpEq).mp (hFacts.2.2.2.1 p hpIn)))
        · cases hnaHit
      · split at hnaHit
        · exact hNotNa (M.float32Lit_finite hnaHit)
        · obtain ⟨la, hla, hInI64⟩ := argProvablyInI64_sound M les1 _ hLes1 hnaHit
          exact hNotNa (M.float32FromInt_finite hla hInI64)
        · rcases List.any_eq_true.mp hnaHit with ⟨p, hpIn, hpEq⟩
          exact hNotNa (M.float32Neg_finite ((M.alpha_iff hpEq).mp (hFacts.2.2.2.1 p hpIn)))
        · rcases List.any_eq_true.mp hnaHit with ⟨p, hpIn, hpEq⟩
          exact hNotNa (M.float32Abs_finite ((M.alpha_iff hpEq).mp (hFacts.2.2.2.1 p hpIn)))
        · rename_i inner
          rcases Bool.and_eq_true_iff.mp hnaHit with ⟨hFinAny, hGeAny⟩
          rcases List.any_eq_true.mp hFinAny with ⟨p1, hp1In, hp1Eq⟩
          rcases List.any_eq_true.mp hGeAny with ⟨p2, hp2In, hp2Or⟩
          refine hNotNa (M.float32Sqrt_finite ((M.alpha_iff hp1Eq).mp (hFacts.2.2.2.1 p1 hp1In)) ?_)
          rcases Bool.or_eq_true_iff.mp hp2Or with hLe | hLt
          · exact Or.inl ((M.alpha_iff hLe).mp (hFacts.2.2.2.1 p2 hp2In))
          · exact Or.inr ((M.alpha_iff hLt).mp (hFacts.2.2.2.1 p2 hp2In))
        · cases hnaHit
      · cases hnaHit
  change (if (facts.negAtoms.any fun na =>
        match na with
        | .app (.const "Float.isFinite" (.arrow .float .bool)) arg =>
          match arg with
          | .floatLit _ fv => !(fv.isNaN || fv.isInf)
          | .app (.const "Float.fromInt" (.arrow .int .float)) iArg => argProvablyInI64 les1 iArg
          | .app (.const "Float.neg" (.arrow .float .float)) inner
          | .app (.const "Float.abs" (.arrow .float .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner))
          | .app (.const "Float.sqrt" (.arrow .float .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner)) &&
            facts.posAtoms.any (fun p =>
              alphaEq 1024 p (.floatLe (.floatLit "0.0" 0.0) inner)
              || alphaEq 1024 p (.floatLt (.floatLit "0.0" 0.0) inner))
          | .app (.const "Float32.toFloat" (.arrow (.adt "Float32" []) .float)) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner))
          | _ => false
        | .app (.const "Float32.isFinite" (.arrow (.adt "Float32" []) .bool)) arg =>
          match arg with
          | .app (.const "Float32.lit" (.arrow .float (.adt "Float32" []))) (.floatLit _ fv) =>
            !(fv.toFloat32.isNaN || fv.toFloat32.isInf)
          | .app (.const "Float32.fromInt" (.arrow .int (.adt "Float32" []))) iArg => argProvablyInI64 les1 iArg
          | .app (.const "Float32.neg" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner
          | .app (.const "Float32.abs" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner))
          | .app (.const "Float32.sqrt" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
            facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite32 inner)) &&
            facts.posAtoms.any (fun p =>
              alphaEq 1024 p (.float32Le (.float32Lit "0.0" 0.0) inner)
              || alphaEq 1024 p (.float32Lt (.float32Lit "0.0" 0.0) inner))
          | _ => false
        | _ => false) then true else _) = false
  simp only [hFloatFalse, Bool.false_eq_true, ↓reduceIte]
  let mulTerms := (facts.posAtoms ++ facts.negAtoms).foldl (fun acc t => acc ++ collectMulTerms 64 t) []
  have hMulAll : ∀ item ∈ mulTerms, item.1 = .mul item.2.1 item.2.2 := by
    have hGen : ∀ (ts : List HolTerm) (acc : List (HolTerm × HolTerm × HolTerm)),
        (∀ item ∈ acc, item.1 = .mul item.2.1 item.2.2) ->
        ∀ item ∈ ts.foldl (fun acc t => acc ++ collectMulTerms 64 t) acc,
          item.1 = .mul item.2.1 item.2.2 := by
      intro ts
      induction ts with
      | nil => intro acc hAcc; exact hAcc
      | cons t0 trest ihT =>
        intro acc hAcc
        simp only [List.foldl_cons]
        apply ihT
        intro item hMem
        rcases List.mem_append.mp hMem with h1 | h2
        · exact hAcc item h1
        · exact collectMulTerms_is_mul 64 t0 item h2
    exact hGen (facts.posAtoms ++ facts.negAtoms) [] (fun _ h => by cases h)
  have hMulStep : ∀ (items : List (HolTerm × HolTerm × HolTerm)) (acc : List HolLin),
      (∀ item ∈ items, item.1 = .mul item.2.1 item.2.2) ->
      (∀ e ∈ acc, evalHolLin M.valInt e ≤ 0) ->
      ∀ e ∈ items.foldl (fun acc (mt, a, b) =>
        match termToHolLinChecked 64 a, termToHolLinChecked 64 b, holTermKeyChecked 1024 mt with
        | .ok la, .ok lb, .ok k =>
          match la.terms, lb.terms with
          | [(ka, 1)], [(kb, 1)] =>
            if la.const == 0 && lb.const == 0 then
              let (loA?, hiA?) := getHolLinBounds acc ka
              let (loB?, hiB?) := getHolLinBounds acc kb
              match loA?, hiA?, loB?, hiB? with
              | some loA, some hiA, some loB, some hiB =>
                let p1 := loA * loB
                let p2 := loA * hiB
                let p3 := hiA * loB
                let p4 := hiA * hiB
                let mn := min (min p1 p2) (min p3 p4)
                let mx := max (max p1 p2) (max p3 p4)
                { const := mn, terms := [(k, -1)] } :: { const := -mx, terms := [(k, 1)] } :: acc
              | _, _, _, _ => acc
            else acc
          | _, _ => acc
        | _, _, _ => acc) acc, evalHolLin M.valInt e ≤ 0 := by
    intro items
    induction items with
    | nil => intro acc _ hAcc; exact hAcc
    | cons it0 itRest ihI =>
      intro acc hItems hAcc
      rcases it0 with ⟨mt, a, b⟩
      have hMt : mt = .mul a b := hItems (mt, a, b) (List.Mem.head _)
      simp only [List.foldl_cons]
      apply ihI _ (fun x hx => hItems x (List.Mem.tail _ hx))
      cases hla : termToHolLinChecked 64 a with
      | error _ => exact hAcc
      | ok la =>
        cases hlb : termToHolLinChecked 64 b with
        | error _ => exact hAcc
        | ok lb =>
          cases hk : holTermKeyChecked 1024 mt with
          | error _ => exact hAcc
          | ok k =>
            dsimp only
            split
            · rename_i ka kb hTa hTb
              split
              · rename_i hZeros
                rcases Bool.and_eq_true_iff.mp hZeros with ⟨hZa, hZb⟩
                have hCa : la.const = 0 := eq_of_beq hZa
                have hCb : lb.const = 0 := eq_of_beq hZb
                have hLaEq : la = { const := 0, terms := [(ka, 1)] } := by
                  rcases la with ⟨c0, t0⟩
                  simp only at hCa hTa
                  rw [hCa, hTa]
                have hLbEq : lb = { const := 0, terms := [(kb, 1)] } := by
                  rcases lb with ⟨c0, t0⟩
                  simp only at hCb hTb
                  rw [hCb, hTb]
                cases hBA : getHolLinBounds acc ka with
                | mk loA? hiA? =>
                  cases hBB : getHolLinBounds acc kb with
                  | mk loB? hiB? =>
                    dsimp only
                    cases loA? with
                    | none => exact hAcc
                    | some loA =>
                      cases hiA? with
                      | none => exact hAcc
                      | some hiA =>
                        cases loB? with
                        | none => exact hAcc
                        | some loB =>
                          cases hiB? with
                          | none => exact hAcc
                          | some hiB =>
                            have ⟨hLoA, hHiA⟩ := getHolLinBounds_sound M.valInt acc ka hAcc
                            have ⟨hLoB, hHiB⟩ := getHolLinBounds_sound M.valInt acc kb hAcc
                            rw [hBA] at hLoA hHiA
                            rw [hBB] at hLoB hHiB
                            have hProd := interval_mul_bounds_sound
                              (hLoA loA rfl) (hHiA hiA rfl) (hLoB loB rfl) (hHiB hiB rfl)
                            rw [hMt] at hk
                            have hCoh := M.mul_coherent hla hLaEq hlb hLbEq hk
                            intro e he
                            cases he with
                            | head =>
                              simp only [evalHolLin, evalLinTerms, hCoh]
                              have := hProd.1; omega
                            | tail _ he2 =>
                              cases he2 with
                              | head =>
                                simp only [evalHolLin, evalLinTerms, hCoh]
                                have := hProd.2; omega
                              | tail _ he3 => exact hAcc e he3
              · exact hAcc
            · exact hAcc
  have hLesWithMul := hMulStep mulTerms les1 hMulAll hLes1
  have hDivModAll : ∀ item ∈ (facts.posAtoms ++ facts.negAtoms).foldl
      (fun acc t => acc ++ collectDivModTerms 64 t) [],
      (item.2.1 = false ∧ item.1 = .ediv item.2.2.1 item.2.2.2) ∨
      (item.2.1 = true ∧ item.1 = .emod item.2.2.1 item.2.2.2) := by
    have hGen : ∀ (ts : List HolTerm) (acc : List (HolTerm × Bool × HolTerm × HolTerm)),
        (∀ item ∈ acc, (item.2.1 = false ∧ item.1 = .ediv item.2.2.1 item.2.2.2) ∨
                       (item.2.1 = true ∧ item.1 = .emod item.2.2.1 item.2.2.2)) ->
        ∀ item ∈ ts.foldl (fun a t => a ++ collectDivModTerms 64 t) acc,
          (item.2.1 = false ∧ item.1 = .ediv item.2.2.1 item.2.2.2) ∨
          (item.2.1 = true ∧ item.1 = .emod item.2.2.1 item.2.2.2) := by
      intro ts
      induction ts with
      | nil => intro acc hAcc; exact hAcc
      | cons t0 trest ihT =>
        intro acc hAcc
        simp only [List.foldl_cons]
        apply ihT
        intro item hMem
        rcases List.mem_append.mp hMem with h1 | h2
        · exact hAcc item h1
        · exact collectDivModTerms_spec 64 t0 item h2
    exact hGen (facts.posAtoms ++ facts.negAtoms) [] (fun _ h => by cases h)
  have hDivModStep : ∀ (items : List (HolTerm × Bool × HolTerm × HolTerm)) (acc : List HolLin),
      (∀ item ∈ items, (item.2.1 = false ∧ item.1 = .ediv item.2.2.1 item.2.2.2) ∨
                       (item.2.1 = true ∧ item.1 = .emod item.2.2.1 item.2.2.2)) ->
      (∀ e ∈ acc, evalHolLin M.valInt e ≤ 0) ->
      ∀ e ∈ items.foldl (fun acc (dt, isMod, a, b) =>
        match termToHolLinChecked 64 a, termToHolLinChecked 64 b, holTermKeyChecked 1024 dt with
        | .ok la, .ok lb, .ok k =>
          let (loA?, hiA?) := getLinBounds acc la
          let (loB?, hiB?) := getLinBounds acc lb
          match loB? with
          | some loB =>
            if loB >= 1 then
              if isMod then
                let acc1 := { const := 0, terms := [(k, -1)] } ::
                  holLinAdd { const := 1, terms := [(k, 1)] } (holLinNeg lb) :: acc
                match hiB? with
                | some hiB => { const := -(hiB - 1), terms := [(k, 1)] } :: acc1
                | none => acc1
              else
                let acc1 :=
                  match loA? with
                  | some loA =>
                    if loA >= 0 then
                      { const := 0, terms := [(k, -1)] } ::
                      holLinAdd { const := 0, terms := [(k, 1)] } (holLinNeg la) :: acc
                    else acc
                  | none => acc
                let acc2 :=
                  match loA?, hiB? with
                  | some loA, some hiB =>
                    if loB == hiB then
                      { const := Int.ediv loA loB, terms := [(k, -1)] } :: acc1
                    else acc1
                  | _, _ => acc1
                match hiA?, hiB? with
                | some hiA, some hiB =>
                  if loB == hiB then
                    { const := -(Int.ediv hiA loB), terms := [(k, 1)] } :: acc2
                  else if hiA >= 0 then
                    { const := -(Int.ediv hiA loB), terms := [(k, 1)] } :: acc2
                  else acc2
                | some hiA, none =>
                  if hiA >= 0 then
                    { const := -(Int.ediv hiA loB), terms := [(k, 1)] } :: acc2
                  else acc2
                | none, _ => acc2
            else acc
          | none => acc
        | _, _, _ => acc) acc, evalHolLin M.valInt e ≤ 0 := by
    intro items
    induction items with
    | nil => intro acc _ hAcc; exact hAcc
    | cons it0 itRest ihI =>
      intro acc hItems hAcc
      rcases it0 with ⟨dt, isMod, a, b⟩
      have hIt := hItems (dt, isMod, a, b) (List.Mem.head _)
      simp only [List.foldl_cons]
      apply ihI _ (fun x hx => hItems x (List.Mem.tail _ hx))
      cases hla : termToHolLinChecked 64 a with
      | error _ => exact hAcc
      | ok la =>
        cases hlb : termToHolLinChecked 64 b with
        | error _ => exact hAcc
        | ok lb =>
          cases hk : holTermKeyChecked 1024 dt with
          | error _ => exact hAcc
          | ok k =>
            dsimp only
            have ⟨hLoA, hHiA⟩ := getLinBounds_sound M.valInt acc la hAcc
            have ⟨hLoB, hHiB⟩ := getLinBounds_sound M.valInt acc lb hAcc
            cases hBA : getLinBounds acc la with
            | mk loA? hiA? =>
              cases hBB : getLinBounds acc lb with
              | mk loB? hiB? =>
                rw [hBA] at hLoA hHiA
                rw [hBB] at hLoB hHiB
                dsimp only
                cases loB? with
                | none => exact hAcc
                | some loB =>
                  dsimp only
                  by_cases hLoB1 : loB ≥ 1
                  · simp only [hLoB1, ↓reduceIte]
                    have hVbGe : loB ≤ evalHolLin M.valInt lb := hLoB loB rfl
                    have hVbPos : 0 < evalHolLin M.valInt lb := by omega
                    have hVbNz : evalHolLin M.valInt lb ≠ 0 := by omega
                    cases isMod with
                    | true =>
                      simp only [↓reduceIte]
                      have hDt : dt = .emod a b := by
                        rcases hIt with ⟨hF, _⟩ | ⟨_, hEq⟩
                        · cases hF
                        · exact hEq
                      rw [hDt] at hk
                      have hCoh := M.emod_coherent hla hlb hk hVbNz
                      have hMod0 := Int.emod_nonneg (evalHolLin M.valInt la) hVbNz
                      have hModLt := Int.emod_lt_of_pos (evalHolLin M.valInt la) hVbPos
                      have hAcc1 : ∀ e ∈ (({ const := 0, terms := [(k, -1)] } : HolLin) ::
                          holLinAdd { const := 1, terms := [(k, 1)] } (holLinNeg lb) :: acc),
                          evalHolLin M.valInt e ≤ 0 := by
                        intro e he
                        cases he with
                        | head =>
                          simp only [evalHolLin, evalLinTerms]; rw [hCoh]; omega
                        | tail _ he2 =>
                          cases he2 with
                          | head =>
                            rw [evalHolLin_add, evalHolLin_neg]
                            have h1 : evalHolLin M.valInt { const := 1, terms := [(k, 1)] } = 1 + M.valInt k := by
                              simp only [evalHolLin, evalLinTerms]; omega
                            rw [h1, hCoh]; omega
                          | tail _ he3 => exact hAcc e he3
                      cases hiB? with
                      | none => exact hAcc1
                      | some hiB =>
                        have hVbLe := hHiB hiB rfl
                        intro e he
                        cases he with
                        | head =>
                          simp only [evalHolLin, evalLinTerms]; rw [hCoh]; omega
                        | tail _ he2 => exact hAcc1 e he2
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hDt : dt = .ediv a b := by
                        rcases hIt with ⟨_, hEq⟩ | ⟨hT, _⟩
                        · exact hEq
                        · cases hT
                      rw [hDt] at hk
                      have hCoh := M.ediv_coherent hla hlb hk hVbNz
                      let acc1 : List HolLin := match loA? with
                        | some loA =>
                          if loA ≥ 0 then
                            ({ const := 0, terms := [(k, -1)] } : HolLin) ::
                            holLinAdd { const := 0, terms := [(k, 1)] } (holLinNeg la) :: acc
                          else acc
                        | none => acc
                      have hAcc1 : ∀ e ∈ acc1, evalHolLin M.valInt e ≤ 0 := by
                        dsimp only [acc1]
                        cases loA? with
                        | none => exact hAcc
                        | some loA =>
                          dsimp only
                          by_cases hLoA0 : loA ≥ 0
                          · simp only [hLoA0, ↓reduceIte]
                            have hVaGe := hLoA loA rfl
                            have hVa0 : 0 ≤ evalHolLin M.valInt la := by omega
                            have hVb1 : 1 ≤ evalHolLin M.valInt lb := by omega
                            have hDiv0 := ediv_nonneg_of_nonneg_pos hVa0 hVbPos
                            have hDivLe := ediv_le_self_of_nonneg_pos hVa0 hVb1
                            intro e he
                            cases he with
                            | head =>
                              have hE : evalHolLin M.valInt { const := 0, terms := [(k, -1)] } = -M.valInt k := by
                                simp only [evalHolLin, evalLinTerms]; omega
                              rw [hE, hCoh]; omega
                            | tail _ he2 =>
                              cases he2 with
                              | head =>
                                rw [evalHolLin_add, evalHolLin_neg]
                                have h1 : evalHolLin M.valInt { const := 0, terms := [(k, 1)] } = M.valInt k := by
                                  simp only [evalHolLin, evalLinTerms]; omega
                                rw [h1, hCoh]; omega
                              | tail _ he3 => exact hAcc e he3
                          · simp only [hLoA0, ↓reduceIte]; exact hAcc
                      let acc2 : List HolLin := match loA?, hiB? with
                        | some loA, some hiB =>
                          if loB == hiB then
                            ({ const := Int.ediv loA loB, terms := [(k, -1)] } : HolLin) :: acc1
                          else acc1
                        | _, _ => acc1
                      have hAcc2 : ∀ e ∈ acc2, evalHolLin M.valInt e ≤ 0 := by
                        dsimp only [acc2]
                        cases loA? with
                        | none => exact hAcc1
                        | some loA =>
                          cases hiB? with
                          | none => exact hAcc1
                          | some hiB =>
                            by_cases hEqB : loB = hiB
                            · subst hEqB
                              simp only [beq_self_eq_true, ↓reduceIte]
                              have hVaGe := hLoA loA rfl
                              have hVbLe := hHiB loB rfl
                              have hVbEq : evalHolLin M.valInt lb = loB := by omega
                              have hMono := ediv_mono_of_pos (show 0 < loB by omega) hVaGe
                              intro e he
                              cases he with
                              | head =>
                                have hE : evalHolLin M.valInt { const := Int.ediv loA loB, terms := [(k, -1)] } = loA / loB - M.valInt k := by
                                  simp only [evalHolLin, evalLinTerms]; change loA / loB + ((-1) * M.valInt k + 0) = _; omega
                                rw [hE, hCoh, hVbEq]; omega
                              | tail _ he2 => exact hAcc1 e he2
                            · have hEqBf : (loB == hiB) = false := by
                                cases h : (loB == hiB) with | false => rfl | true => exact absurd (eq_of_beq h) hEqB
                              simp only [hEqBf, Bool.false_eq_true, ↓reduceIte]; exact hAcc1
                      have hStep3 : ∀ (base : List HolLin), (∀ e ∈ base, evalHolLin M.valInt e ≤ 0) ->
                          ∀ e ∈ (match hiA?, hiB? with
                            | some hiA, some hiB =>
                              if loB == hiB then ({ const := -(Int.ediv hiA loB), terms := [(k, 1)] } : HolLin) :: base
                              else if hiA ≥ 0 then ({ const := -(Int.ediv hiA loB), terms := [(k, 1)] } : HolLin) :: base
                              else base
                            | some hiA, none =>
                              if hiA ≥ 0 then ({ const := -(Int.ediv hiA loB), terms := [(k, 1)] } : HolLin) :: base
                              else base
                            | none, _ => base), evalHolLin M.valInt e ≤ 0 := by
                        intro base hBase
                        cases hHiAEq : hiA? with
                        | none => exact hBase
                        | some hiA =>
                          have hVaLe := hHiA hiA hHiAEq
                          cases hHiBEq : hiB? with
                          | some hiB =>
                            by_cases hEqB : loB = hiB
                            · subst hEqB
                              simp only [beq_self_eq_true, ↓reduceIte]
                              have hVbLe := hHiB loB hHiBEq
                              have hVbEq : evalHolLin M.valInt lb = loB := by omega
                              have hMono := ediv_mono_of_pos (show 0 < loB by omega) hVaLe
                              intro e he
                              cases he with
                              | head =>
                                have hE : evalHolLin M.valInt { const := -(Int.ediv hiA loB), terms := [(k, 1)] } = -(hiA / loB) + M.valInt k := by
                                  simp only [evalHolLin, evalLinTerms]; change -(hiA / loB) + (1 * M.valInt k + 0) = _; omega
                                rw [hE, hCoh, hVbEq]; omega
                              | tail _ he2 => exact hBase e he2
                            · have hEqBf : (loB == hiB) = false := by
                                cases h : (loB == hiB) with | false => rfl | true => exact absurd (eq_of_beq h) hEqB
                              simp only [hEqBf, Bool.false_eq_true, ↓reduceIte]
                              by_cases hHiA0 : hiA ≥ 0
                              · simp only [hHiA0, ↓reduceIte]
                                have hUp := ediv_le_upper_of_pos_bounds hVaLe (by omega) (by omega) hVbGe
                                intro e he
                                cases he with
                                | head =>
                                  have hE : evalHolLin M.valInt { const := -(Int.ediv hiA loB), terms := [(k, 1)] } = -(hiA / loB) + M.valInt k := by
                                    simp only [evalHolLin, evalLinTerms]; change -(hiA / loB) + (1 * M.valInt k + 0) = _; omega
                                  rw [hE, hCoh]; omega
                                | tail _ he2 => exact hBase e he2
                              · simp only [hHiA0, ↓reduceIte]; exact hBase
                          | none =>
                            by_cases hHiA0 : hiA ≥ 0
                            · simp only [hHiA0, ↓reduceIte]
                              have hUp := ediv_le_upper_of_pos_bounds hVaLe (by omega) (by omega) hVbGe
                              intro e he
                              cases he with
                              | head =>
                                have hE : evalHolLin M.valInt { const := -(Int.ediv hiA loB), terms := [(k, 1)] } = -(hiA / loB) + M.valInt k := by
                                  simp only [evalHolLin, evalLinTerms]; change -(hiA / loB) + (1 * M.valInt k + 0) = _; omega
                                rw [hE, hCoh]; omega
                              | tail _ he2 => exact hBase e he2
                            · simp only [hHiA0, ↓reduceIte]; exact hBase
                      have hFinal := hStep3 acc2 hAcc2
                      cases hiA? <;> cases hiB? <;> cases loA? <;> exact hFinal
                  · simp only [hLoB1, ↓reduceIte]; exact hAcc
  have hLesWithDivMod := hDivModStep _ _ hDivModAll hLesWithMul
  exact fmLoop_sound M.valInt facts.neqZeros _ _ hLesWithDivMod hFacts.2.2.1

private theorem holTy_beq_int {o : Option HolTy} (h : (o == some .int) = true) :
    o = some .int := by
  cases o with
  | none => cases h
  | some t => cases t <;> first | rfl | cases h

private theorem holTy_beq_bool {o : Option HolTy} (h : (o == some .bool) = true) :
    o = some .bool := by
  cases o with
  | none => cases h
  | some t => cases t <;> first | rfl | cases h

private def refuteEqBranch (bf' : Nat) (a b : HolTerm) (rest : List HolTerm) (st : ArithFacts) : Bool :=
  if holTermTy? 1024 a == some .int then
    match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
    | .ok la, .ok lb =>
      let diff := holLinSub la lb
      let f1 := addLeZero diff (addLeZero (holLinNeg diff) st)
      refuteFormulaList bf' rest { f1 with posAtoms := .eq a b :: f1.posAtoms, eqPairs := (a, b) :: f1.eqPairs }
    | _, _ =>
      refuteFormulaList bf' rest { st with posAtoms := .eq a b :: st.posAtoms, eqPairs := (a, b) :: st.eqPairs }
  else if holTermTy? 1024 a == some .bool then
    match b with
    | .boolLit true => refuteFormulaList bf' (a :: rest) { st with eqPairs := (a, b) :: st.eqPairs }
    | .boolLit false => refuteFormulaList bf' (.not a :: rest) { st with eqPairs := (a, b) :: st.eqPairs }
    | _ => refuteFormulaList bf' rest { st with posAtoms := .eq a b :: st.posAtoms, eqPairs := (a, b) :: st.eqPairs }
  else
    refuteFormulaList bf' rest { st with posAtoms := .eq a b :: st.posAtoms, eqPairs := (a, b) :: st.eqPairs }

private theorem refuteFormulaList_eq_branch (M : HolArithModel) (bf' : Nat)
    (a b : HolTerm) (rest : List HolTerm) (st : ArithFacts)
    (ih : ∀ (todo : List HolTerm) (facts : ArithFacts),
      (∀ f ∈ todo, M.holds f) -> FactsSat M facts -> refuteFormulaList bf' todo facts = false)
    (hCur : M.holds (.eq a b))
    (hRest : ∀ f ∈ rest, M.holds f)
    (hSt : FactsSat M st) :
    refuteEqBranch bf' a b rest st = false := by
  unfold refuteEqBranch
  have hAddPosEq : ∀ (f : ArithFacts), FactsSat M f ->
      FactsSat M { f with posAtoms := .eq a b :: f.posAtoms, eqPairs := (a, b) :: f.eqPairs } := by
    intro f hF
    refine ⟨hF.1, hF.2.1, hF.2.2.1, ?_, hF.2.2.2.2.1, ?_, hF.2.2.2.2.2.2⟩
    · intro x hx; cases hx with | head => exact hCur | tail _ ht => exact hF.2.2.2.1 x ht
    · intro x hx; cases hx with | head => exact hCur | tail _ ht => exact hF.2.2.2.2.2.1 x ht
  have hAddEq : ∀ (f : ArithFacts), FactsSat M f ->
      FactsSat M { f with eqPairs := (a, b) :: f.eqPairs } := by
    intro f hF
    refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, ?_, hF.2.2.2.2.2.2⟩
    intro x hx; cases hx with | head => exact hCur | tail _ ht => exact hF.2.2.2.2.2.1 x ht
  split
  · rename_i hInt
    have hIntEq : holTermTy? 1024 a = some .int := holTy_beq_int hInt
    cases hla : termToHolLinChecked 64 a with
    | error _ => exact ih rest _ hRest (hAddPosEq st hSt)
    | ok la =>
      cases hlb : termToHolLinChecked 64 b with
      | error _ => exact ih rest _ hRest (hAddPosEq st hSt)
      | ok lb =>
        have hEqV := (M.int_eq_sound hIntEq hla hlb).mp hCur
        have hD1 : evalHolLin M.valInt (holLinNeg (holLinSub la lb)) ≤ 0 := by
          rw [evalHolLin_neg, evalHolLin_sub]; omega
        have hD2 : evalHolLin M.valInt (holLinSub la lb) ≤ 0 := by
          rw [evalHolLin_sub]; omega
        have hf1 := addLeZero_preserves_sat M _ _ (addLeZero_preserves_sat M _ st hSt hD1) hD2
        exact ih rest _ hRest (hAddPosEq _ hf1)
  · split
    · rename_i hBool
      have hBoolEq : holTermTy? 1024 a = some .bool := holTy_beq_bool hBool
      cases b with
      | boolLit bv =>
        cases bv with
        | true =>
          have hA := (M.bool_eq_true hBoolEq).mp hCur
          exact ih (a :: rest) _ (fun f hf => by cases hf with | head => exact hA | tail _ h2 => exact hRest f h2) (hAddEq st hSt)
        | false =>
          have hNA := (M.bool_eq_false hBoolEq).mp hCur
          exact ih (.not a :: rest) _ (fun f hf => by cases hf with | head => exact M.holds_not.mpr hNA | tail _ h2 => exact hRest f h2) (hAddEq st hSt)
      | _ => exact ih rest _ hRest (hAddPosEq st hSt)
    · exact ih rest _ hRest (hAddPosEq st hSt)

private def refuteNeqBranch (bf' : Nat) (a b : HolTerm) (rest : List HolTerm) (st : ArithFacts) : Bool :=
  if holTermTy? 1024 a == some .int then
    match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
    | .ok la, .ok lb =>
      let diff := holLinSub la lb
      let f1 := addNeqZero diff st
      refuteFormulaList bf' rest { f1 with negAtoms := .eq a b :: f1.negAtoms, neqPairs := (a, b) :: f1.neqPairs }
    | _, _ =>
      refuteFormulaList bf' rest { st with negAtoms := .eq a b :: st.negAtoms, neqPairs := (a, b) :: st.neqPairs }
  else if holTermTy? 1024 a == some .bool then
    match b with
    | .boolLit true => refuteFormulaList bf' (.not a :: rest) { st with neqPairs := (a, b) :: st.neqPairs }
    | .boolLit false => refuteFormulaList bf' (a :: rest) { st with neqPairs := (a, b) :: st.neqPairs }
    | _ => refuteFormulaList bf' rest { st with negAtoms := .eq a b :: st.negAtoms, neqPairs := (a, b) :: st.neqPairs }
  else
    refuteFormulaList bf' rest { st with negAtoms := .eq a b :: st.negAtoms, neqPairs := (a, b) :: st.neqPairs }

private theorem refuteFormulaList_neq_branch (M : HolArithModel) (bf' : Nat)
    (a b : HolTerm) (rest : List HolTerm) (st : ArithFacts)
    (ih : ∀ (todo : List HolTerm) (facts : ArithFacts),
      (∀ f ∈ todo, M.holds f) -> FactsSat M facts -> refuteFormulaList bf' todo facts = false)
    (hNotP : ¬M.holds (.eq a b))
    (hRest : ∀ f ∈ rest, M.holds f)
    (hSt : FactsSat M st) :
    refuteNeqBranch bf' a b rest st = false := by
  unfold refuteNeqBranch
  have hAddNegNeq : ∀ (f : ArithFacts), FactsSat M f ->
      FactsSat M { f with negAtoms := .eq a b :: f.negAtoms, neqPairs := (a, b) :: f.neqPairs } := by
    intro f hF
    refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, ?_, hF.2.2.2.2.2.1, ?_⟩
    · intro x hx; cases hx with | head => exact hNotP | tail _ ht => exact hF.2.2.2.2.1 x ht
    · intro x hx; cases hx with | head => exact hNotP | tail _ ht => exact hF.2.2.2.2.2.2 x ht
  have hAddNeq : ∀ (f : ArithFacts), FactsSat M f ->
      FactsSat M { f with neqPairs := (a, b) :: f.neqPairs } := by
    intro f hF
    refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, ?_⟩
    intro x hx; cases hx with | head => exact hNotP | tail _ ht => exact hF.2.2.2.2.2.2 x ht
  split
  · rename_i hInt
    have hIntEq : holTermTy? 1024 a = some .int := holTy_beq_int hInt
    cases hla : termToHolLinChecked 64 a with
    | error _ => exact ih rest _ hRest (hAddNegNeq st hSt)
    | ok la =>
      cases hlb : termToHolLinChecked 64 b with
      | error _ => exact ih rest _ hRest (hAddNegNeq st hSt)
      | ok lb =>
        have hNeV : evalHolLin M.valInt la ≠ evalHolLin M.valInt lb :=
          fun h => hNotP ((M.int_eq_sound hIntEq hla hlb).mpr h)
        have hD : evalHolLin M.valInt (holLinSub la lb) ≠ 0 := by
          rw [evalHolLin_sub]; omega
        have hf1 := addNeqZero_preserves_sat M _ st hSt hD
        exact ih rest _ hRest (hAddNegNeq _ hf1)
  · split
    · rename_i hBool
      have hBoolEq : holTermTy? 1024 a = some .bool := holTy_beq_bool hBool
      cases b with
      | boolLit bv =>
        cases bv with
        | true =>
          have hNA : ¬M.holds a := fun hA => hNotP ((M.bool_eq_true hBoolEq).mpr hA)
          exact ih (.not a :: rest) _ (fun f hf => by cases hf with | head => exact M.holds_not.mpr hNA | tail _ h2 => exact hRest f h2) (hAddNeq st hSt)
        | false =>
          have hA : M.holds a := Classical.byContradiction fun hNA => hNotP ((M.bool_eq_false hBoolEq).mpr hNA)
          exact ih (a :: rest) _ (fun f hf => by cases hf with | head => exact hA | tail _ h2 => exact hRest f h2) (hAddNeq st hSt)
      | _ => exact ih rest _ hRest (hAddNegNeq st hSt)
    · exact ih rest _ hRest (hAddNegNeq st hSt)

/-- **End-to-End Soundness of `refuteFormulaList` (the core decision engine of `Thm.arithDecide`):**
    Whenever ANY `HolArithModel` `M` satisfies every formula in `todo` and every accumulated fact
    in `facts`, `refuteFormulaList branchFuel todo facts` MUST return `false` (it can NEVER falsely
    claim refutation!). -/
theorem refuteFormulaList_sound (M : HolArithModel) (branchFuel : Nat)
    (todo : List HolTerm) (facts : ArithFacts)
    (hTodo : ∀ f ∈ todo, M.holds f)
    (hFacts : FactsSat M facts) :
    refuteFormulaList branchFuel todo facts = false := by
  induction branchFuel generalizing todo facts with
  | zero =>
    cases todo with
    | nil => exact refuteLeaf_sound M facts hFacts
    | cons _ _ =>
      unfold refuteFormulaList
      simp only [hFacts.1, Bool.false_eq_true, ↓reduceIte]
  | succ bf' ih =>
    cases todo with
    | nil =>
      have hEq : refuteFormulaList (bf' + 1) [] facts = refuteFormulaList 0 [] facts := by
        unfold refuteFormulaList; rfl
      rw [hEq]
      exact refuteLeaf_sound M facts hFacts
    | cons cur rest =>
      have hCur : M.holds cur := hTodo cur (List.Mem.head _)
      have hRest : ∀ f ∈ rest, M.holds f := fun f hf => hTodo f (List.Mem.tail _ hf)
      unfold refuteFormulaList
      simp only [hFacts.1, Bool.false_eq_true, ↓reduceIte]
      let facts0 :=
        match collectNonNegAtomsChecked 128 cur with
        | .ok nonNegs => nonNegs.foldl (fun f e => addLeZero e f) facts
        | .error _ => facts
      have hFacts0 : FactsSat M facts0 := by
        dsimp only [facts0]
        cases hNN : collectNonNegAtomsChecked 128 cur with
        | error _ => exact hFacts
        | ok nonNegs =>
          have hAllNN := collectNonNegAtomsChecked_sound M 128 cur nonNegs hNN
          have hFold : ∀ (xs : List HolLin) (st : ArithFacts),
              (∀ e ∈ xs, evalHolLin M.valInt e ≤ 0) -> FactsSat M st ->
              FactsSat M (xs.foldl (fun f e => addLeZero e f) st) := by
            intro xs
            induction xs with
            | nil => intro st _ hS; exact hS
            | cons x0 xrest ihX =>
              intro st hXs hS
              simp only [List.foldl_cons]
              exact ihX _ (fun e he => hXs e (List.Mem.tail _ he))
                (addLeZero_preserves_sat M x0 st hS (hXs x0 (List.Mem.head _)))
          exact hFold nonNegs facts hAllNN hFacts
      have hEarlyClash : facts0.posAtoms.any (fun p => facts0.negAtoms.any (fun n => alphaEq 1024 p n)) = false := by
        cases hEC : facts0.posAtoms.any (fun p => facts0.negAtoms.any (fun n => alphaEq 1024 p n)) with
        | false => rfl
        | true =>
          rcases List.any_eq_true.mp hEC with ⟨p, hpMem, hpAny⟩
          rcases List.any_eq_true.mp hpAny with ⟨n, hnMem, hAlpha⟩
          exact absurd ((M.alpha_iff hAlpha).mp (hFacts0.2.2.2.1 p hpMem)) (hFacts0.2.2.2.2.1 n hnMem)
      change (if facts0.posAtoms.any (fun p => facts0.negAtoms.any (fun n => alphaEq 1024 p n)) then true
        else match splitIteInTerm? 64 cur with
        | some (c, onT, onF) =>
          if facts0.posAtoms.any (fun p => alphaEq 1024 p c) then
            refuteFormulaList bf' (onT :: rest) facts0
          else if facts0.negAtoms.any (fun n => alphaEq 1024 n c) then
            refuteFormulaList bf' (onF :: rest) facts0
          else
            refuteFormulaList bf' (c :: onT :: rest) facts0 &&
            refuteFormulaList bf' (.not c :: onF :: rest) facts0
        | none => _) = false
      simp only [hEarlyClash, Bool.false_eq_true, ↓reduceIte]
      cases hSplit : splitIteInTerm? 64 cur with
      | some triple =>
        rcases triple with ⟨c, onT, onF⟩
        rcases M.splitIte_sound hSplit hCur with ⟨hC, hT⟩ | ⟨hNC, hF⟩
        · cases hPos : facts0.posAtoms.any (fun p => alphaEq 1024 p c) with
          | true =>
            simp only [hPos, ↓reduceIte]
            exact ih (onT :: rest) facts0
              (fun f hf => by cases hf with | head => exact hT | tail _ h2 => exact hRest f h2)
              hFacts0
          | false =>
            have hNeg : facts0.negAtoms.any (fun n => alphaEq 1024 n c) = false := by
              cases hN : facts0.negAtoms.any (fun n => alphaEq 1024 n c) with
              | false => rfl
              | true =>
                rcases List.any_eq_true.mp hN with ⟨n, hnMem, hAlpha⟩
                exact absurd ((M.alpha_iff hAlpha).mpr hC) (hFacts0.2.2.2.2.1 n hnMem)
            simp only [hPos, hNeg, Bool.false_eq_true, ↓reduceIte]
            have h1 := ih (c :: onT :: rest) facts0
              (fun f hf => by cases hf with | head => exact hC | tail _ h2 => cases h2 with | head => exact hT | tail _ h3 => exact hRest f h3)
              hFacts0
            simp [h1]
        · have hPos : facts0.posAtoms.any (fun p => alphaEq 1024 p c) = false := by
            cases hP : facts0.posAtoms.any (fun p => alphaEq 1024 p c) with
            | false => rfl
            | true =>
              rcases List.any_eq_true.mp hP with ⟨p, hpMem, hAlpha⟩
              exact absurd ((M.alpha_iff hAlpha).mp (hFacts0.2.2.2.1 p hpMem)) hNC
          cases hNeg : facts0.negAtoms.any (fun n => alphaEq 1024 n c) with
          | true =>
            simp only [hPos, hNeg, Bool.false_eq_true, ↓reduceIte]
            exact ih (onF :: rest) facts0
              (fun f hf => by cases hf with | head => exact hF | tail _ h2 => exact hRest f h2)
              hFacts0
          | false =>
            simp only [hPos, hNeg, Bool.false_eq_true, ↓reduceIte]
            have h2 := ih (.not c :: onF :: rest) facts0
              (fun f hf => by cases hf with | head => exact M.holds_not.mpr hNC | tail _ h2 => cases h2 with | head => exact hF | tail _ h3 => exact hRest f h3)
              hFacts0
            simp [h2]
      | none =>
        simp only
        have hAddPos : ∀ (p : HolTerm) (st : ArithFacts), M.holds p -> FactsSat M st ->
            FactsSat M { st with posAtoms := p :: st.posAtoms } := by
          intro p st hp hS
          refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2⟩
          intro x hx; cases hx with | head => exact hp | tail _ ht => exact hS.2.2.2.1 x ht
        have hAddNeg : ∀ (n : HolTerm) (st : ArithFacts), ¬M.holds n -> FactsSat M st ->
            FactsSat M { st with negAtoms := n :: st.negAtoms } := by
          intro n st hn hS
          refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, ?_, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2⟩
          intro x hx; cases hx with | head => exact hn | tail _ ht => exact hS.2.2.2.2.1 x ht
        have hOne : evalHolLin M.valInt { const := 1, terms := [] } = 1 := rfl
        cases cur with
        | boolLit b =>
          cases b with
          | true => exact ih rest facts0 hRest hFacts0
          | false => exact absurd hCur M.not_holds_false
        | and p q =>
          rcases M.holds_and.mp hCur with ⟨hP, hQ⟩
          exact ih (p :: q :: rest) facts0
            (fun f hf => by cases hf with | head => exact hP | tail _ h2 => cases h2 with | head => exact hQ | tail _ h3 => exact hRest f h3)
            hFacts0
        | or p q =>
          change (refuteFormulaList bf' (p :: rest) facts0 && refuteFormulaList bf' (q :: rest) facts0) = false
          rcases M.holds_or.mp hCur with hP | hQ
          · have h1 := ih (p :: rest) facts0 (fun f hf => by cases hf with | head => exact hP | tail _ h2 => exact hRest f h2) hFacts0
            rw [h1]; rfl
          · have h2 := ih (q :: rest) facts0 (fun f hf => by cases hf with | head => exact hQ | tail _ h2 => exact hRest f h2) hFacts0
            rw [h2]; simp
        | imp p q =>
          change (refuteFormulaList bf' (.not p :: rest) facts0 && refuteFormulaList bf' (q :: rest) facts0) = false
          by_cases hP : M.holds p
          · have hQ := M.holds_imp.mp hCur hP
            have h2 := ih (q :: rest) facts0 (fun f hf => by cases hf with | head => exact hQ | tail _ h2 => exact hRest f h2) hFacts0
            rw [h2]; simp
          · have h1 := ih (.not p :: rest) facts0 (fun f hf => by cases hf with | head => exact M.holds_not.mpr hP | tail _ h2 => exact hRest f h2) hFacts0
            rw [h1]; rfl
        | lt a b =>
          dsimp only
          cases hla : termToHolLinChecked 64 a with
          | error _ => exact ih rest _ hRest (hAddPos _ facts0 hCur hFacts0)
          | ok la =>
            cases hlb : termToHolLinChecked 64 b with
            | error _ => exact ih rest _ hRest (hAddPos _ facts0 hCur hFacts0)
            | ok lb =>
              have hLt := (M.lt_sound hla hlb).mp hCur
              have hDiff : evalHolLin M.valInt (holLinAdd (holLinSub la lb) { const := 1, terms := [] }) ≤ 0 := by
                rw [evalHolLin_add, evalHolLin_sub, hOne]; omega
              exact ih rest _ hRest (addLeZero_preserves_sat M _ _ (hAddPos _ facts0 hCur hFacts0) hDiff)
        | le a b =>
          dsimp only
          cases hla : termToHolLinChecked 64 a with
          | error _ => exact ih rest _ hRest (hAddPos _ facts0 hCur hFacts0)
          | ok la =>
            cases hlb : termToHolLinChecked 64 b with
            | error _ => exact ih rest _ hRest (hAddPos _ facts0 hCur hFacts0)
            | ok lb =>
              have hLe := (M.le_sound hla hlb).mp hCur
              have hDiff : evalHolLin M.valInt (holLinSub la lb) ≤ 0 := by
                rw [evalHolLin_sub]; omega
              exact ih rest _ hRest (addLeZero_preserves_sat M _ _ (hAddPos _ facts0 hCur hFacts0) hDiff)
        | eq a b =>
          cases a with
          | charLit c1 =>
            cases b with
            | charLit c2 =>
              have hc := M.char_eq_iff.mp hCur
              subst hc; simp only [beq_self_eq_true, ↓reduceIte]; exact ih rest facts0 hRest hFacts0
            | _ => exact refuteFormulaList_eq_branch M bf' _ _ rest facts0 ih hCur hRest hFacts0
          | strLit s1 =>
            cases b with
            | strLit s2 =>
              have hs := M.str_eq_iff.mp hCur
              subst hs; simp only [beq_self_eq_true, ↓reduceIte]; exact ih rest facts0 hRest hFacts0
            | _ => exact refuteFormulaList_eq_branch M bf' _ _ rest facts0 ih hCur hRest hFacts0
          | _ => exact refuteFormulaList_eq_branch M bf' _ _ rest facts0 ih hCur hRest hFacts0
        | ite c t1 t2 =>
          change (refuteFormulaList bf' (c :: t1 :: rest) facts0 && refuteFormulaList bf' (.not c :: t2 :: rest) facts0) = false
          rcases M.holds_ite.mp hCur with ⟨hT, hF⟩
          by_cases hC : M.holds c
          · have h1 := ih (c :: t1 :: rest) facts0
              (fun f hf => by cases hf with | head => exact hC | tail _ h2 => cases h2 with | head => exact hT hC | tail _ h3 => exact hRest f h3)
              hFacts0
            rw [h1]; rfl
          · have h2 := ih (.not c :: t2 :: rest) facts0
              (fun f hf => by cases hf with | head => exact M.holds_not.mpr hC | tail _ h2 => cases h2 with | head => exact hF hC | tail _ h3 => exact hRest f h3)
              hFacts0
            rw [h2]; simp
        | not p =>
          have hNotP : ¬M.holds p := M.holds_not.mp hCur
          cases p with
          | boolLit b =>
            cases b with
            | true => exact absurd M.holds_true hNotP
            | false => exact ih rest facts0 hRest hFacts0
          | not q =>
            have hQ : M.holds q := Classical.byContradiction fun hNQ => hNotP (M.holds_not.mpr hNQ)
            exact ih (q :: rest) facts0 (fun f hf => by cases hf with | head => exact hQ | tail _ h2 => exact hRest f h2) hFacts0
          | or a b =>
            have hNA : ¬M.holds a := fun hA => hNotP (M.holds_or.mpr (Or.inl hA))
            have hNB : ¬M.holds b := fun hB => hNotP (M.holds_or.mpr (Or.inr hB))
            exact ih (.not a :: .not b :: rest) facts0
              (fun f hf => by cases hf with | head => exact M.holds_not.mpr hNA | tail _ h2 => cases h2 with | head => exact M.holds_not.mpr hNB | tail _ h3 => exact hRest f h3)
              hFacts0
          | imp a b =>
            have hA : M.holds a := Classical.byContradiction fun hNA => hNotP (M.holds_imp.mpr fun h => absurd h hNA)
            have hNB : ¬M.holds b := fun hB => hNotP (M.holds_imp.mpr fun _ => hB)
            exact ih (a :: .not b :: rest) facts0
              (fun f hf => by cases hf with | head => exact hA | tail _ h2 => cases h2 with | head => exact M.holds_not.mpr hNB | tail _ h3 => exact hRest f h3)
              hFacts0
          | and a b =>
            change (refuteFormulaList bf' (.not a :: rest) facts0 && refuteFormulaList bf' (.not b :: rest) facts0) = false
            by_cases hA : M.holds a
            · have hNB : ¬M.holds b := fun hB => hNotP (M.holds_and.mpr ⟨hA, hB⟩)
              have h2 := ih (.not b :: rest) facts0 (fun f hf => by cases hf with | head => exact M.holds_not.mpr hNB | tail _ h2 => exact hRest f h2) hFacts0
              rw [h2]; simp
            · have h1 := ih (.not a :: rest) facts0 (fun f hf => by cases hf with | head => exact M.holds_not.mpr hA | tail _ h2 => exact hRest f h2) hFacts0
              rw [h1]; rfl
          | lt a b =>
            dsimp only
            cases hla : termToHolLinChecked 64 a with
            | error _ => exact ih rest _ hRest (hAddNeg _ facts0 hNotP hFacts0)
            | ok la =>
              cases hlb : termToHolLinChecked 64 b with
              | error _ => exact ih rest _ hRest (hAddNeg _ facts0 hNotP hFacts0)
              | ok lb =>
                have hNLt : ¬(evalHolLin M.valInt la < evalHolLin M.valInt lb) :=
                  fun h => hNotP ((M.lt_sound hla hlb).mpr h)
                have hDiff : evalHolLin M.valInt (holLinSub lb la) ≤ 0 := by
                  rw [evalHolLin_sub]; omega
                exact ih rest _ hRest (addLeZero_preserves_sat M _ _ (hAddNeg _ facts0 hNotP hFacts0) hDiff)
          | le a b =>
            dsimp only
            cases hla : termToHolLinChecked 64 a with
            | error _ => exact ih rest _ hRest (hAddNeg _ facts0 hNotP hFacts0)
            | ok la =>
              cases hlb : termToHolLinChecked 64 b with
              | error _ => exact ih rest _ hRest (hAddNeg _ facts0 hNotP hFacts0)
              | ok lb =>
                have hNLe : ¬(evalHolLin M.valInt la ≤ evalHolLin M.valInt lb) :=
                  fun h => hNotP ((M.le_sound hla hlb).mpr h)
                have hDiff : evalHolLin M.valInt (holLinAdd (holLinSub lb la) { const := 1, terms := [] }) ≤ 0 := by
                  rw [evalHolLin_add, evalHolLin_sub, hOne]; omega
                exact ih rest _ hRest (addLeZero_preserves_sat M _ _ (hAddNeg _ facts0 hNotP hFacts0) hDiff)
          | eq a b =>
            cases a with
            | charLit c1 =>
              cases b with
              | charLit c2 =>
                have hNe : c1 ≠ c2 := fun h => hNotP (M.char_eq_iff.mpr h)
                have hBeq : (c1 == c2) = false := beq_false_of_ne hNe
                simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
                exact ih rest facts0 hRest hFacts0
              | _ => exact refuteFormulaList_neq_branch M bf' _ _ rest facts0 ih hNotP hRest hFacts0
            | strLit s1 =>
              cases b with
              | strLit s2 =>
                have hNe : s1 ≠ s2 := fun h => hNotP (M.str_eq_iff.mpr h)
                have hBeq : (s1 == s2) = false := beq_false_of_ne hNe
                simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
                exact ih rest facts0 hRest hFacts0
              | _ => exact refuteFormulaList_neq_branch M bf' _ _ rest facts0 ih hNotP hRest hFacts0
            | _ => exact refuteFormulaList_neq_branch M bf' _ _ rest facts0 ih hNotP hRest hFacts0
          | _ => exact ih rest _ hRest (hAddNeg _ facts0 hNotP hFacts0)
        | _ => exact ih rest _ hRest (hAddPos _ facts0 hCur hFacts0)

/-- **Top-Level Soundness Theorem for `Thm.arithDecide`:**
    Whenever `Thm.arithDecide hyps goal = .ok th`, EVERY semantic model `M : HolArithModel`
    that satisfies all hypotheses `h ∈ hyps` MUST satisfy `goal`! -/
theorem Thm.arithDecide_sound (M : HolArithModel) {hyps : List HolTerm} {goal : HolTerm} {th : Thm}
    (hOk : Thm.arithDecide hyps goal = .ok th)
    (hHyps : ∀ h ∈ hyps, M.holds h) :
    M.holds goal := by
  unfold Thm.arithDecide at hOk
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
          · rename_i hRef
            exact Classical.byContradiction fun hNotG => by
              have hAll : ∀ f ∈ hyps ++ [.not goal], M.holds f := by
                intro f hf
                rcases List.mem_append.mp hf with h1 | h2
                · exact hHyps f h1
                · rw [List.mem_singleton.mp h2]; exact M.holds_not.mpr hNotG
              have hFalse := refuteFormulaList_sound M (max 128 (hyps.length * 4 + 96)) (hyps ++ [.not goal]) ArithFacts.empty hAll (factsSat_empty M)
              rw [hRef] at hFalse
              cases hFalse
          · cases hOk

/-- **Discriminating Type-Confusion Regression Witness (caught while proving `refuteLeaf_sound`!):**
    Before tightening head types in `refuteFormulaList`, the well-typed formula
    `("Float.isFinite" : Int -> Bool) (("Float.fromInt" : Int -> Int) 1)` was falsely PROVED
    by `Thm.arithDecide []` due to wildcard `_` head types! Now rejected fail-closed! -/
theorem Thm.arithDecide_rejects_mistyped_float_const :
    let bogusIsFin :=
      HolTerm.app (.const "Float.isFinite" (.arrow .int .bool))
        (.app (.const "Float.fromInt" (.arrow .int .int)) (.intLit 1))
    holTermWellTyped none bogusIsFin = .ok .bool ∧
    ∃ msg, Thm.arithDecide [] bogusIsFin = .error msg :=
  ⟨rfl, _, rfl⟩

theorem Thm.arithDecide_rejects_false :
    ∃ msg, Thm.arithDecide [] (.boolLit false) = .error msg :=
  ⟨_, rfl⟩

theorem Thm.arithDecide_rejects_zero_eq_one :
    ∃ msg, Thm.arithDecide [] (.eq (.intLit 0) (.intLit 1)) = .error msg :=
  ⟨_, rfl⟩

end Xylem.Core
